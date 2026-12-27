import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d236464889)) (.fork (leaf 0x10615d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x340580a012223846010) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1de3ac738e3)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23a472869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122814)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x6704e)) (.fork (leaf 0x17627c4e89b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3a473867)) (.fork (leaf 0xf21d439855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc0d7a2f2)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf61cc35863)) (.fork (leaf 0x14227448821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15623445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdd5b324a)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3344684d)) (.fork (leaf 0x10aa13) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x110a1f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239452865)) (.fork (leaf 0xee1d439833) (leaf 0x139842))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x2022043c871) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x124818)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ca19431825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10813d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0xee19c2b837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc7d8830e)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b43282d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da394568a5)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x146685508))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe24e)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc758db)) (.fork (leaf 0x1aa2744c895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d2394718c5)) (.fork (leaf 0x10c16f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x11a804)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ce19c23827) (leaf 0x105603262))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63b47586b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x123816)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1a432863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b627c4d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de39c638a7)) (.fork (leaf 0xf21dc39857) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc4581300)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43582d) (leaf 0x110619430))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2744688b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdfdb836e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c2344668c9)) (.fork (leaf 0xce19431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x87)) (.fork (leaf 0x1422644a889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbcd722e2)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12589a)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ca1d432845) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde13c1780f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xcbd9031e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3946a8c5)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x128820)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c668cb)) (.fork (leaf 0xc217c2b84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2644a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be35c63897)) (.fork (leaf 0x1ce19c31827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1422741081d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10e1e9)) (.fork (leaf 0x1021f43a86d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd1d9c244)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac31843) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62744d88b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1d239c63867)) (.fork (leaf 0x1ea1d439855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc2d7e23c)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x134838))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc4087f)) (.fork (leaf 0x15629451883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x10d1ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdedb624c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10218428821) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c460881)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca31452865)) (.fork (leaf 0xee1cc31833) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd8daa248)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ca1d434865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d239c72869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc9d8c240)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10d18f) (leaf 0x148689288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe3dc024e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1a23346284d)) (.fork (leaf 0xbe15c2781f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021c436851) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb5d64234)) (leaf 0x17a2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63bc7586b)) (.fork (leaf 0x2022043f879) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd55a3246)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1181d3)) (.fork (leaf 0xda19431845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x14620c11803)) (.fork (leaf 0x1422744d88d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023c4688b1)) (.fork (leaf 0x19a2b44888d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba372)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c234466851)) (.fork (leaf 0xd619431823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x5702e)) (.fork (leaf 0x1b22844c889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d88a)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f636c6989b)) (.fork (leaf 0x1d21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1b23542c855)) (.fork (leaf 0x1c22844e899) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdc5b124a)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c69857)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2844f88f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d639c728e3)) (.fork (leaf 0xe21bc2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a224446889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6334658c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x112a23)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d6394718a3)) (.fork (leaf 0xde19c2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb0d5a2b2)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ce1a433827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d239454869)) (.fork (leaf 0x102a03) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd0d9a244)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x73066)) (.fork (leaf 0x13e2744d81b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3a473867)) (.fork (leaf 0xea1cc32855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11e80c)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844e821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15623c45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12681c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021842e851) (leaf 0x12b826))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e27c4b893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da39462865)) (.fork (leaf 0xea1cc31833) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0xd219c32849) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f89d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd7da8248)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa34c4a855)) (.fork (leaf 0xda1a432845) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d239c728c9)) (.fork (leaf 0x106a0b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x120810)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e23c4580f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf24e)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba344668c5)) (.fork (leaf 0xbe16c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021c437851) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb4d62234)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc611421803) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x140850))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd45a1246)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e636c69893)) (.fork (leaf 0xd219431825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11f80e)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023c4748d1)) (.fork (leaf 0x15a2744888d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe05b9370)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233464851)) (.fork (leaf 0xe61ac32863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x4f01e)) (.fork (leaf 0x1b22644a889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbdd742e6)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1d21e434867) (leaf 0x133836))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844f821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdbdb024a)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1aa3144a855)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23a473869)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea15422815) (leaf 0x121892)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x202384688a1)) (.fork (leaf 0xe21bc3584f) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da3ac668cb)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14224446889) (leaf 0x14585a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe5dc4250)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xc217c2781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d639c71863)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb2d5e2ba)) (leaf 0x10f1ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ce1bc33847) (leaf 0x131832))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xda19416825)) (.fork (leaf 0x1be27c4781f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd259d338)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b635469893)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2402803004003004)) (.fork (leaf 0x1762744d81b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ea1d432855) (leaf 0x13c848))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc357f2fc)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b435865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x114a27)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b736c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd619c32863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x85)) (.fork (leaf 0x13225c4a889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe618c29833) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbbd702de)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23646a899)) (.fork (leaf 0xe21a433829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca15424845) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4c821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba35462895)) (.fork (leaf 0x1ca1d436865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xcad8e240)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1101df)) (.fork (leaf 0xfa1b42682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ba354668c5)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea3945a875)) (.fork (leaf 0x12223c46889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe45c124e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x19a3144684d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c5d87b)) (.fork (leaf 0x13e2644b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d2394628a5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b235c6a859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x2022043f841) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd5da4346)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b235469855)) (.fork (leaf 0xca18c22825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10213d) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc758723e)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ba36c4e89b)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63d479873)) (.fork (leaf 0x15a2744680d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12789e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e234466851)) (.fork (leaf 0xe619431823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5d03a)) (.fork (leaf 0x13e2744d893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbfd782ee)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d21e434865) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844e891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3946686d)) (.fork (leaf 0x11e23445883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdcdb224a)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2844f81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a472869)) (.fork (leaf 0x1f61ec3983b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xced96242)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d239c728e3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a228448889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe6dc638a)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10c15d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1111f7)) (.fork (leaf 0x1a625449883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1f63cc758e3)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae34c63857)) (.fork (leaf 0xd219c31827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d239464869)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122894)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x72064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1d439855) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc157b2f4)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61b435863) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdd5b3364)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021842f851) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3b472865)) (.fork (leaf 0xf61d439863) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb8569236)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b899)) (.fork (leaf 0xf21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13422843) (leaf 0x20230440841)) (.fork (leaf 0x1822844f89d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63ac6586b)) (.fork (leaf 0x20220438841) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x124898)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa34c62855)) (.fork (leaf 0xea1b434865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc8589310)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21b42682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3945a8a5)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2444788b) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe2dbe37a)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021c437869) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb4561234)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021fc3783f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x123896)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1b635c69893)) (.fork (leaf 0xd219431845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de39c63867)) (.fork (leaf 0xf21dc39837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1b435865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023c4778b1)) (.fork (leaf 0x19a2b44688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe05b924c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e2344668c9)) (.fork (leaf 0xce19431823) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x4e01c)) (.fork (leaf 0x1722644a889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbd5732e4)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f63746d85b)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c48821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea35462855)) (.fork (leaf 0x1ca1d432825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xba1540e815)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x121812)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023846c8a1)) (.fork (leaf 0x10a16d) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c6b8c7)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1288a0)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b63346588b)) (.fork (leaf 0xc217c2b81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2744a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d639c718a3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb255d2b8)) (leaf 0x3542e8570ac1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be35c63857)) (.fork (leaf 0x1ce1dc37867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x14227c1081f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1021f43a83d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd1d9c336)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac31823) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1d239c53867)) (.fork (leaf 0xfa1d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc357f23c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1121ef)) (.fork (leaf 0x15a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdf5b724c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x5)) (.fork (leaf 0x16e27c4b817) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61dc39863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba56d236)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235464859)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd95ab248)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3646a855)) (.fork (leaf 0xd219422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xda1341680d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xca58d240)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1da1b43284d) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1a2334648c5)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11318f) (leaf 0x148689510))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc037e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ba3346284d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x117195) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021c436831) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb6565234)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x107607262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1622b41882d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x2022043f861) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xd5da4246)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744d88d) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc6d8623e)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44e88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12781e)) (leaf 0x19a32462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e234466891)) (.fork (leaf 0xe619431843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x5a034)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbf57723a)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1d21c434865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x20238440861)) (.fork (leaf 0x1422744c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da394668ad)) (.fork (leaf 0x1922a444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdc5b1360)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xee15c1b817)) (.fork (leaf 0x14227c4781f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1f61ec3985b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xce595242)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e639c728e3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63cc6d8d3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc6250)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 4 3 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d6334658c3)) (.fork (leaf 0xc217c2d81f) (leaf 0x129822))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13a2644a893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xb155b2b4)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10b13f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x104a07) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd159b244)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae35469893)) (.fork (leaf 0x1c61cc33863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x1b62744d893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11e88c)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x14e29451883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x15626c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12689c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021842e821) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea39462865)) (.fork (leaf 0xf61dc39863) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb956b236)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a899)) (.fork (leaf 0xd219c32829) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd85a9248)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1a432825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744681d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e43b869) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x120890)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac5d8ab)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe35bf37c)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23346288d)) (.fork (leaf 0xfe17c2b84f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16a2744a815) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da3a472865)) (.fork (leaf 0x1021c437831) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb5563234)) (leaf 0x1da2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x2022043f87d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd4da2246)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1ca1a432863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12620c09803)) (.fork (leaf 0x1422744d895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11f88e)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023c4748b1)) (.fork (leaf 0x19a2744888d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe0dba24c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c234466891)) (.fork (leaf 0xd619431843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x5602c)) (.fork (leaf 0x1722844c889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d80a)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1d21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae12423843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822844e899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdbdb035e)) (leaf 0x37c3f8600bf1742b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x130830))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c64869)) (.fork (leaf 0xf61cc3583b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63ac6d8cb)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16224446889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe65c5250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 4 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16a2744c895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e63ac71863)) (.fork (leaf 0x108a0f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb355f2bc)) (leaf 0x1131ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x15a29416825)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1021fc3b86f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd2d9e33a)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635469853)) (.fork (leaf 0x103163) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d81b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf21dc39867) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc3d802fe)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43584d) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3345688d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2744688b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xdfdb824c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe619c32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x7)) (.fork (leaf 0x1b22644b889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbc5712e0)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca15426845) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12581a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ba35462855)) (.fork (leaf 0x1ca1b432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xcb58f240)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1141df)) (.fork (leaf 0x1da1b42682d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394668c5)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14224447889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe45c1380)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3746684d)) (.fork (leaf 0xfe17c2781f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x10ea1b)) (.fork (leaf 0x16e2644b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239462865)) (.fork (leaf 0xee1d439863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11b806)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646b899)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x132834))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4e899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x2022043e841) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xd65a5348)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea354698c5)) (.fork (leaf 0x1ca19431845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10613d) (leaf 0x1322240c809)) (.fork (leaf 0x1422744681d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1da1b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2d4568a5)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2744680d) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe25bd24e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233448851)) (.fork (leaf 0xe61ac33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x6604c)) (.fork (leaf 0x13e2744d88b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21d439865) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc05792f0)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1d21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc33863)) (.fork (leaf 0x1c22844e891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da3945686d)) (.fork (leaf 0x13623445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdcdb2362)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235c63857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2844f81f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcf597242)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1ac2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1da3ac728e3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xe75c7250)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 12 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14a84cca35015a425e20c8118a12b290427d82c90651424e35786b114a5424652187d912ca24c2847c06b14713ca67949022a11b40b4306884d0c09422e08e8a34a11334fc6a0908785962902842cd212062348a841cc150dba305a840c77d0efe1e043c19029106e20ec529507f83e628e283eca2f2092060283dc273147141e651c806d148141de0468086a0eb28fc18a8f07063941ce51b872515961c8a838c34d07660adc1d5506f97022e0c7d0c61714754136603902f1811411e6128c27209328e40bf86e91489415e60a8a8f182d414e6208c43209f06cc51c504b986640dc61a50598c9a038451e506b97e62fc45e28a89178d41965ed811117b941b68368bed17b62f7482f906d20c641545f6906517362eac5de906d20aa41845f6906517de2f4c5ea8bc5178e2ee45d4906b1731417e5d78a85176141965ee8bdb172229e45c9506da0da419482a8bad20c62e7c82f8b8f20b62dfc82c904b209e414c82b9049208e3b6476b8b0ea08f411c58e5049a0922caa82bd0571669414e8298b42a09f413c5a9504ba0962d8a82cd05916e1419682a906320c2416c82e8bc117862ebc5d88bab17362e745c88b9317162de45b5906520a241345a58b4d168e2cec7d08b38a0cb2d6c5aa8b5702264192836d05520c641845eb8bd9178a2f1c8348bbd17562e74835cb89170229d45c15069978e2f145d78a811761419e8338b3720562ce2833d04d167541963408a34a0ab2e8481a8ba2a0c7418482f8b8ca0c34184831905520a241345ae8b5f16ae2d2c5a68b4716763e7c59c5063a0ba2db2830d05b16f5417e82f905d20b22dba82fd05b16f941765b2903316cd416e5b9902d16e94166825905516c1412e827904b16a1413e829904f1681414e82b90531665415e82b90591dae3b545865059a08e2c6a82bd049165141568259051169d412e827904b167d413e829904f1661414e82990551daa3b4c5855055a08e2c62829d049164d4146825904d1679412e827904b165d413e82790511da63b445845051a08e2c5a827d049164941368258b2d209a413c7678ecd1609413e8238b12a09b4124590504ba09641347688ecf160d41368238b14a0972c8c824ca2f163d411e5158b10a08b0024564800aa0870024563800aa0830024562800aa07f0024561800aa07b002455d800aa0770024551800aa07300145318006a06f00145308006a06b001452f8006a067001452e8006a063000452d8002a05f000452c8002a05b000452b8002a057000452a8002a05328c45168a4ea04f28bc5158a4ca04b28b45188a4aa04728ac5178a48a043002c5148008a03f289c005501d944a002a80dca2300154066504800aa02f281c005501593b2002a809c9d7001540464ea800aa01f274c005500d93a2002a805c9cf0015402647a800aa00f23cc005500591e2002a801c801000d40063ff80069fff1ff40034ffd8ff6001a7fdc7f9000d3fe63fb80069fef1fd40034ff58fe6001a7f9c7f1000d3fc63f780069fdf1f1c0014fed8f8a000a7f5c7c300053fa63e080029fcf1ef40054fe58dfa001a7f1c6fb000d3f8637c80069fbf1bdc0034fdd8dea001a7edc6f3000d3f6637880069faf1bbc0034fd58dda001a7e9c6eb000d3f4636480029f9f1b1c0014fcd8c72001a7e5c637000d3f2631a80069f8f18cc0034fc58c62001a7e1c62f000d3f0631680069f7f180c0014fbd8bfe001a7ddc5fd000d3ee62fd80069f6f17e40034fb58bee001a7d9c5f5000d3ec62f980069f5f17c40034fad8bde001a7d5c5ed000d3ea62e380029f4f17140014fa58b86000a7d1c5c100053e862df80029f3f16f40014f9d800e16ec0024f9b800e16e40024f99800e16dc0024f97800e16d40024f95800e16cc0024f93800e16c40024f91800616bc0004f8f800616b40004f8d800616ac0004f8b800616a40004f898006169c0004f87800616940004f858012168c0054f83801216840054f818012167c0054f7f801216740054f7d8012166c0054f7b801216640054f798012165c0054f778b2600227bac59100113dce2c780089ee3162c0044f6f8b1200227b6c56700113dae28d80089ed314640044f678a2e00227b2c51500113d8e28980089ec310a40044f5f884e00227aec42500113d6e21180089eb30b6c0024f5785b200127aac2d700093d4e16a80049ea30b4c0024f4f85a200127a6c2cf00093d2e16680049e930a640004f47852e00027a2c29500013d0e14880089e830a3c0044f3f851a002279ec28b00113cee0cb80049e7306540024f378326001279ac19100093cce0c780049e6306340024f2f83160012796c18900093cae0ac80009e53055c0004f2782aa0002792c15300013c8e0a880009e43053c0004f1f829a000278ec0c300093c6e06080049e3302fc0024f17817a001278ac0bb00093c4e05c80049e2302140004f0f81060002786c07f00093c2e03e80049e1301ec0024f0780f20012782c07700093c0e03a80049e0301cc0024eff80e2001277ec03300013bee01880009df300bc0004ef7805a000277ac02b00013bce0028029000d3bc60028027000d3bbe0028025000d3bb60028023000d3bae0028021000d3ba6002801f000d3b9e000801700053b96000801500053b8e000801300053b86000801100053b7e000800f00053b76000800d0005) (ReplayFast.packedGroup 6 0x28fc4698ff115ca1b9c8cf8a33147e234c522890912be44a48bb9028a33f409430390291012209c7fc88249fe328cc7f8860b14753fc65228a33147e234c8bb90291fe2467648589092049466e4038824a3330cb4520519798fa324a8bbd12722ee28ca7f5c12114693fbe01b8a33007228dc895803b147e234c4da803d206640ac7f78a410836103c20c8a350c8645248ac88091fd546562179150a32715045284feb91863efc7f590249fdf28cc51b912b147e234c4da8fef0c8619b4404869f104e209457590289fdf28d420c8a409fd728fc7f58fef104946463f69024a31f08f451e518d897a29428c5ca39225a2a4c8825157a2ae28da8c4ca37226e455c3bc4fc19f823f1434b51879d1240fc7455185953a08f28c1ca3d04da44ba8b3c4350a7545566f183b91bc9429672b8e5912ee25e48145175824628d2888c34f0a6d3be6057862b14693c166dc8dcaa2db387c81e8e20a2df3aa48b75181943200e451b803b147e46044da8a11148e28e48b6803714663c0c7838f05007a3be477d8ef51dee40cc7748edd11a6446c88e9111142e28f48ba912b224618ac85287b504e6427c1cb839f016a006c404844f104e20948aa8aeb22ce40a489b9168a14b3bdc77a8f0322da28e450b8a3d224618ac77c8037146600e451b8a11148e44ac782917520663bec01e803b147e3c1c88e911111a626d47758ee91dbe3b74896911f2092429451d81850c1e007405b88090c86427c41388250cda19f457591692051448e51a82730239444651b9149222228d413991231479460651c916d1e0e3bec77a9172a2ff10fc298517d956a14e28bdc4350a6545e68a69137228d45de7e2915ea2eb28f451c826d225a08b488f5173948213fc1964ff19fe244a48a35139a2723aca8b7d1391d6145b68b6916f148e15f450d8a3ca2e3258c4b08a52a2df28548b64f71883629028b0c6431185457e321866ca2c7202441251518a8a14ea8a3c95b148944a651f8ffd2002208a7f8ca3f1fe23fcc411516d806e28cc01d8a3f11a600e451b803d136a45b48198ef71df200f401d8039006e28cc894914722a228fc1ca8a11148e28dc4da838b073628e408b862b1dd23b748b191672052457c51e912b22c2099c1368277226e427c059801904ba45a411e85371ee2096a8b0ca39228e045c3158f051df23bd477b8eeb1dd23b7c76e912d220a2a4c8b0516d901220928b5ca390912121c0fc51698456459451d515f946e1e648af51678c1e28ea8aec2b322b945963bf877aa2c344bc8b051638fb21f6c3eb8a430a8a0dfa8b0d145213d457e3818fdaa2bb1f845214fdb946e1c847ed871ea29b453451b515b8dca1dfc3b95159946e1c04366871ea2af3f847ee871ca2ab29145238ee11dbe14dc2988abd121a113289bd137146d45268a48a32a2a718f43025151a28e00e451b803b006e00f451f8a3311a644ac893514f8a8a14d28a6cfe31fbe1c728a5c6d720514526469912b224d451e53b8a34a28b41f405b91438a1e06127fdc38115520e0a7e4cfc91ff5450651c84ff220944fe72b84a91cb144f674e854d1d3d44ee4518a52a2733ab48208eaea22344445195133a26628d289bcfd31faa1c72894d129146a00dc5198fa1007228dc01d8a3f007a234c8959126a26b1b9c52251338d222b6c3495127a24e28ca894c03714663e8401c803b147e3c0c7838f05007a3be477d8ef51dee29048948a77223644741968a45210e27148995129807228dc01d8a3f006e28cc7d08f03007a3be477a8ef714ee234c8949123147a09cc51c5133947244cc1398a1b147944ce51b8a33211644b482488d32266291c8918643147a19ac3d59108a267291448389f512a944c6323866aa25344a4519512f947a088488f511191a644a68948799222144b60fe8a38a2571e8451d4fcb9f963f748145129947a28cc11f908b0f56449e3358adb0cd1449623d8aa908f93fee7fd9028a24728cc3cc9110a24308fc51e511f847628f288eca4122362ab4196511b8662290288cd0410ad1445e1228a3ca22b14d452351138fa22092888ca3311a6192c335510f85ca0b7c81150ed85de43b2886c2290442089c115902313f61dc481886e72049442e81786d10e021b2a884c245153e08fa883c3b70766409a882c1f71471440e3c487330f7d44063cd87a314a543fe5238afb13bd43f651e8577044e06dc11d50fb885e14f287cc66f146543de46e88e314a543c644c90f0a1eb23344628a52a1e70d8c1b29022a1e3226c81450ef8ce628ca876c2e9204543ae0938129204d43a62af8530a1cf210c4239024a1cb14c4871c36106be408a870c5490ea9437e1ac83572045437619b833d204d436e7658edaa10b421469650d9a10a34aa86bd0851a5143568428d26a1a74214692504ba09630fa868d04b1879433e8258c3aa19b412c61c50cba09630da823d047186143268238c2ea18f411c61650c5a08e30aa861d047185141368268c12a183413460850bfa09a303a85ed04d181942ee8268c0aa17341b460150b7a0aa2eaa85ad055175142ce82a8ba6a16341545d250afa0c22e2282dd05b16f142b682d8b76a0bb41745b55051a0ba2da2833cb5b20ce41445a650aba0ce2d22854ca2d0c31429e51885e6a14b28bc0c050a3945605a2850ca2b02cd427e51780b0a13b28ac049509b9456)) (q (ReplayFast.packedGroup 6 0x4b160828a32a587041c51952c1862a28fa95fd02b00694af60fc8a38a5770c4c51f52b9a0720b7295bc47f14854ad623a8a42a56711ec52152b188f2290a957c47d14854ab624a8a44a557127452252a989362912953c49914894a9681f851ca54707d451c52a183b628da94fc1d5146d4a768198080a537074451b529983ae28da94bc1d9146d4a5681786caa52740ec149529186562902947c31d147d4a3618d8a3ea5170c5c51f52899262290a943c93314854a163918a36a5071c7451b52818e4a28da93fc823147d49f638f8a36a4f724d45215279904a28fa93bc829147d49d61998a40a4e70ca4520527193be291a937c755147549b64958a42a4d7046c51a5269823228d2933c533148d49961208a3ca4c7090c51e5109a21228f2930c6971469497e8168604a4bb1a6c51a525b8d2228d292cc6991469495e3498a34a4a71e4c51e52558d2a28d2822d0450b29483625584b114a1417e52189bb237646a2921c04f009a28fc2f08a36a17f42fc9218bfb17fa2fcc5f8906b20be490c5fd906b17e22fcc5fe86a7146a2f745f08bcb241a2ebc82c8bb0a0bf28cc0978a3517b62f845e5920d20b72ebc32a8bb0a487490c82d8bdd17b6417c82d8bdb24aa490c929920d179a2ecc85891f520de42b4828920921562d145348b46a4ab416c5ed924314662f1c5e592532419417e5e28bcb20be4832929cbaf019a2ec277bcde31dee3792928c1d3146d493e17982f92045493651c8175040244b2925c4392045492608f8a34a48f229c4568a52a41348245ac505ba0b62f9289ed13d1d45491689e8ea0a487416c5f3506fa0de2e128fad1f51729490651d8613247948fe4138a3ea47b28ec3c08758a477140427b8a50a47339fc4e28e80a46f365419f8d96a46b40d430988af0c7548ce6648785199548c651d877f0daa1d72917cde3113a3792916c8e5146948ae416882b1376177c51b804d146548a681c9026a44f341c9098d04a44b335c6648aa11995488e18c8a3ea4430b2424e4f1f947e0c7453383189e433c8478f907ea43f0abc1be521d83f628e290dca43055e151423b521989fe067c2655217901a174c41252158e021c1c8125213a42648541418a38a42b1ec451a5213947a09ec3da8a34a42328f4126918ea41f28f4126823d20cf08a41139022a17328fc7d98fbb104541961978a40a0d3290c21a84d508ed415624b8a44a0c714148e15061a0561722836c3a31b9d42d651d875d15c61d62795cf2b1e92408a85bc6e50efe1dd2826c84d10924092823ca35211629dc091504b876a0ec452850579b2a0d246cb520ba416415c82590472182308c82690b7216a41b4830906320aa300c5f88c05175e41a48328bb1175e2fcc5f88b811706039c32b8a32a0cb2e245ce906517622ebc5f98bf117222e4c0878677146941965d58b9917522efc5e9906517d142d685a8bb9217241ac5e750b7a17241ac85b8bd317d641b46025057a0a63132905cc6118be482c627905718a1482e8608c1f2192434482ed05318954306860905d20b62fac90590b717a94176600905b17ca2f6c5ee8bff17e62a2c5f8505ba4162f445e79069241b42cc5da520ba16642d45dd50b3a166482c906905b20ba4824833520da0de2e1a905d1f5172d48265208a3916ae01bc5aa52079a2640ec68a52059a9a40e46a752039ab6204c6ae51ff9c263dc470a5201a40247fc5218e77137a39d2900ca3f240247fc5218e75137e39da900ca371cea13bc73b51ff9cea45dc73b513da27a3a7c8dd8e9ca27b44f452150af9d76410c75e51fd9d86411476250b7a16a2efc85b91f520c62e6a85ad0b523fa41bc85751fda3ea2e62837cb81170641bc0488a32a0a731048298a3d0e12310a8fdc6db0ea947e60bb820103f547de51c820500c244128facb911df22e4a8f9cbf117e61b048f8c6bb205147be1a682a1070947b651f880b11a617444124f2f947207cc79781f6a3d740d481351e9947e234c51f85db100a20928f3c2c105e60a6a8f1d03105ce478a8f2d0012051478e151829aa3c3183c3af51df8eb628ea8eec6db0eb5476e72b84bb1cb147664d989a6a3af18fc2e785c8a3ab18f431f9024a3a726c44d351d19476278c3ab4fd39cae12bc72c4fd794763f5c7e98756a39f290c4988af1126547363a98a3aa397029c81351c98a8e46ec52151c78a6e291a8e2ca3520f2425c52051c38592124a8e0c903120a40928dfc721146d46f68278705147946ee4f68a3a9eaf1a848145075947e0c7483a8a4308fe11dc7ab8f37204d46e626784d914a146de3388a32a36b12942539026a367033c0689022a363112c2249022a35f134426d8a50a35b29047b88332a35720d441f9028a35324b452151a78d7a1afc52951a592ce258c4b0896520521adc35c8a52a347395c4b48e58a34322ac4579028a2ef13ac4db8a3ea25328f4139919f833644228acca45057e12947f8c49d1526125a8a7c34f229d44ae39a873114a54526399873914a53d3651c8a4122e613fc8a0832903e63d347979026a30320148124ef7914a22848144fef952207e277ac96b12e2294a77dcefb1dea3fbc783911d14723bdc77d8037007a00ec51f8039146e3bd478191811fde3fac8a48a33225626d4783903320562914520911b065a142c8438ff122f2456448490250c1628ea7f8ca451466) (q (ReplayFast.packedGroup 6 0x4f5e4b293d592ce40a29e9c0911f433e845194fef94723fbc882524b886e492a9e8c2a125b94f3e01f80d3033a4afa9e6c2c725b946568ca8a469e473c94791930aa79708941119022a77b28fc02193bca7930a9496e53c78402081488353c582f24b429e1c4450886408a94dd29b152a49429e0c201040a409a9dfc0df08220f629deca3f055e13a496053bb9036207c8d453b984da09340cd82469fe33fc452251bba376153452153b785f60bf481153b587ee235451f53b3a2aa37ba9d8c835067e28fa9d7ca33258e29cc96153ad811e4b9a855ce5b21554eae71d8e4aa0df38bc705906ea75337a46fb53a7a67a37629d2cdbf1bb14e8e6df8dd2a743366c6d8539fa40636129cecd6f1b0948166b78d8aa1ab43549025207a40e4812999cccf19c94cee6678ceaa1a74cc465c50cf994a32e2913cca5197d42ee85d8c92a0a7414c637533f98aa31ba9a1d05318d14d1662a8c68a6834d049a28df8a6834d049a18deaa6834cf49a08dd4a67b4cf499f8dc0a67b422499e8db2a11342249138d9ca113480c8448d86a407480c86a90cf21a634da901d2031ae1435699c90d5267633f299cd3372672339a99bd335266e334299ad331266a32ea998d3312666329a998d0bb2662325285dd0c3217631fa861d053218631aa83bd02d1dc6437c83b5053a196414c62b539b9dbe3b748158069221e00d29cccf7111d54e5e81680cf011a087c04351038f3640ec88153958f76186a9c9c9cd0e1d4e464e685eaa71f2814501538d944223b29c5ca210e7d4e2650f8988a70f287c39e538585120a1a9c1c28901394e062108058a6ff143c0b7537d8a1e015a9bdc56502d944f62b28098a15f161c0c152018b0e052a859c5850129432686490b2a3eb43245f091f524022fe2865d0c9219642bc5f15187a30e44f29a5d18726954d1e9a3934aa6f3395473353779ca6399a9bace551cc94dce7298e64a6e338d4722536f9c6a390a9b6ce0320a14dae6f08df2a6d3377c6f953679bc237c29b2cddf1be14d8e6dc8dcca6c336446d3535f9b26369a9aecd931b514d6e85e8d7aa10b33c4842535999e642129abccc719b54d566628cdaa6a7331c66e5351993632c2860cc9d1965482e9058c8aa17f482c64450b397c2432a864d0c921662eda864cbb31799436e75a90daa1a33ad475c534fa69e31ca82ed34f18e1482e9a7920b18e943368668c58a69f4d3c82e90d1219242fc8608c20a69f433462e534da19a316a86dceb721b544e67559138a27b3a6c89e534b9d3244f2922ce9724894d2674a9244a30f39cc8c353479ce2461a904ce6f241147fe7369208a15739ac85550519c224142856ce0f215945b6706916d23fe38628b6d16d1c494d166f393439ba24d066de933f9b5e4cf66cc92279b0642269018d6ca17b34f485e50c59a764312863cd39218d481669a90cea407434c90192051a6642246a15205a40a3542901d2031abd42166819084a1b3340486c50d799fe435a903ccfb21a9434e99d90d3240e33e49138d08a40f481c68b533b99c64ce66669337996e4cd6651933399224cc663d90bb98ce430e8298c52a1972fdc8fa5053a402414c86590c318322fd485d5053a0a63112900cbdf215f2ecc5e450b1968e42c28fecb452161436e86d91fd215e3b028fed1fd1d91436e86d9201215e3afa900d1fd1d8d461e8c38e87240239f28c3d1871d2148269048e85240239ea904d1871d1d42ae8558e83240239e2855d1871d19414682891ff1c3941468b68e28a15b42b48ff8e1aa15b45b4713506fa0de47fc70b506fa2da388a85ed0bd20de42246a5506fa40a356285ed2031acd431686290bd2112352285ed2051aad43169018d64a18f431c86290891a8d43169028d54a18f480c6b150cfa19e431c8448d44a18f48146a950cfa4063582842d085219e489c68850cfa40e347a86cd0d9219e489c68750cfa40e347286bd0d7219e489c68650cfa40e346a86ad0d5219e489c68550cfa40e3462866d0cd219e42fc60e90c6a19b414c62451f5a3ea433486290bd183547d68298c46a16342c48fa906f215a41448559208a65f1b7c51d532d8bba490c51950e5948e156c872532b948e157c8725221948a156c91051e7a062479a8d2d02f086605840ad5167948e15148b3514f948e0d3c2a2914f153e14ea8ebd02b23ad469e4b08963234e4692994d02d011a0d440435327a05e06ac0bd815aa2a740b48a95169844245a2992c9ad1382269a991d2130f6d4c869098284a63f3c6c78983a6a63b3c5478e83a6a6370eb453b83a6a63328cc3368ad321dd4c5e51e918f1532090298aca3b0eba2b543ad53138c2640d43c688ad0c754c46523853b153e14d27e0cfc1146944968928a42a61f40d4062530d8a72291a985c531148d4c2629d8a46a60f124c52253058eb228ea981c75714754c063ae8a3aa5ff40ec3df52fd8e4e28da97dd0310f914be681f89daa5ef24bc52152f592ae2912979c95f14894bc64ac8a44a5df410450552eda072200a975c95514894ba64ae8a44a087410c2c652e7821228ca972c66b14654b8e3348a32a5c319b451952dfa06a18ea84fcef9213d4b76818829aa5b740cc30052d9a07a23da96bc82d147d4b564158a3ea5a711dc52152d1a05e056a967d03d08554b3681b86fea59740b404352c9820628ca963c10b1465) (ReplayFast.packedGroup 6 0x6c4aaec26d24c5556e7308e632346392472655598f4249f2aabce572a4e3962aaad48f28a2319485d5553a76a0fa4461555186720cec528554f8bc6172c830554d947209b40be921caa9736045208da31b4a552691b8d892a8f35a46b955459b3e368491b8d692739550e3b98ae90ee155063a48a3aaa7f1e043108774a027403c80992e8aa7b15ec2c18a47142628f2a59c96909722912905c40f06960e92a9dcf7124e547f63ea91a8a17f514485f91fd18c6420ca9d920aa3fb41749055083a94a313a858ce2b27de38b2a28cc1528a2305460b90b1210628ea858c165146d5146521932f182d48e691c8a4528a228e2a47d48f21624cb48fe548f946e523c85894b31466177c8fe548f947e47f402890b0a8d351a4a478a3ea91b3824703948d29b228caa9dd0cd269d54e6328862524bd54de51e80c904e652427fcca3f0ba6485c7fc923eaa6b069ca99c4fb099554c68d5911caa5f28cc068824d007e4b12a96ca45059213ec983552b84a651fc9375257834a495aa94c05f1df64afa831d06314894656523855b2329549e4c28983205154961f783f914a1512651e80c928914feea5393fb204d548e4c6898b25e54b1e98f931d258d548677c8629074d547e7b888e507595006a008a42aa3b0afc1d9931aaa371f2c3f492faaa332fcc0978bf0aa2f3bec9d74ff79fee4ba2a8ac3e507b1544e52186d90fa646a2a88c2c9081e0eb2a87c6510ca64092a86d025233a1b9c885550b81f203d41be5257807e4afa7dccfaf1f72495aa84d3b507ca230aa83d2611f5a496aa82ca43147e40a49f587d920024b5aa81ca4713ee5212a80ca330d42175ca0e94ff95a24b82a1cc621287153f635186a514a55076a0e8a32a9f753bc56893e2a9f328d434f862124c153de77d805d257d53d65218a3b1f2a3e6436c93eb1fca477aa79c4fd0995454e3129152a9e328cc3d085db224d4f8e51d877f27c553be51d877f0db2477aa76c9bd29d745dc52154e994661a8c3ce90eea9cf0a94a6f54e5a47e3fe493c54e38bbe176c95f81a5146d538651e87a90f4244840cd8a369fbb49bc7ee9304a9bf0b0c96e54dd9362290aa6dca43054e0a848d489b1147d536646d83f7147d535e02192bea9ab3eec7db92e2a26728d43149132a8db0284a364ff79fee4baaa69d381030d534635586a914a5533e1398a34a99b36d4a2ccdc91bb65162a41d48325ad532e1a09026a99313345285465947a09b4a3254c79ca24de4a2794c59cc2398c89f8e471c99530e3e692faa7a74f4c7fd54c19c9a3972a5fcc77042e31e2a5ec1e927f952ee51d87810c2641aaa5cc54b208552de6e191f59bae37b2835ca3b26062b7c98250c9a19241ac8fa5011a022294aa5ac08f278151fe126947f147552ce8fe9243216152c66cf94af9ae63622a56cc770e5e31e2a55ca3703365282a54ce57130a3962781d2e71e064b12a53c08f076e3feaa52cc77041231e2a51cde3078a3792a50ca37204e4f0402293fca0ab291482a8aad2551527e51b86d50e5e4a02a4ece3d1c99526e6508ca8a93309cc8905487a42a521a8d0cde323423792a4bc7df136250baa4ac2f705e2408aa49c2692241524651e824d03364482a47cd2f22ba34c2a46ce0707f63822a26c4a32899522e3ef8936a91309441258a50a90f1b3494a5485960649c2a2cd36b27664db46ff936f215a5162a38c77d28e151e6a3c8a44a9072b3c96a54818db2259c93653ff8efe4ffaa3fc6db146d51f61268a3704a6477451d547b97e62fc40a08143204d51e61638ff0a8ef3f7c8ef5473a8e628d2a3ac2750a064112a39c27324d151c63c18a52a8df376c6f7546d81124b2aa35cdef1bfd51a669782b11a61519e51e827328cb06c488f546380d64f3aa30c2c525b9517e7d98fab24ad5176137912ea8b71b4c8124fb5a4fa3ed49405459a6e638cca2794579c7e51567278e60a8a70f3481354519cfe141c740544fa68e47fc89c934921a245bc86d5449a89228f2a26c4a114a1512e7d88fbb24ad51261269128a88f1e0481454458f024b7aa21c27514a1510617b82f120cd4a1651b89b50db61f4c90a9284a87f32a465e543d8e6e4a0aa1dd23f15da49daa1cc7810eed50de3098876a86b1e043118776a86728cc51f85d7247e50347dd8ad1236d50c6305925ea85f46a47ef927aa85b28f488f8a9724c950ae2ec923f1f7a46faa14c7d1283d509e2e69060a84b3f947ec8778a84728fc4d894218fbe507e93c8fb725ad50762eb86a1236d506e52189b111f25022a0cc4d72431505e51f85db137649e2a0ac4f50995504e51988d90bb6504651986150f424b92a07ca3d0496099c884540d9f763edc9704fc7a4de3f1c8ef540b94661a7c30790f8a813290c9eb93eaa80f232446b9170a80b117c2389308a807290c94393d71f663ee494154018db2261493653ff8dca1de29dcc2212771405e80b8a52a7fb28dc94f8a8d25414fee15683b307094fe63ee926ca7ef051c0a28a50a7eb174483053f39466469c9eb85d526314fc62e99060a7df243c5238447121a29129f6ca330c221a7c87c51658dca45929f5ca4324f64a1c3ec93e98db240a29f3d2871ffa46a29f2c8c711a245c29f1c6d9260542a69e990a8a7c323f447f9024a7bf1f4c97d53dd8c421e049edc77b15ca1dda9dcc0d527714f661058211220d)))) (q (q (ReplayFast.packedGroup 6 0x9ccb0b5689936a5392b43c7df136249e2b42c5d527ad3d967b28a50ad031854b4056838bae4b52b40c7df13d621dab3fc43f148959f63ef8a3eacf737fc8565679a7de241c9335667acce290ab3bc1af2ceb01ac95f567389da410ab38d3c329bd540ea818a46acdf28fc4da85db24f159b69e49022aa0721144f187472a0559ae0729022acd353948145667a7ae1b6497b5665946e173cac656638da64a52b30ca4512ca1fac978565f9f16210c3f69622a90b5214523565793f6595c52253018d9e1dfc980565da5624adcacf917724f9596ea869024acb310ec21e9022a39b28ec8e6926eaa5728ec3d286db239a54aab03d6071485595e4ff89f7262210bc5235655882a0f62b29c0e3259559461368a38ac9f28e4036850b220a08641098a50aa1b3e347c487432a19416606b80db20455676ace9059146559363ef9416a49328d49248a6d1fd5592e9b6936eac93202451f5647a3462912b22d61f2c4e2942b21d0c32176465ca528c62ab17562c51c5175946a49245379174ac8337b4b1fd57d1bf645b2b1ec97d1cb158ee63b821918f158e609986a7146958de51a806d224558d61cc8dceac6728cc87c8acb236d58c61398a38ac5f4ed446788d306f60abc51f562d90de21c48d44fe39fc640a2b15cef11dde2fcc5f8947b026628ccab38a34a8d751ac8565629a27e429452256279b2a586c6cb5625a7c21f3c97d5623a3821f5497d56219f5e40a2b0fcd971b2a0d0c520561d86860d1c528561b868e29029d4d3a920dd586652884f9040e44128c0c80b2301585e036926aac2b01b451c5613948e499c55b930caba328e40d895d0ac2315f450e8a3cac1f28dc9508a6b252d583609786bb146550c63a286272861560eac1864f176243245ee8bdb2ace03245e290caab0728cc5e3959d1762560ab05c6470c161d14afb56098346069481156078db626cc8d45605947646ec330865d21c2473657491cc9eab3d548135603996a48cc65e8cd2aab328dc2ed9558ac0328cc5e39582abff47fca2bd57b28ad57f673091fea3f347e451c523194761e8491855fb94761dfc83555f990a2214c81255f790a6189c92f55f586ae0a8416f94deaac7290c4f09562a41b04ac096920d21d5532626994c8a44b33649128cb5197957ce52082e3212957c69318a7f223d57be9eb92e8a33329048328aab233157b6160834d2791578e51987a12bc557ae06d92beabd30a8418f55e7a04646cc95f55e5896a2942af1ca3311a6176c97055dd81ae57728c6ce571cb2476c8c65573999255cc66555e1946e093494f528b947e488c552928a9e0f3c1c78592c8a43f4ed446988cf243e28faaefc21b043a2942acfd59f0dba28daaeec0a92595576e25484bf148a409c4bb95b2abb339846ff8e4f215a575eabd8e3eabab0b2498d55d3815a570aae8c4ff20fd573e77c95c2ab9b2a941c055cb896e25a452255c9855a5702ae3d26914fa49aaae2d3b511960e02997ca43265e49b2ae1c3a915560e9a8aec2b122ba28faae0c38514e60dfaadfd03d14a556f620c8a40a2e701b48b955b7ab6e290aaddca411472019427f91991e1a45027d0c0911f4156e6a939033204d56de97b8ae124f556d60bd9306ab6740cc81455b18fda4beaad7d0b7205156b6a8d9028ab5728e495e8a6d24394f7e40293deab5326c4a8255a7a76a232c1be55a5a4261de2ad1ca372b3e4a62ad0c0ad24d53c568458f1524d1567e0b2932f14855676066865514694b0e51f87df13624b5ca118fff20514b169628f19258550562669414ab37291c11090e8aa2b0d2c06a840f2a29566620c80ad07493d5e34f8f56ab2f494479a929ea4ab28d492a8ad724b15656095812d14a1564e1a682c727a156467ac9026ab1f28dc26a8a430db626fc93e558d946e1b6c4d9927ca2f7291c2a2917aab1701bc52055899466191487c5587808656160d29250ab074324865951917b5533652187d320bd42c651f92bb15624a32a27c37b15660df2a63cf411e7a441291cca3902ee080495e555baab648e4a63555b948648e472893792ab6513aa46d239291a42c46d28db71b3e5332866d45118ca28e451b8c51294a43346368c80a8b348e4a4690b128b1560691c944ea6db52349b6506fa162523483750aba47242aa8b6d48d22d94d36a28934ca40f51a49035203a8a251a4a4792031b15431ea3490c6a18b51a4862535ba8d24d6a82ed45120b955fea2890cca0a7523ca289052a69f51449a7533da91e51a4a28933d1ba54356a47946928a243529cfd48f28a251a49cf50d3a8a2523c8695335a8a2523c99a5089a91e5144a3490891b614d0ea47945126854ce6a28948f26714cdea479451266e339285dd451291e42ea861d451291e430a865d451291e432a864d451291e4322998d451291e4cc465f5351a17e4d42860d0bf21814e9ea289469291e4e9a9a3d239268d461e91c9186a69748e49a55209a47248228ffd23923fd4dc68589370a6df42c49b750ada91a42b2828d48d1c0a4142abed0b11c6155ee8588e32aaf306ac0d79022a22f28f49318a87222d55de0db81b9204555d64d489af14a555ce3c7878b205155c651d87412adf1e0485a556d877a0f0c528556b947e0cf4023928caad30b9c1769022aacf2fcc3538bf0aacb36ec8aa94b6aac723ec9eb9286aac31f5449b555f947a) (ReplayFast.packedGroup 6 0x43e456690eea8ef3f94a3b5781834228e27e5d26f1f964c129e2c16127895dfe6469541191d5df6523854506aa499abbdca4706ba157cbaa517b948e15d41aa917aa76336549d88d96aeab291cbaa930aaef347fca349454aeef3c2481357759cba375cb9dce4d1bda5ceabb9cdef2eb55dc6aeb8e4eaedf290c4b2927aa0d3290c1579068aedb4ccc903532da65a014451b539781560d449cb4fa591863e94972576b947a09bc82c942ca7534e8c9d45769875629ec1d65767a20e0d3c1c35765947a09bc06f942caec7058c94c50c3a0b628d45ee951921855d8681295f925f55d7e82d8a3517b6559c86150cba0b6432cb00505b975e2ec482d959d14695c266558cbd2e1144462af9110aebb55f46c6575bacf657fabacc807101a4092babca43136249eabaacabd238d5d4e1b583aca197432c864956717b95d463148894ae9f59acba6c40f2e355d2e57b89a6ab6b29149e182c92b694c9e9e19326ae93451c57992e8ae8f46dc87c963300a23d3492856a787ba5a9aac2ca37007e5612ba2d24300964b52ba1c64927e95d0616485612b315cfe86b8cd319d15cf63c392ccae7758fc71e5565aaca58fab9cd1072a3a0ea40529026ae67233cb995737a19e4ccc9039735a40a42f27eed23d1fb94b4e0b092d29e370df478d8384ae67185443b50d7adb2435a837d6d920dd481eb6c9206a1b35b6486c5359adb24d62842d6d921094e7eb6c939ea1135b6484457319486151421792b6ae5f409c88382a9070545dea769177147d5cb615b92dcaab7391c52294691c9e556c9bc8e3d2b0238e4b95d1a31cc15ca651e826d223d5c9e06e8067257d52d61c28381055252d2b92c5410a865b02b91ca45059248847999306ae43150c8215465947a15dca32571f9ee2547c7aa971d875a3c5c1d2571b87c20d2c1ec571980d6538ab8bcafb11855c5651988d90bb64b92938ca4713c6211493857139b1e552ab88ca3500da51cab87c9052cc5526e66b92252466526a89ac55b2269569651a806d208d461689091852b495c36ae594b3204d519651e955f14fe5192b85cc770e6e31e2b84ccd5193e433aadcd4b32b713f8e7da8fe325015c1e26f94ed147d5c1652292eb15fa4bd2aedce571cb225e4aed57039b2a365c82b94caae03543c812880b11855bfe97e8acf25015bf6969959fab3e28eab7dcfa126055be681c9028ab73572cadc56f79e664aaab7ad57f18da320464b8c9f19515bce7a6926eade328f40d99182addf36548d58d96addb2904282806d24e55bae94a90490dce28e45228505260d45de8bb84ef148626cc51b56e994665a9456593ecadcf284452356e5948e1514b0956e394661afc2eb92e2adc31adc35e90a4adbf093451b89eb2a555b7651a841500d24afc07b908aadb727bc3c18774adb333dc7a68cf4a69f4d3c6328c6cadaf36b41a98daaabb7395caed8e58ad3b5a7452056d58c8e4232b69ca430db61f7cb68d26d15fa46a29fcca4313d61e043bf93d727f240a2b67c6ad0d6640a2b66c2ad25695b2e1a08a40ad9318a4a834f5387b20fac1ef8a509eb33d647a98382ad8f0ae496e56c594864bdc5779286ad872904036841524e55b06103820314a15afe529878313ce4c12b5ed0672cb24b42b5dce611bb6393c6f7967b2bad5ae6628933f146e320464194a518c64d12b5bca3d01aa09348c2ca3d230a4482a2ed45d14793f767ee9028ad6b1f4482692faad67484c1368776a277227c89d56b19f4243ba9a0d06127ea4d02b57ca350c525ab48d3917111c24952b56ca350f5a1a8c92e56aba0f241fa8ebcf8b23ad5aa62f29272ad4f0f9c52856a5ad4a28cab34cfc52cd15a96308869f236d5a8e72e9208ad43083410a9106a3af48548eb50bd9b3e48dc52055f39ee257ca9a0c051147d514651e918f1506498a9a9c9e525dd4d5e9ab93531992332c6608aa11969405eb2c854526213f169708fc525c9407680e9016a03346a480c9288a91f3dc41d282c114814dc651a8bdb20b64322863cd951b2e48dc41e8a3eaaf73eec7d89258acbb5974521536da6da55ea828d0512af54dbe828936ea1af435c863505da0ba32129a7d34f190d55eeabd9370a8d355ec720516da2da37a46fe506fa0de51a4a479451268143168629469217a35f2b4fd0c51af155f68628d76a2db45b4abe50ad9c0242b2b35c0e32cd55a762858a38ad3756743228a34ad33567432a8a349e9b3d3451d87a904b228ca7a6ca370f4a28eaaddd5bb1e99599e7ca9666ace33b94b3856258fd25892b11cf8f2c45492e9279023249657b2b40c8d92d01597e7c7965ea6034c0451d558f89ba563aa3fc24d04a651fc94055e5849a094ca3f927ca9f753ec51d54e78862539aa70c79729c153761508a3f054e0a94a6e92d6a9b70a94a6d53b98af24ee28a8c907148e23e448691511485485e90b8a3ea45748ac51f50779dba41daa86cf912a1957d622195f4ab270ba422095929fa7395c72c8fd32bc9576e26095daad2f10dc1a682a523cd57c6af88a3ca4af034492b56958e8a182430f925ea87750ec51f51c9ac2247244ee91c6a09f55048278791223d42767d0909cad27457451687e2a67f4d3499f5691a4261ebc88453ada75a28caa88c34b2a215a3e8b891a70f3a43e2b46c811101e4092b45d6591422291a7f5ca351fd62a0c9355617946a)) (q (ReplayFast.packedGroup 6 0x4e74903933330f328e463294a5266961de9b890cb28922f12c2ccc51146e28e463294a530b161d651988cf2fce449abc8ca37049a5e42c39ca3d23664842c38cd6b18a255fc9a790c12f76327c656935719c242149ad8a3b2466330466b8ced21b255f46b98d8f26ba5c4cbdb9363146e61bc5e28a332ace28f451f8dcf14823604a58840f246e0b84bde8dc91bb64dac9d9936f26e656047308e4f2bae42b4c0b93a1273a481c99990cf2c862f6c06f971ab0df28f406a9210b0db3624c3157f1afe228d2bc8ca3700965e42c35c34b20960eb298fd31f2ecd3d5667690d89e1b3c347aa586999025ee295dd2bb2581619e8879670b0a30d84c2858658c1a54e2b38d0e32ce2408ac31cd9f2f79618602595e0b0bf09f484c585da06e5b3a95dc3212575616e84993d6b0b34d148cb506f947e0b948375857a486012c93c585583d24a7aa9cc7452a71614e19b92b8b0a302a41d2584fb03a3962c26c6e512ce1b64c25c77f259961266f7964b2cf65152c23d197195561168cb90ceb087441c8e5516f9b2a365c863883914a54916922916eb0830c3c6b4583f9aea3622c1ed0cf2ed960ee6cf9839af7a370a9c2d5452f793d9e3ef97569eef3ddcb4e8f66a64319fc87c5337996a2f145198a3517b660bcab39337266648cc6504f3f9b9e3304a4d8ced21b255f465e8cd326be36346748da321ae5edc6b993631b125232bcdccab2f353d9e7b38f3f0a1a4c849c28510b06f40e48f95587ab0e28dabcdccb52c0632f4bcd51cb875a0ea415d91cab06b33a486b5833a32e32ac65e5591875a5c74ac8583185820e92c17cbc5146628d45ed956721a560b609e8a50a51b4a3451f582b85824b72c14c3392d81609e51f82e120de010cc12c3d12581608ea5897bca51b4a3c535928cb04326bc522957522e227bc9745339a672481ac0fd36f215a51569b995d728aa5602c0ec4bf0982409ac0dc5d7247d606672b932f1cb1605e6e28dd722aa37b2c0aca5320825b02b31c6e72cc549260529248af934c149818f4d2f9160163ef89b13009604ec098a42a78b088c9e2581393d6506ac08ca450dca25e497a580f8daa4c527b2cf65204560361ae83e901aa0f62ae3c0ad2b8d602e52198098fbe26c44f591a8af7f5efc84493a1300f48dc6b457dfafbe290ac02c6d9126d600e9ce93a0b0031f44ad857ff8e861d1481257fd8fba24dabfdd5c7146947ee51d89eb23f53cf688f8f3d231d4c662ea86a12631530e3f494c2aff328dc2ed89b51fb549be95b92b3237649babfbca3d01be519a874c35d21d15fd64bc9748afe7484caf857efafde28eabf8d595208d5fbe4f597ed8db64732bf5ca3909fe2902b79ca3b204a28e43a186d32de644a2801ca4313d61f748019732afd3192c321945d14693fd67fa9732afcf28fc0288f5cafcb3ecc87c54b19b02290451f8d6b246e52c29e6ca470ab64f34bf1d06726155f8646792e4afbf508ca0d57dd8bbe5f6e46c87df24f1400e801927aafb3528c8138de307823792aa2cd81148235d46c49544afaf40d49e057d59e9a498abb7ca430fba5dbabe9d03520515a9e7b196a6af4b5e0cbd290f8afa31e7452954858e8e27d4a425251ac6646dc2ef9250af835f0451e57cfaf9e28f2bd6cefb2f595f3e124826524c55f36bdf93a0af9725bc4ba8a52af672914bd99024af93567c94b57c78c92174497257c58c8e50c2be1c5d720515f06124826724c5454e3a29152a02328f4124826722413d6e51f96a714a24a3c7ad83d8a92728f41249492a01340248085203948e14fc2a79308a0df28fc02192bf064e488a7b2d0e323cd4d269a4916eaab72bdcaad4f5da582488c7ae8f64aab7233c420905aa73f291c29f85532619416e32188e511855dfebbf905b178a28cc51a8bdb2ace4e7ab00d05b2c015bd6bbf96f4af0f5e1caad5643aefe416cb2156d7adae416cbbf906ea91b5b5cbc3948caaab5dfc82d9554a8b35e1ca2c5581af0e56029d0d6d727415b66bbf905b2db2480a9b1d6d726c53c16b6b8f04a0a7416c829533dadae416cbbf96d926794356bbf905b21a95efe82d977f273d434e82d977f21a54cd682d977f26694d0e82d9342a673416cbbf9338a66f416cbbf9336a177416cbbf90baa193416c8645197aefe465a998d77f20b64cc29a8d77f26a142febbf90bf193632ca9d3d6d72efe416cb6c93a6a2735e1c89c516faf0e45babded6d71b695eeebbf8c98af735dfc64b57b7adae36dabdac8d90bbe4b92bd9d19d0dce4baabd8ca450bae1744814919d1fed5ebe523853f0aa24c22bd6c05b257d5eae7ab8674a88f1dfca2357a980864e6abd3c0a324d55e96a6c92c0af47058496857a1808603749cd56fda60a4c548dd96fcaf3f010cb93526fab3e49babceca43148e14fc9848f6d256d4226bbf96d720b63604844532fae1a40d4a9352f7ab3e4bdc57f932eaf37335465090ceaf3345dc94f54278bc6509a99dd33b21ad5e4e51b804b2f255e5e55792baaf2b28fc81390dd053a4a32bc9ca3702c25e4627492509e1326ccba54eff9dfe3c248c54f0b9e3a3c2c7aa578f882e4112bc6c467093d3cde79c8f3725415e2e0b9815d25a15e2651f84e925755e1ebc38a451d4a27f475357879d4a158c75350c1aefe3264860522599864892bc2cfcb2f0545ce8b98a40a7b34f64b50904aaf07) (q (ReplayFast.packedGroup 6 0x290c8d18e371bea3a4c8609357210a4d6c51f8e471b9e28dc7348a411b024ad491b8d8d26be368cbdb936328b25ef4a5890d719d2580c65497b92d72432c5e294491471609e7498a4719c228dc95a98271ad63144abf934f21825eec64f8cad26ae3384842935b1b0228fc520923726c2291452191a31c6e37d47498a47147648cc7238dcf146e39a430a88cf2c222bdcb188bdd21925ae4bdc8ca9244a33b486c957d1b1a368cbdb936328b25ef4a5890d719d2334cc2c9226b04f28cca248a38b0f75a6432386492de561560cd804b049a6154af85631947a190c46196310cfe50b451c80c92b12066cbea52b59ad63144abf934f21825eec64f8cad26ae42149ad8d81147e290491b93611476291452191a31c6e37d49198e471b9e39a49b896b92f7232a4b08922519da4364abe8d8d1b465edc9b194592f7a52c486b8ce919a6616491356638e86598a959d2b3157a4ad2b9bce612b0162165238a3d310a28dcb9b987b2f02609c52058759ad628fc5208d81246e600ac13ca3f044e08a4ab4835d09d2609c8339659305561ee5238a3d310a28dcc3d97812e6e2904837ca3f09d2089c114910f20de0d7c21d982aa0df089c833905920dd61ee51d9233310a4dc46b58c512afe4d3c86097bb193e32b49ab8ce1210a4d6c5238a3d044232d46608cd719da4364abe8a3b2d725ee4654960319d2435c6b98d8f26ba5c4cbdb93631bea2a7c7498a3f1b9e39a45208d81296248dcbde8dc91bb64dac9d9967b20a25e1cb1f981727424e74903933330b2433ac38d0e330555cde5238a3d310a2a7c1138229147e373cb9b98712ad2104406f971ab0e3291452191a3147638dc64f8e471b9e61c2b9bcce11476327c5238a3d044232d454f822704523a4c51f93712d725ee4654960319d2435cb9b95691476327c6708e93196a4dc4b5c97b91952580c67490d72e6e35ac628957f269e4304bdd8cad26ae42149ad92331982335c67690d92afa35cc6c7935d2e265edc9b18a3b146a2f6c5218e371d26291c6708a3d147e327c520840f301a61eab9acd6b2e6a28fac38cdf51ad633849198c512afe4d3cbdd8cad148e28f41108cb51982335c67690d92afa2a7c74990c126ae42149ad8a3f1cd229046c092371b1a4d7c6d197b726c65164bde94b121ae33a4b018ca9219a5ee2b9bcd6b18a255fc9a790c12f7632b49ab908526b648cc6608cd719da4364abe8d731b1e4d74b8997b726c6291452191a31c6e28fc7238e691bea5164bde98592e6d621651b9781148e28f44ce9611310a61c4c3a80df285a09cc51c5871946e291cb089885147a61c406f942d04e628e2c38ca472c2262145228a43234638dc7238ce1147648cc64f8a372f0261bc5e290cb2d725ee46548c5117b628cc51a95672c86489c6698ce921ae291c1ae8e93147a28fc7348a4130e2103c1708cb50abe59441928327067a0cdc1d2971d045e49348135651a51a0f44b28942cb0eb35ac628957f269e4304bdd8c9f195a4d5c670908526b628dc523961130de2f1486596b92f7232a49128ced21b255f451d977b2c0633a486b8d731b1e4d74b8997b726c632d45199233147e373c51a8bdb2ace590c8679333240e481485e97bd1b92376c9b593b3148a291cb08835d2eaa15447b98a3f09d261bc51986151d2628f46b58e472d3a39a44598a0d141e2304c3a8a45148e0d74baa89fd09d228cc30a89eb2efa1184ba391a70d3e1a8497492f30dca40a43ee8ff4b0eb38e49b798831e7a463c7a6824f25ca43e49f698752c8a3ecc17090a51afe4dcc9ce958127423984c0b8e4f215a575ac41ca4701c60394b2c977cb10325b4a7e5885948e584451b97811d2628f451f90cd2f7262145239611131e26844ce9881310628dc5238f77147a291c21d843d20b250b41398a389eef1514b0958859466012c12692112be2514406780d1310a4ff4bc9965903d24cac7bb58859476327c6fa92331c8e291452191a31c6e28f46b58ce118a255fc9a797bb195a32a48609357210a4d6c51f8e691482360491b8f3f196a09b451c53218c864c844615883946e28fc4ce89a1131e291cb08988109d228ec6708c9f219a5ee46548df52f0248cc6e78a3517b6559c5209883178a35ac628957f269e4304bdd8cad26ae42149ad922519da4364abe8a3f148248dc9af8d811b1a368cbdb93631d2628dc7349643244e334c67490d729625ef46e48ddb26d64eccb3d90512f0e58fcc0b93a1273a481cc3c9332b10728fc025921101e24aeac40ca3b0c2a35ac6708c512afe4d3cbdd8c9f195a28f486697b91952489467690d92afa37d451b97811d2643049ab908526b648cc7238a451b9e39a45218e37200627ac8d19881119e18546b58ce118a255fc9a797bb195a28f486697b91952489467690d92afa37d451b97811d2643049ab908526b648cc51f8dcf1cd2190c4618a411b0248dc6c6935f1b465edc9b194592f7a52c486b8ce919a6489cc4194510cfe3d34b6f90f8b1074dc4c2c5881946a2f74a288f4d2dbe47345e286d923e6590c9138cd319d2435c6b997131b1e5edc9ae936328b252c4bde587f9f464b92c3eca3b0e8a191c7ee97e5afca4b92c3dca332ace29148d18bc5246635ac51f8e4718a228dc7348a411b0252c491b97bd1b92376c9b593b326de4dccac08e611c9e575c85698172742) (ReplayFast.packedGroup 6 0x4294c108e3928b1622e51b8a3d311609344c7978118a255fc9a790c12f76327c656935719c2421465a8cc1147648cc66b8ced21b243145088a472c223a4cc138809119637d45228dcf1cd229046c096012d3248448849541242631946368a39294a54dc0f48c81146a2f6c9b898592f72190c9ee979b219e2f1c674933321ae481cb4f8d752a8a3634b8997bd26ba5edc6e493631bb64dac9d9967b20a25e1cb1f98172f7e2fcc5f886770d664594c0996cf27fa1f5cc2b56019b02290451b8a3d311609344ce898f2f023144abf934f21825eec64f8cad26ae33848428cb5198228ec9198cd719da43648628a11148e58447498a0f141a609c40488cb1bea391c5228dcf1cd2230cb009827119620244618d81146e28f4c45824d131e5e04628957f269e4304bdd8c9f195a4d5c6709085196a330451d923319ae33b486c90c51422291cb088e93141e28346fa8e47148a373c7348615147254dc51a937111be5ae4bdc8ca92c0633a486b969f1b1a4d74aa597b726c661648679333240e5514bde97c3146e28f412687df2d02468cc2b834f1572516471b93fd0a8a07a488480f101da0e1abe1ca431c72516472b8e5912f213044b784bf12ea25dc7ab8a5329421e7481a97c30ce958065e396012d725ee4654960319d2435cb4f8d8d26ba552cbdb936314725294a9b8a3517b6237c6329859219e4ccc90395452f7a37246ed936b276659ec82897872c7e605cbdf8bf317e258ac35a86ad0d664294a2c8e390fbe27ac8b898571f5260147e593c0a71b4ff47d489eb14853f2e81c96ce9f534ff4950959f23514e4e51e95f122120344833588b99c23144abf934f2f76327c6568cb5198228ec9198cd719da43645e290cb2d725ee4654960319d2435cb4f8a330c2a26748609357210a43145088a472c223a4c51e9827101237d47238a451b9e28dc7348a411b0236349ae954b2f6e4d8cc45841927265a643218fa90c8e2f7451c94a504e658dc82794e118ca61648679333240e5514bde8dc91bb64dac9d9967b20a25e1cb1f98172f7e2fcc36086bb214a516471c89eb2de6546c7e553939b9e28ec64f982719c2283c5088e93148e58444ce988b18a255fc9a790c12f7632b49ab9085196a33049198cd719da43648628bc521965ae4bdc8ca92c0633a486b969f1b0236349ae954b2f6e4d8c5208a330c2a263c51b97811012232c6fa8e47148a5a7473488c3147252946329859219e4ccc90395452f7a37246ed936b276659ec82897872c7e605c9c98c651b0229049198cb519c231447c68f8722a61c2c5ee870d2f7e4e345f9900527314e4e9908bdd2f7e2fcc5f890050d821aec9cc90a511de51649c98e390fbe27acb4093d7300a24dc8f986d31ffe1c2c2e8882ea64328f413988c314662914990867f0d1e1a1ca808f4d29c246dca28988d022a1744aa0903106be523c9ee9165204a27f481491351fed623e06b80db20b20584b5e588d947a44a4a28822720b1622e628957f269e4304bdd8cad26ae421465a8cc12466335c67690d9218a2f1486596b92f7232a4b018ce921ae5a7c6c08d8d26ba552cbdb9363148228cc6fa8a371cd228d45ed8f772ace433c99992072a8a5ef46e48ddb26d64eccb3d90512f0e58fcc0b8a39294a3194bdf55c7ab8e28d2c44d04925d1621e3c492deaf130124bc44f77978a28cc6288a37146a2f6cab39642a7d34fa48e74ff5948e08842bc9754b0e3068c0d298712c115cce36c91cea96f52dcb1f5575897e4adab18d4691c9d609e50b9826b01b103c170980cb04f284451b8a3d304e2904b188a3f05c2103c523857907c25c6c9de80e3249a5946b2c977cac63291c51e8a3f304e29041708579081e391c5228a431c6e468cb1880df2e3558c66b58c512afe4d3c86097bb193e32b49ab8ce1210a4d6c6c08a3f148248dc9b08a47147a0b842bc840f301a2f1486596b92f7232a49128ced21b255f46c68da32f6e4d8c51d8a3306ba3a4c9198dcf146e39a451a8bdb2ace590c9138cd319d2435ca5897bd1b92376c9b593b326de4dccac08e611c9e575c856981730ea481c99990cf07c232d4946855f04424444192836f07594ad6c229332b10b0884888559d947a066c1399451285a3d34ace92e4a49b08a411390672cb261c2c13ca37147e609c2748a41249a28cc02583f52575493651b8a47249a62145e294491471621664f8a37147629145239885304e290495a924d2c622f7486496b92f7232a451f92371b0237d47498d6b18a255fc9a790c12f7632b49ab8ce1210a4d6c51e92331c8e373cb4e8e692ca22fcc5f8960d0d82429450798211c723cfc65a855f04420d3cbaa582197e22fcc36186c5148a23e44f5974b124a6084aba97330dca22a48f95631919e185451e8af72c6241bc0cd8a38a49b4ad451d8a3f148228dcc1384e91bea327c9198dcf1cd228d45ed93712ace5ae4bdc8ca92ca22f1402583f5257559466b58c512afe4d3c86097bb195a4d5c670908526b6360451f8a41246e4d849128ced21b255f46c68da32f6e4d8c7498a47147a28dcb21922719a633a486b94b12f7a37246ed936b276659ec82897872c7e605cc3a92072666433c65a855f04420d3cbaa52b5ac22291ac13cd6b19c228ec9198c512afe4d3cbdd8c9f195a291c51e9827044232d46608cd719da4364abe8a9f148a))))) (q (q (q (ReplayFast.packedGroup 6 0x47d68fa90acab4728dc2318467252f4a5c5329298ad4f3d349fe587da19a5ee2c0fcda12f7960362bc980caf2728dc12681a32f254fd69198cd2a63728e463294a521113c2e78590eb057e4c6ac1ccf5723aa46daa58d4b130715216a709126ad6f2fcc09c8bf0b04f547c461553daa7a2902c2ecbf317e26174a3d553daa7a141451c585188326142c45ca43256e2a3495857a981b65ea2a9eca17146e54f451e824d3116035451d98272a825adc51e85790e8e291ab5bd3171471609e51b953d147a0934c4580d5304e291451d85831472066ca9b9317292207c4b5b8a3524264f74a428a41279f2024a20980d11964f3c92697df948627acbef553d942e54f2c16cbf1027660b2c38d4470ec61d847fb52538f2e2b9c92951d1a7ba4ffc8144fdf93621f7c36989369faf28ec4f18fd725d23f7c7f291d0ade32b5c85b5485948e278ca42553d99c228f464f8bc521965ae4bdc8ca9147628cc30a982711b2622c7238a451b9e28dc4048a39294a066c508953d1182291c749835d2de24fbc4ce88f9131a566c5218cb52c065ebc67490d730e23144abf934f2f7632b45e290cb2d725ee4654922519da4364b4f923311f238e440490c126ae4d648628a330c2a236473495012ace61948ce93f50ba23194c2c8a411b025a948db90cf1b1a429433d933326ba552c5ed92072f6e5efcaa29363303d61c651a80df04e650b4a7098712f8e4b948ce85d72d2a61f481491bb0dca5a9c98856f19422291cc4588c1141e2834a9e8a37147a28e40cd9827147628cc30a8a452d3a5bc45088a47311623045078a0d2a7a28dc51e8a39033628ec5198615304e2364522969d2b46284452388c1141e2834a9e8a3d148a28ec4c794592f0228ec5228a0d141e23044c794591422291ca9e8809147a28cc30a88d9146e5a74a5597d107ae03949268a40afa35f44aa0835d146e066c5198a451e9a5384b4881e927fa177c8db98810dca4ffc8b289fd13de3be4a7e896d228e421c1d2840f148162062ef8f5714825394a208043249952ae51d8a45141a283c460898f28b261945088a4706ba22dca9e8a3d03362024519861511b25d544fe94ab148e28f407180e52cb25b92a55d42d231e484c1398f4d29f25f1cbc192e529561b9497489733101568eb6a974b148645dc4d595a32a825f241eb80e5249a2902be4d7d129c207a4a5e85df236e1a94be494fcab4728dc51e819b147628cc30a95a3148e038c07296592dc95bc651a841101be09cc8949011285a538412795412f065bc451d8a3311821854a9e8a3501be09cca70978311b24b942eb96011422291c114954108220d745078a0d1012263c990813d2d7e40fcbc28a3501be2904a209718af0b5964bd7987114a25e147b99820a64328d406f963714815bc6ba589ab2de25afc8915821a3764c22b5fca3b0c2a1b0c36296beafa328ec51988d90c2a4b9452094412e324932b5fd6bf147552f651b819b046652f2a55ca451eae5ec4a8d91352049607ebde8dc9302e376c9b593b3303d5bc65388a40af43291c1ae9754ab4750b48c781e91e9a5ed4bc195a329fa279c8e653059e9a4c12c38c22901be2904a209871249a5e8403494e329c95a9e29089fd1ee628f411382292a820d7451a80df147628cc46c94932d4e50cca2387751df25bc2a2cca330c2a236452187df13d65a0493d8961234e5e0c8db879d0bae491cc0953bfa06e5c0ab71d4472dc651c2b78ca3d148628d406f857928ba28ec51988d913fa5bc452056a7948613a4ab492b72d4e4efab78ca3501be10445199441249a01a4bd094e324d250cca729213288e1de2bc0c2212ef54dc6a7e9782b117285cc138a11148e5844c459371147a2844523988b0442157cb0898271196291451d8a372f0228e4b78826d2d3257c49318a331e9a1854bc192e50bae58041a79754a6e328f452382210abe5a7452296d514860d3cbaa585fb0be28d2c47ca3d04425dac0bc988eac03290cc098fcd2d01622e5088a472c223a4c5078a0d19c228f4c138809148a327c51d8dcf146e5a747348cb52466622cb008a392a6e28d45ed93712d725ee4654960319d2435c6329859219e4ccc90396d5148638e4628957f269e4304bdd8cad26ae42146608cd719da4364862969f1aea363c9ae97132f6e4d8c51b94a5049a232c6fa8e47148a29046c095452f7a3724a2c8ddb1cae39649b593b3098225bc4ba84bf2c9659eca55947b2f0e3ba4b1f91eb302e424cbdf8bc70c2a190c2eb88c30cea237cbe856d5936223e4ba552b5a56a481a8f5ce571cb2429426084bf23d55f26a3889e72f91580651b8a39294a3384628957f269e5eec64f8cad196a330451d923319ae33b486c8bc521965ae4bdc8ca92c0633a486b969f14661854c4590c126ae42148628a11148e58447498a0f147a609c4658df51b9e5a747348a411b0236349ae954b2f6e4d8c6329859219e4ccc90395452f7a37246ed936b276659ec82897872c7e605cb008df51cd237246ed936b276659ec82897872c7e605c30a92331c8e29143a295390c8e5b5451a8bdd2d2a3be420c97bf2c2e2fcc3609820ac035804bdf8bdd0c8620244618a37147a066ca528bc5146648cc65a8ce1148a3144ab397bf17b64c843469743233958065088a472c223a4c5078df51c8e29147348bf317e21b0435d9821b026) (ReplayFast.packedGroup 6 0x443cbd490672d16437c96e5785946e291451e819b1466556c51a82732c2261ec2748a3b2f8a185446c94ab1482283c5068f7111ba5ea4bc2910d146628dc51e819b2ab628d4b088a412f522914508987b01ae5a2cb7e82352dc95bf65208a37147a066cbd49451311a0b7c926510da23e5384b1b97112a8208a4be397830d823be4b45910d30e25bf287bcd691ae65c4c6c797b726ba4d8c87b96990c92447ca7097c32f66550452086e726021fac5078a0d287626acb7187751df2188c8ba97b12d7e4b8aa1dca3b0c2a4c0452286e710125d2c7e893150f024204bd8943aa1ef28ccbe292330c2a291440498012ab62f746fa89fb196a23645e294a519c2391c9178e69142252ac5078a0d1d26237487b97851c725f24972879d11164bac9798c650dca3bd48f990d521125514bde8dc930914e469c887b8b09337149b38ddd30915f2652289fb0bae1744be197b30dce1d0c3f588892f9161ee5198a3b0c2a2024c00955b146a236452189b10fbe5a044f5927b112e283c506987b2d1d4aee95d8a11148d4aee95d8a3f146e28f451c819b148a54f4b4e85791eee09349dc80d500965124c379109146a089c1148a3b242607a40f894bd13f618a4ab495432bc2290caf386e722ee23e4818974b11ca543cc328fa69eef4aec51e8579147e28dc51c819b148a28cc7bb93ef11f2241c5218a3b09d21854937826d04425d948c193c5273e5f049318a3501c60394ab48f4d049e43cc7fa8f732fce233c893526f946628dc51f8a451eee28ec30a88f9148613a448393ef257628f42bc8a39033649bc7bb8a3b257628f42bc953d147e29145198a370c2a454c8ce89091216475447c8a4309d24aec46788e52d1a26749a098252e9a2902937ca3504e6037c894911f29c240441279541044e08a493795691ec65e7c879979d1eb61424520582587ae60929a0c62913f628cc30a932d268246dc2f186792a8625349994f77a57628f42bc8a371472066c5228f7704da0884bb29183222e28d451d8f4d14661854b4d8a3f119e0f5c1e8958927da449c3508051258245dc274900314863d5c9eb97329eef3ddc51d579b946a18a452289fb29f24984a8393d72e924bcc37287eb1ead3dde7bb92bb147a15e4520979b147d5d3651f82e12e995e6e170974c9eef54f49178d6b19c23144abf934f21825eec5e290cb2d725ee46579357210a4d6c65a8cc1293633b486c957d257628f406f8f772f3633a486b8d731b1e4d74b8997b726c628fc51b8a39294a28d46329337240e481485e97bd1b924d9c519956717b6039407192330af228441eb83d507a24a3480296593106419c8f183251481401665a922f1cd2290471b8e931ad628fca528ce1246e3604c3a8dc51bba37bc9b79005215a37b464f93a6a5774aec51b92ef147a28e4866826d03360884b0895f0a577284452352efa5de28448668a3d044254f4519955b146a233c51f8a371472066c52292bb27de23e45218a3b278a1854b08918328a25f04ace80db01ae093c0288a410a12443c7ae52bba57628ea977ca11148d4aee8668a3d044254f4519955b146a233c51c8a3f146e066cb4e86152c22283c506918328a25f04ace969901b6035c7a6824f00a252ac46e8a410a124aecc4782df1eb94aee5228a432d1e5d243b6876721693d7651f84e92d164e7c7ae53998c8e192481250cd942228fc51b8a39148a54f452390cd0096512451a939911f2242c4848a43264213a49da92bb14814e6651d8af7273254f451b8a4714724334a248a350c5228fc0258a3d049a29144fd819b25de5a64a489691231e52f4aa18a430dce597ca8752ef946e291c51c90cd289228d4c328af7141a283c9cc953d11ca28fca55955314822314a248a350c52239451f804b147a093452289fb03365a7453892bb22ee13a4ba58a4313d6597c7d392130f5a4e4c8b882df2e9249ec94690490ec2219c19f912d25de082497c90f4a667225437290f09f4f550c92d86e71f4e40929ccd611148d43366b58ce1219a5ee465a8c512afe4d3cbdd8caf1982526c67690d92afa43049ab908526b6291c51b8a3d1472066c522953d245e28cc5e2955b219628d4c2c82732f3633a486b8d732e26363cbdb935d26c64e6447c8a431476327c91990cf2666481cb08973514825ef46e4906f26ce523ca1653999ad63384628957f269e4304bdd90cd2f7232bc9ab908526b632d4660949b19da4364abe8bc521966164bcd8ce921ae35cc6c7935d2e265edc9b18a39147a54f4519955b146a09cc5238a37033648bc9cc8a3b193e48cc8679333240e5cd4bde8dc926ce283c5068af7291e447ca70969d14662904aad8a35147a624c5198a3b2f8a1854aad8a35119e29144fd89eb2cbe5bccc3d8fa521f2222cc485893a0de290ac48d1a725e5523eaad8a351d26291c6fa922f1cd2036c06b8a4130ea37146ee8def2cf64144802968b20de3ffe2a29612a733584452350f7a1ee28ca802ce47148a290c71b91a328a95f0ebac9801204960868789680a1ef395c72c896f12ea43dc3ce96e12f055e16519861511b22914b40968f10fa21ec979503f907e47aa8cbd197244d5a3eb478a32aecb28f42bc9764a6432394a8794aaaf93511c3ba576584425d92c40c2df30555f46b4690250c92230aa55caf711855e06446888b2e09516643f88812e09)) (q (ReplayFast.packedGroup 6 0x28f4864958304e62f6aa5ed85930796186c308a36b0ff2be4c3f904ca49b45bc81d9644acfb59f493c5257a4ae49327bbc2270452443c92651759e9a09348ba97c6b0930bc4c1557b5947a50b4884924d1e9a0934af58a330c2a5ed2bdeca3d0452035ca165545a072511a86ad703206a5bbabe4cca92c0561b65208d81246e61b28e9d75923a560f665a983cad7f18843bd546b9b8651aa8bac61514655b8eb4d8f4d2f0560b6c168bf2a877039c967533ba4664ceab72d08710fe0eb2b7ecded2159443651e966b23055a2e4dc896124f55e16c0b90acacab032cb2a587bad3e36329dfd3bf2ddd43de12b97209ecb46c47b25437913650da86bcfe120514e468b88a5313724a22991cad90ef550d6308889b10ed42e651985d7217246da9f0d02527c2436e36991a8a27344e486d5583947a432cac1949117895e6e51a88e52f355ae6b019834ad9f2fccb678bf09fef184c31192dea6032afc933588d85c25952c38d7a92bea419aa42d0c926895f166d197ba9faf0d747eb555d947a066caae5431a88e4c0a7ebc55b261560f651d8c9f246660f29e7c4c5279d5dee6b4988ea9d337b4727963f28d143068f58e60a65737746f7588fa40a607cb00cd8127395dce6ee9772a79f2904a9e850514715ceeb9d8e5ca6c7582488450c58db24b32a5ac3f5296956d67718edf2b695b7606982f72db95af67738ee32d794c9e1138ee3264d5ad64028f912d6958967c58f8f2c494d669ac90c4a10b4214862535ba6b24d6a868d08526b544e689c90d0af6f5edc9b153b9af6e3722bddd7b71b8d417682e97baa69f4d3cbdd50d999de4362bdccc832f71540e2b189fd148949469288a32b07360e4519574f85c25d3ab8fc8e52e3d5976c45965caca359445235017a02e291a929d25314794c6698c8a32af8f5f1c51957e9ad325fa2bdad7b5146544468888a46a3af3e1c8eb56679f32599ab11cf8b2c45617e7a6825ab0cb2134c32566391fe598a8a9c60b22a54bde97b8a42af075e0c5195749ae922912850d59f2141428eacf90a2a14f562c8534f0f9e263c3c84e57a9834a5ea2be1d19d2f854ace9598a429f972fcc5f88fcb28f55f2ebe58e589f9f4e749d08dc4a4e3290c9388a4520524f5c8488fcf2e9149c652289670dc65d2281fd1a725b245c296ec2b525b9415e6ca8d9720ae40fc73052bba1d6422aa9eca172a79613ec278e56af4f25bc72c5639946a58e4bd3546b9bba51aa929c74124a554f6a9e8a3714724aec938985f2a0628f4136824d03364ee4a2493cf2211540e5088a46b0bf54f4c2f950314754f3e51a96992789617e522953d146e28f4938824d257628e40cd9449146a617c9e7559d948626c43ef91a8b0bf18a44fd86532d3219448ce96912c225f0c98b86e72a821dc29e7d2bb2a7a28dc9388a39289228d451e819b278a15e451d986f2a82291412680d52d224f74a4881f1279e29029e2c8cb2f632394a555271948a54f49388a3d14725ec41368a33146e066ca9e8221278a5a6c88f85792ab62904538985ea78b28dca9e8a3925765ec451e822104da28cc46c819b148a5a749e28a112c22460c93180d701b628ec7a686152f0656742eb9601311e5964773932aa78b28f4110826d1466236451b819b148a28d4aad8579222e460c51d8f4d01c6039430a950128165e0cc099659278a43cc86094e9120e5deaa74ca3314761854aad8a4529d227cc3a38fd6a9d3157c7fa50c18c2a23648788f570fae5df44f18876a4e3291c4f98907148e28ec3a39270af6354f4bd88a452a7a4aec51988d9147a28e4860857929d228ec30a943104e6037ca7097c4af63540c51d5743a5aa2bd493f57c594665f14be3919ca86328cc51b93ef14761854484890b147a23640cd8a3523aa454ca80919d2056174452091271e9a50c451a890b1212475490988e52e8550c688b822720ce5104879982aa9d328f486092bb146e28e40cd953d2d3a28eca74969d147a037c51b819b0af209cc88f8a3314765384aa088c1286153a65198615147a15e452289fb11b228d4314915329d25a6c31f97c30dce1d0ca9f9543216e484cbd89484a9d328cc30a8a3522a618a452289fb11b228f4a8094e9242661c47d697c3205617445209127236e3d34b00911728824932a74ca3311b228d4a80861522a618a452289fb2a865d0c37386e511d22384bac97c33002174489394e930721e9cc465431946628ec30a8a4513f62364a18978325ca1744be186e726023fdcbd88a411eae5834ad24fad8dce1d0c3ba588d8fd63bd49795743946a18a44fd954324c21b947ab90f10fd62252be8d65924cd4306522953d13f64aec51988d9146e28f451c819b2d3a556c4048a3521824fbc47c890b1212290cb08898d133a283c51d86152f8a4674be8902b0c925f1c2e897431e9a1e74ace91b714826234aa08fad11165ae452182df24995ae6a7296b92b1650d49919391214d5ae681498110a8a622a860ca39147a54f4519955b146a09cc95d880919c23144abf934f21825eec5e290cb2d725ee46579357210a32d4660949b19da43648628a4513f6236451b819b2d3a6004b088a3b193e1854be28ca92c0633a486b969f21ee5a7451b953d148a4aec51e8a39033628ccaad8a3504e65844c3d8a3b2f8a2024c0089fb2f0a5a64324911f2f66089c1148a41210e) (q (ReplayFast.packedGroup 6 0x156cb9155c7946a01b413e95c6b07b20f4529577f82ee07fa9cfd3f3234e1844b19563dac7a395ac2aca430dae259c94450658c5243c43f589fb11294e8690b91c0ac0358049d04f4fad524fc27a5cf4b1e9e41929bcd54f204942562ab8a50aa5b29142ad952cab6b3dc427f8a452b6a4252c2dc96112c6616ab8fc5572f1d46b6ac5806d24b54f864f593e0ab6b291403580650ab60b24ada9723235a438cb8f536b89ba486295dca351e5e4aeaaa5ca450ab656d2ae3ca350832571abd3d7a71cad52f60d69022a91b28fc2ed89b52eb249e2b89ccd321b14d7e3c091e0a3a747fca74cdc31cc2375ca745147a5e62b948a357f5948a1b94bfa56039466175c35092e0ab035a7450b9580aa7b04e481352538c82494aac1ca4511fe1b9c9745581947256042828a40a18728cc5e390c2a79f1024b605581ab02584452293cf148623e451d95832cc6468c71b953d19c228dc51c94a518a25604c3b933f30d232d4abf934f195e3304a4d8f55193e32a4b0198352d3e42fc9ab93591c8e212c420884d1d26373c52084ff1cd2474c51f8d6b117648dc6b98df526be5c4c6c797b7291a52f490253cfa79e39a4ac0953d19c228dc51c94a518a261dc99f9869196a55fc9a78caf1982526c7aa8a3b193e32a4b0198352d3e42fc9ab9359109621047498dcf1b0236349ae954b2f6e4dac6708a3b146e28e4a528c512b0261dc99f9869193e32a4b019835196a55fc9a78caf1982526c7aa969f1b023634aa58a412a7a4f3c7348a452b065b5471c937930aa28cc51c95832b0254f49e78a411b02338451d8a37294a3144c3b933f30d2327c6549603306a32d4abf934f195e3304a4d8f552d3e3634aa5939f0c862914b6a8e39217e4d5c9ac935d2f6e21046e7884b1d2639a47238a3d033648dcbbf983d146e61dcc2c583db07a35d46c4948d117637d29bccd6926f222ec6fa53799476327c6549603306a35cc65a8c512afe4d3c6578cc129363d54b4f90bf26ae4d646c6935d2f6e21046e7884b1d264de4c2c983ca6d728fc6b58d7330da4ee46ed936b276642b451b987730b142b6c1e9875302e42b482897872c7e22ec6fa539f948a5b5471c8bc5146621044258e9315f221347348a3b146e52946289877267e61a451e819b19c228d45ee8273273e35a4b2188bb1be9590e51d8c9f1952580cc1a8d73196a3144abf934f195e3304a4d8f552d3e42fc9ab93591b1a4d74bdb8dcf2466391c51b9379307a590c5f98bf12c5604e435d984f277e3cfa9cfca330c2a28f49cf97a91e9a45d47bb919d285a5d2cb4c882125c96156a9e88411b9e212c74993cf1cd2338451b8a39294a3144ac09877267e61a465a957f269e32bc660949b1eaa28ec64f8ca92c0660d4b4f90bf26ae4d645229583147a066c5208d8114e261546c69257147e35a49ae954b1bea5b546b997b71c724de4c2c983ca9433baca5053cf947213fc52054a19dd23bb4a5055699b465edaac0ca47109654f2bbfca3311b25dfac17d82f20af5db49198a3aa6f3391c522988f273a4ee46ed936b2766592cb3d97872bae58fc727981726f24e8482b9580aa7b5faca9e50d39476434cab45583ab064f3c4259611148d5dfea80977eaad348ccbb655839472560c2828a40ac1f0804b07558399c228dc51c94a518a2560c99f9869196a55fc9a78caf1982526c7aa956930b25c24c1a969f307a35d4b8990bf26ae4d646c7935d2f6e28ec9198c9f18ca212c7498a471082373c57c97eb1cd228f40cd8a451c8e3f44ab488bb24dd3f4651f8d69311e4ee46ed936b27663f445218e3926de5cdc6fa88bd148229c492b8a330c2a3e9c06f82732f6a5104a164fa7978a28cc51b8a3d03363384a528c51146a2f6ca0e95672112605c85695d71c9e4de4ac08e61214a47acb5293ed040a177cb535257947a61bca209256ae6f35a4c4793b91082373c6ed936b27664dbc7238a4510963a4c51c8cb5148259ec28495d72f0e393cb1f93792e6e21046e79817147e20246b48a3b2466327c4258a4715f2338451b94a518a2395c72c897712f2218c432885d1f4e151472b8e59098212f425f8d69146e28f40cd8ce1294a3144126953728f652845ed8ee9011e42248f59767178e507c08083ef07f245dcb6095e09f4f28cc5e291f321122f743218f57283a511c7d390a49fa328fc4048a3b15f223e44f5942313621f7c93c8fa3209a1d0c7e88fdf12ca4f5ca23861326055dfe51b91eb214a081402496a727d949be7238a4519c228dc51c94a518a2560c99f9869196a55fc9a78caf1982526c7aa956930b25c24c1a969f307a35d4b8990bf26ae4d646c7935d2f6e28ec9198c9f18ca212c7498a471082373cbf58e69147a066c6fa926f234627ac52092371b0261b46c493b9291a376c71b936b27666154b3d8a3320a25e1c30a963f302e4e84bbf88b9273e3d34c3f8fd123994e7e51e97a91eee5142937cdf51c8e2914919884b1d26291c4208dcf146e28e451e819b19c2529465a8c51148638e4520923730aa28cc5e286151b0261b46c493b9291a376c72b8e5926d64ecc4bb89792c9659ec8f997872c7e605cc3a97bf17ba2f6c3218f572f5209ccbc18f772fa961565388a3709d228f4bc998550452443c92b4fa78c424b7aab4d7eb147254f42828a40a92328f406a9490b0ab28dcc2a8a3cab07) (ReplayFast.packedGroup 6 0x3e92c81d447147554762ad834f2a394b2e045809f259564060309046b1ff291c8339300b1fb137487698d4a5ab2bbc96a55719476183cab858fba49e48629c1d383080563e6100816303b963de72389411c9159f651f88cb2cf963d652186db13664f9aa3fc9b328fd63ce51e9609242163c6244907eb1df3d341268fdab1db4124ae858eb8c4644ec44a58e9af3e1dd2c73d63f22aa37b2980ca472602471ac72cbc701e22f12c71d04902fa1dc2c70c0eb01de0df2c6fc5df06164b52c6ed6e12f955cce1aa9732b15b28fcc5692d6b1b743bcbc1932da65a28fa84ac5512129472e2af91cab1b328dc0b18201252d53dea7b9022b1af182430e925eb1ab067ca795597946e010cacb58d39f363e64a8c96cf146963467a68797231d417682e8c77269e55fc6288c4f153631e29dbca450ac628029fac35310ad536651994d907fd53b651f94ed09e1426e5198a3f0bbe426a8ead1d5147d46e617191b8a7234e4452158a7b14e28fa802d18120094cee99d8a3aac731a9cb1c4fe19fc228dabd2d7a51465521e7c69486a17742ec9fa56759dc259d2a5ed4bd276d41be85d906ea5034a0451b542ba85628da8bac8cb22e94e8657f93a0a17342e451f580593d66012c58cf9131613e9647e8fa4ae133f64b844f1f85c63c7ab5ecedf2d794dae171936aa1ef0fe487b568bad16290aa40d48114853f5e7eb8a46b003210cc0058cfad3a271a8beca4722fa4c2a987c08f261d51b61b08229019e51b2a5cc25729714c8e9918778a3cf0d7c8f3579fa4265e7aa31c2f728c54c9e76f9326ad6b3e2cb5a5453a8a6378ac66ca3d04425f3ac65ceed1dd252fa794cef31dde52faaa6ca3903365532928d0f91e9a494277ed40b28353d267a48efd1e514a6e94d8a36b193290c47d89e12811631e81b8ef6a73f4e7c51958c5a1ba6302c61d50720516306520911b14e249d2c5fc9b322955926520881326d65922b96c29d2e59536e1528a432376536c3698a3ab17b3ed4a3b58b1946e48544da98b0b1771cdc8df58b987c60f6cb6058b7a2ba0df2a29cde52946514a970c2a106f9475651990252eb247542e894e51eae4b8291ed23d147562d60329104a3ef28e413991f6b16728dc3d0958cb1631b44aac58af946a10540368f14a90f1b84a4356c7853e5b1ac56cacd24ed62ae101821320e562a681393c1042e41ca91ec60f247960961029824a517137494558a7a05246acc0d5253a4a628f2c52d15d07053c0690e8f0120fd628ec2c98a1952a4a8ac4fc3b7070162764d989b1146e012c51f55dd811a5772b76ca410a0a01b486696eca4b7496c097869cb13728dc26e9860b13328f4833905928cd3fd6523835d1fe9625e1718a40b12b3b9c77090e30abe0e92a75c9bf29d55bdeb7b9306b12358445089266af1328fc19e97889f4b1f4cad856f39466234ca805893a76a4a3c18f88d301d628ca87fca470e8e27d487f52aba1d64834955548f9f420e02855d3ab215541be9fa9834ae6b24dc84384a91fe13c0e7819106ab5728e49e0902702ee56aaa5ad3c729694b4e9698a42a0eb3c6c83a565f8f5e550a845ca39033e13fc84554779f8e51dc81455998abe56627aeca412d3a41e493990cd955e4a428b1ca3f1362458a9fbd3f72b2a4952a5cc3f929714b261b9837925914206523855b27864c42c3fd87f106242028f3c44923cd4bbe519808f07de04fc96451e39e9a09349724f19833628e29b1ca3d236650b41149362a33f28f4126919e9e3b408c8879675aaf259d27e8ca3903363f42ae6d5cd06fd526e6548cc329354d8e51e824d26c53fae7778ee9014a441c1d44f179e2e3fac78e8f1906fd3c5e7898f1706fd5fb651d87a12fd9620e5198615119e43e2784d1bd1e115ec632197b0aea70d9cba95005a04a543c9f8528d946652249d7530f876e0294093930ea17b0abc1c35207881e0b24b8e4f679ece290a9fad0cb269a31b4c348cab26624fd451d53378bb626ec394573387ca5952801ca35082a037cb88543591b250d2ac4ce47128a3922999ca37040a01147d4533ba66a4cea924ca35024e4922be5d7cb1cad4a5e94b8a36a76f408c9db97269eb74fbc217959caf3b0d14952564394761834bf754bf98ee31e451c94bf2c855e7e77c868524d13d8e7fc9028ae9b441cae05825842e46fa845c20500ca3fbabb1ca37220e4f1cbb154b989ce52e2a26ca35236a5134030826b026a422a9a0c4dd2a695f9ebac962320493dce38b871524f15b4eb698a42b0ff51c441990809fbf28fc4dd967ca8f7532c15e9290a5570af49555537946623642ed92e2af6b1cdc96d583d907260f2a65c34929955f0e87397c29f4f3ccc79692b2a93f527c8825859a4266162b9bc0c7257d61261ad9848a4df3c149b24f1f899e0cec78f4fd1ad824872b84cfe52646509292bd4ad2e1640a27bbc27f2e3d510e1339442a45b01b4916542ba85628fa7f0ca4314765fbc36d89eb0c26473c9f38fe2a843508451f564d947e2364b268a3eada727acb69528194761b549408fe1262947ee30a91faa297290c9eb92872ede452a8dcd55123724a3aa9ecfe3250d5b4e52189bb2da558e651a96392a79405680a94fc9e7f56540925643841e409abc3d54f20515af60af81712d7942b681390dd00ca0cd2a5ec1b52979520ea418a3eb0b3412483f5723948a)))) (q (q (ReplayFast.packedGroup 6 0x66548425057a1924d32c6ac43f31a9658e65a923332c561de160953ab1f313a4c7c5955869a6552cddd9bb142e61dc670905721a166ee64f9351148e319482e8cad26ae43445098ce0a0af42fc82b9356a4a728f43d79252a0af327c6565841b08235aa8d2c17b23494cd699a9056adff5bfc51b59b9a596409a922d0792d3a28e49518a952d55628e51c92132092628aba1d743147d48a6b1596b7245247caae4c3b32b913bb67798eeca15742ac92256678f364bfa7f2c79f25fd3f667ec8fe50ef55d361a7974cb2d3290c4f59968a387156c8e157e3afc6291ac64ca4313c223ecc64902915de599acdbc6130f02226c96f57ef9476184cbf752999466176c7e257dda94a28e2af7d5ef1489439e8739434a52f28fc94b97dd25314e76b4c864b223d4f2e7738edf1dc6291c8d893cab03f607c6c0939cb36b09fccc5567387fa095cb395045883e140482252e187ea4b82cd9ca3329fe3eac92c59b19e3642741be59afa046010c78e595991ba6562cd6c8f923b15d464fd9750b357258497c59a993c24c02cd3c2eb0aea132acd2c2e303623cb2a96c06d228159feb3f952ca36f15fca8a54ffa9fe46da932cf4d0f2a4992cd1c41501be0d541ec59a18b0244e2ccfca3900da57428eeca3b0f424772ccec52d0a4a5732839ca37136641cac50d8a120fd601e6c08a4126ba4d84c03957c9ddb3bb415d9914b33746ccb3ad023249e00fcb3a5687ad0e28facccd15d24f1665e52082c105e649caccad49b1ea9664e35592deb2a728e40cd9952a33726c43e9919ab323284452357ddafba28cacc7d5792e516576cae8a44a22b471c5609114b1af2154c6b58dfa2ba637acc6d1bb13c2584ab07ca371e6a583acc4c55f3311662e284971eb3130d3cc21594fb29e28dacc3c5d1307166165198a4311b21f7c9f69603285e40a2770cee71dc2291c22190e4b3071fb4bb058c7b18e514ab90c24f0ada13b4b9055dd869e408c83395dca6bb4d746c08d8cae675254b995981993e526acbfd15d05520ab48b18a42b2fb0a7cc1a587db0fa285cbe45831a046438cc185895883202b41609894a68b432c9a2597b88ca11ac94b5979811e0f241f78382b2ef237ca385975824e029409258359de63bb4ba6522b94861f644b29932b23b647491557c9947a3384be49834b2e731b4c3459719eaa4364be48cdeb26764cc521596f9cae468c2298a42b2db412cae050e98aea43a2c62ca411de23bccc62595b9de63bb4cad596b844255727bbc5711eed496e519925b25cd5f86bf08a32a2bf28cc7ab915eada35b445215969948623f48fe53cb948e15d49e590e8a5eb29149788b0125e95a2651f85db2d11552e52285052a95659e523855b085e453aa15ca3f101228dc51f89b5285565963f387cf2ec1658e6608cd6b2c3291c2ad834f262159a6523834f210162764d8989ca86328ec3ec891528614656523834f232950ae5198a3f11a6176cbfc942b2cd156ae8fb95aaaed310241d89768afa75c2cbe958c5881e63129e8c8d3147e43b49e85145a28a427ac78c48731e156f6ade8f5cb2bf4fbc824848925e165769eb9146b2b7441c1549852ab6f4574adb5959919252aa8bfd17f148d655e523855b22f9566e523959b156e45f2ca3d9471489655616093d0b2a705d4100921cb2a3567c94d5939a84e506ac4ed89d22ee64e451f594f8092081494f55b7a5ee56dc93d91772535653680098acb287650c51c594b8fb262b293ed27d146d5856b0a98ecb2933e6c7cb941aaae31e5cab859478dca29144b388f925e1651651c806d147205ecca1c50520fd64e6bcb9938b283291c2ae917ca5bb0a7c96e5905a04a4604c82593fab164124ae8593d8fb240a2bedd7db147d3c06b4e8f00ad535a74b5458abb1565b04528821920e564ee824921cb27345dcc4e92c0b26f28d435288e124c164d6ac5969d20fd64ce93d8ae3251164c6521869f0d4253f44f2941aad575a74b5558c594820b84c62511391b2444ac97c60f2f0564b64dd86db2ab13ffe7ff8a46a1f7151487d5837ac5652b4c1b94beb2571354a79562f9f4258ba796c4d509fe132a79acf351e5a4872bd2d8db2f493cce79c8f33243964a651c82053169649e1529848b24b08049fe592389aa5fac265527d8bb649f2ba3d74724a228fac90c5d12d0d647e2a2921b055e25a4240559590224182906d20d095a12ccaca57d78bae177c81497d71f514496b4e9198ab5356a4521557594861514c0e9575224a058c813557594860ab4aba53fb8a8a4feac4fc08f313d578681393c1008a5782c8ecaef247d5e2651f82af2f1152d6a5a929eb23761fc91f591994724f1c90e5757a36a5c34bab5917948a13ec21f9220b22b0d3c88383aeb227596481190e330570a8cc1550fb8ab643ea8bfc55b22fd3fde0d482ef29ad54de51994130f42185456d95369fbf174c7ef57f3948623e4b03565facbe5fccaa1584b8daa612a878d44721e23fdc81459118c264b7ac00c90930015dde79c9776b0ef4d3c82e957f269a318cc3b8c4eb21f03440209674a43b28e490e8a71225964367ae841f14815f4ea5697d3297d3df62b9971e9eff3dfc7be923b2e3d451e8a38a44af93088451d8c9f2f91410e1289042b2173bdc8199452aa7b28dc52186db136663d490a953cb213089cbd1590791a2231ca385905abf2) (q (ReplayFast.packedGroup 6 0x5e7c85b5817b02e58fa9d4cdbb22aa4ea2d36d62b277d69aea5d99beaec70d3c1fa804b09d2688ca5097629f833f049815981a44e6604cb85a699cae3964b1e955713025342d33c34f220e570ab5fc7812d7d6996b3d94559d265152c7ec43f31f96806afa962eaa773194a4259ab938226a4cd550cd94823dc4866953ab49f693c65e593d92c62584a6854efa3765b44a778fc732793ec67d89a00b4c7549c9f55a61a7de24048be5a5f93d61f7ca1788cb10825084a1b9504b4bb5b149f39476b4b75344930582190826082cf9ca37189e52b4cf95a59abea66ba791cf23264d46068269180b4af1f6449b5a55ab16412495e5683a32e6762cdcd9cd3371606ec0d8aef2d05607ec0f8dc2b39331b4ce45a5393f64ffab41cfb12d05606e7d8981ab4a33e547cc9408b49f4cfc8419846b24710d4c9151e1a88e4782c5fca4311f262fad26d2332e25692ea8199d6af1328fcd119789220d68c681b820f0e75486617a92189e2328d420a949501b23c428f0d1e1205149a6c3193b89e233c4493453e194861f7c9f058b7b26646ecc5b53b19482618c9c293b134615cc62429730ad635ac490f5a49a5ea4124922500fa01e633ad23c2af0a8a3c6ad22d62f07ea0234d105a43b0f65522d20cd73345568fe245848f20fd68f6be99846a46348c48144fab9f5e3eac8df5a3bad1a65948145a39b08e465ad1bc541238d68d67d78fab2505401e5ee868b17b53f367e69007205222a4d178a52a89b28d48da8137289968ce0be8505314168c68f990d2b24f10ecc935a2f906626ac4e0896b25f168b62ad842f261168ae99d99eea4fb49f451b5a2987120e3c934527d8db649f2d13d1951489436e52189eb109a41348e090daa66f1b6c99b52d3887a4b4a9efd60b27bd6896523855b087e4c22935ca35014a04c4205926ab4470abc2a28384addb290416484192dd96886157854506f963267ca8f991f3a6322d0fc48d09226282d0eca3903364f1c8c55a1b942e3382be5d3d7126d4ade5219659256d654651d89eb216a41acca89302a5174a2c51f588d86aa0f84c4659cfb39e38f2b70d6e12c521afcbe55549af8a5524bdd586db0da5dead0ccdcf1bad3c3eae08f0f06fd4566522842f22b1685eb1594beb42b1a9c0a18a32b4270814032929cb42315442a09310b41f658c650949aaae355c451d53dfa04a57e43f693de9e5b10d47965a0d9246249c96b5a0b946a09ccad25a09a3762784cb059e1947a15e4cf0560d9466583430792e2a9e706c4a795a0784ce57c2d02d85f2702098ad01cd75240968067d59276b3ff484c3d7911eafab5f5491e537ba146617c9bd825eb2570bbc0da992ab3fb370c6e298031b76232c6b552a7948a4ab455f92a6b3f74ed41f088c2b3f31414ce65499947a0324a4c59a9a37666a2c51c77731461dd2cfbce5713023962cd3c4dd334d605e6e79816addf5bbc51f923714815c0eb818a40b3eb67b4bdb59f3a90a6112cf8d7d3308967bebdd99ed9b023622b17d90f2045636e519932d31b658bca7f5099946a01a484c5223947e55449115181a302530c81259eb9e9a1e548c759e9947e460488990249feb291c2af8ff4b3cf06e4a9457178c86234cb8b59e591a6416acf1c577086a132a93aca410672102493a5069ab3e1b6c521854520d149f651b89bb24f9640651a812932014cb62ef932caf7346f495e50cba1965ee46329344b3c328f406f8273223d6286c508a38b3b3676451d59dfab3e0bfc94d59ddb08a676e6329484b3b348ccb9f4fcf9f9e375aca8cf4d32a14766baa930b14864fbc8ec59d7a37627848e359d58aa61564aa859d3a5023f1cbfed02927ae5ff2ce8d1070701673eb1f990b1bd9673651c806d04e63cbace5ca3517b6559c9a159c9b0d2420c8645371a6e228cace3d8452106433aad0ca3504fa5682a45c9bb291567169e083bb077e5b027efcfdf147d478e7d091e2b33f28e4139999eb0a3156c1649850a45b48b48d6509780da425ace1c7df11964b5ace0ca3b0c2a27acbf6573d92ce1cacb9e58b1947e176c469923ea5630aacc2952afa55e2a9c95850c9a1925ee46329484afbb4cfcc2397dd189d66569a89994b37b42fc913935732c666f2bebd7d7146d64e64069938ab5356a451f52aba5562912829d05720a55eee6d297baa77336949dc57b79b4a5eda9aecda327715a7eb4f935ca6775a7c6c7557daafa4d7286cccd521b13dfe6608cd8a0bb4174656534fa69e32b2913d34f195d42fe9a790beaaab555491350cfaaaa433a99fd5551955432e865933ea69b432c9a650c9a1924cfa8dcd1b9147d66fe4dd99beb2cb65948125431922650c29e8cee527a157860cd95e0b31f663c51e59a38af2668ab07d60f14713cb61718f2cb25710b4c954f799ef23dfac89d10f322542ee85d933aa3f747ec51d51c3a38629128dbc2f5236d54b6a968a38a1d343a4523591db23a28fac6bc65131ad65aecb58a3c9eef14247bb5113a22628fac15c2df305543ee1a790fab21310f4c84590f85ca643aa43cf91290d46960cc91a4b36f188ccdb519ba33628faa7fd4ff1465445688a8a46ae430fccb90595b8576656ac00c80730013e367c698b09e3f3c7c51f56bd83565af2c04c6db301166fe36d93d70fbe27ac49b4fa5900a21447d250ff91f643faccad357332966f67aa9084b32b) (ReplayFast.packedGroup 6 0x28fc6b494951e925564b088df5178e4cfc64f96b9219e690c6b9976d26ce5decb258dc3265659ecaeb934722724d248ff8e612ee2391cc7b9a09250d67be88480f501f203ec64f8bc71952433cb5c976d2d3e35d4782933b33de4d9c50c8a3d04e603248848f4d015265d41a7806d2346512451b89b31cd257c4aa082272e6637d4b25972f044e45546dd946f2656373c6e183932ef66674d48572facf6575c9a39139269247fc73097711c8e1414797972f31e2462ccb096e129dd42467a68a37148626cc36d95e51f6a4242c34d1392c8261a49a4509193f6290c47c89b30db642447d285d3288e596cbff90b50c4e1824ad7520d942e28d451e827301922914520806d0a0a48342b9856d069e156c98384192b4a4aac88480f501f2148ca2783811ea24aeac29dab330a548365228a410a0a285c51e8a3504e603248229901069e156c16493072b4a4424af880f501f2094490692ab255a14940bb99d0a60f06bc0d58a45146a09cc064855b2bba3b9422182c72cd251e42a19307208e483420e857328e94c1e0f581ed260d41d650890752b8e290283aca1719c22f7482b8a352892313c864922732c63d5491999bd196a41d41a785452b9228f413980c9320245546e78dbb356a442464f8ca92d725a7c7828a4100da65d4ad28f63204e542c07b80fb01525af415782a52bce430c6b495dd05ee69046fa9778b56b0d3c51e8a3504e603242a281ab035e577477282a5202e57041c78f63148141d6508834f20e96ace1e383cb14a15de6a3793692cf641447348ce1147a3bac7778f2933f2613cc228a191c8e5db49b99385268e370c89c8dd726925904bbc5075942e28f451a8273019241d48848a4100da411c7b180f901ea0e4c7fd5075942e28d451e82732c22290403681af0356437c83a82292ff6405a83ad7fb2ea953ae4d989b529d641d2d58cdd726db59ecb20936d2c626abe9b99aa0b53f58c4d4f59cf9c9229147308e631cae3964a548e4d0972673aa62ce39298949268ae9982aeff4f04bbf9026b4eb29142828a3534ea106492491b4b48b643c86f9a44a0434084a689102b55b0d0c96757fb946a10641d197fab557370cd54d77326916a9e8419972b52f4d1cd4b5aa5a69244e2d51c8850ee9414e864908320a5531671e94c4b4cb4d94a37964b34c96a869a39a9f9cc26a5ed4b9138b53b0a94ae05869b0d247fad4dd64b1b864dccd4cd32b2bff4d1cb3d95ff227157f6afe9348b52f47fc9a455ffabfe4d22badd46f2eb64d22a62ce3914864d54a6291ff269244e48c38fd3a6ee575c89f8e46b0d339849bace3d26a968f6be295491f3a68f28b6cded22d94eae9d58e5ea8d351a472855d7abae4dd29aad5d71ca14da66ed9368a17f42fc9aa5351a6a24d529abd0bf26ad4d1e7499346a6973a4c9a553499d264d2292fcfa124bd5f5e2ed97d6b373035ccdc54ef8a8a53bad13da2714855866b0c8a38b523443cd48554f8e0e553ad2fda5f147d62de8e798b6b4c7698c5215983b3064092d4acfef35293c8e7918a469ef3284452353d19dce4f42af0d5e1146d56feadf8a42b1f3066cc7c5a31b46228e2c0dd81b147d68461a79a10a66f1e8499b5a2db45a291ad19da33147167e6cfc8a389ef73dec7bc5331a67e4cc2821c56f208543de2b590f6b18b631452059e785f2679ab9ec6d72e794abe9578a42aaab4cfcaaa58d78e96635acaac2df32a964260d19908b21f3b74c875a43b486290299fd0cb267d5e7e4fd979ea0a7414cc34505594a651c49a9542fa85e5412955ca45241a1414955817720a9435e7829366adff5bfc7da90d6ab7f1f744c1926ca5033ed47e39281205141162aa8281208967de1049104ac7b58f4cfb95bf1fa56a5695e91052092484caa1573780da06d417c9736adc328dc2ec943cb16f62dc9434fbd9f7a4a0a969d2d31485469611391a4b1bb637435c96e0b52746545215a779466175cd3b57a59eae5e92d48d9552c5d6a3e819959134ce3dc477c9506aceb28fc4d88227045259d48f388f922ba507c9eb99329fef019c7fb531da63a4eb2ce9cfb533a5410e269854b07f2410ad46ca330c961c0ca155975883201b4cba50978152425ad45c809147e66945205a89946e080c12a8fa8b4d339847c991eaa12758f4cfb909334d168f6d1e96b8b50f45747b253e9ad72327c65450f789b643da7ddcfbb0d395f7ebef8a3ea2cf291c1a79166aedf290c4f5976f27ae4fa2b9ec6e52e793d8e84b8a34aa9f28fc4da954f1ec56a16c879912adf352b4b8596f8b507313c9a25a818af25c6a9d9cdcf276569fe236845b261169f652281771e6e4a9aae7cf931f3a5bbc9df91d122ca0edca8195ceae37103c170971aa7674ecccf68ddaa773373c8aa9364b3db67b49dc5a7b8ae2662ad3cd03d212969b65f986c117e14ec665a938530c64ec48698f9934d942b6b9190acaf171114bc55763946e066c1269762b13b01848c555b7ab6e6272c62c2bb318969de36094fea9ef5254a7b5a75948a10bc9105a73af323ea2c7cc24d009663e2a5aca37009652d28e5d1cb2ada6712778d44731453bce7798ef12e053e4e7c98f952ddd3e767cd8f9d2ddd69c67748eeb2e055cbeb978a3eb4df0d3c2a2846f09a6459c2ab996cb387670c51f56f9adf252fa902cd692ef648149dc563fae9a0aa4a5f579fb4a6))) (q (ReplayFast.packedGroup 6 0x373cc0188e50c525db492a8fc1308a562c3d69485231658f41018c4eb4bb285c51e954114861b6c4d98a3f21d65cb4824910b2a1e2904404928712fa261452282c92c0e4574c7a834f0ab669747c386251fb257e47df93032fda1e043c299032b721764b8e930f263a4b1c7b8957b276a6472d2eca17147a550452186db136643ac824910b14822024b03915d31ea088411482272e5a40949bc900520563e7cd2e90291eca1e6cb5f89a724261eccb48919f319e077c94289c9270e1cea80ed0491f82638c3bd88df0efa40727eccf032d2a3dc4472971d2b713f067e08fd931853c0e312950922a6497c7818382b17b3d3412698bcb2d3285c51e8a9f0452089c8798a40b4b71884d2d50f3a92a54527e0c7811f8143ae7a6824d1f6a6972b5ed17f354a629673491feb0134fbc2179809148543ee1f2835d142e28f406a85790ab64c5c87d8a4333ae6984a9596071f4262927b4c9b50ab64c5c87d8f4d1486563436d99d734c217642e98f68a6f35a349bc5643aa1a5a3490a93789e171b9485b95412cbd46d6224999aa41339849045935ad32543cb4886e72a85499e51e931724ce03440679658b0df28f42bc986eafa31514be858eda00a4de4ac594470eea4124c7699352da969d62a2843b312150de52186db142e28f40d881ab2af23c2486f808d128262dacdbc29f204d5fee3d687b314a56406bd886673165474e8e99348a3fb290c48191fcadbb4824d5257ef8ba65792a8cd0532f9150669279418a99328fc32188d324c2197c8b15a17b08a685cce3552f8ca2497ca84952eae6f4124ca15539844218a4aa0916926465afc88590290ea254e4cb2573bb032631cb9d505b91a6416aae3ce3729395a8e71e8e611c9a5a8cd52d34b35494c4eb70918a9ed35ffcd2e59d398ca5212d57d77123466abaa9cc8532a714de6a879378a0eb4124b4e92a8ae5b584450b8a35289228dcb96907533a628fcb698a41147a032450882731ec602a4ad2812b1ed2662ccdf9313221203dcae384ff249e10d426597372992438cbd755c7942e28d4a248a3720ea5cb452095c733a628f40648a3f11962024139931322123d34af89541301e546451f89b50db627ac47c94232fde5ff2a8cce391ad233845ee8c4f2192327c65496b91ae648cc65a95192b4a03ec5e390cf2eda5dec82b922732c63d5499d92052dba37d4cde957d33ea65d4c8096d3309e2844097806d1cd25fec9198bdd146a5464867976d147e5b4c40488cb1ad228449178841336e50dc9b393bf1c72592c6c098031b8a6a4c9958e472cf669d2bfdd3b9276659ec82895d7268e44e49a491ff1cc25dc4cb38e46a627285c6708bdd20ae28d4a248c4f21922904ae399bd244e658c7aa99d31ad255f451e80c904e6327c65496b91ae64ceccfa99bf331665d4c808a372e5a41d451f96d3309e20244658a111ec602a477c95a5025604bc20c8f6900da06c40d795791cd2596487190310582283450797af34d638e49898a41142e28f451a80c904e63d8c05481af289228dcb96907533a628fcb699659142201b4bfd914ea6274c4c16094951ea613e493953139bea3604989841900da14148da855b093e4a440bb8f0aa627391caff8d951b2e589c7c98f9d218e4efcc3f88392912184c989991114a64c5c3cd954110d63f72d35ca3f13d623e47ef94232ffe69aace9ca351482285c51e80c904e63d8c054972d20ea512451b990f33a615dc7ad91091e9a590c50b8a352892290451e8273019228dcb968f630152643cce985771eb64424ad280f501f26404c8996bd21d60aac879564394861b6c4f589b311f25fbcb2199692a7943ce2a297669eb706acabc99130582290cade88f91e11674e50b8a3d1482643c51a80c904e63d8c054972d20ea512451b99bf322658bc521903105821b6c4f589b311f256f4b68915d23ce3c24ba59109209e3d34ce959bf947a06ac11395f0a86f28fc4f588f90fbe508ca1b99beb3a728dcb21921533a569d67348a352ee24ddc9a39139269247fc7308e571cb212fc26090eb208d5cb6b968a3f148229142829075142e28d4a248a37147a09cc06489b5320265d4d3a8a430db627ac3ef8f5b24da5c3491056dd844e28d4036827301921054b6e90f31e2258dc07c9654ae5b290450b8a3d321e29142828a3504e6032420c99751ec60b24aa580a921c658bc9e1910f2e5a42b2bf8c8693221674e51b86db13d623e44d999d2abff61ec6b993b91b12592cc319373276657fa7e7d76d1f9e5902af3d16d2989603e3bf980ea1fb4c442348ff0b53f4d1cb209a9ea0eb284483a5a57a7ae695ca235075a0ea285c51e8a35019209cc87e857728ce08a40d891092bce29027b4ca35019210340969636abcf493c51a806d09fe09442bb81b104e60324ad2998b083203dcb9b95e723620b042659a11066a3da4bf859ef9f4a4854cf74fb79f6e3ef2cf7c9bb2bca598c2e99904a0eb284483a95c7148148368dd97eca0eb285c51a9449146e41d452186db1c6e36ec5ee9057189e43249138a3d04e60324a8c8ce1196a658ccde92331eaa48345209155320256947b199ef146a285c51e80c904e63d8c054841900da290c47c91a319c22f7482b9449189e432491399631eaa48cccde8cb5146e26cc36d8e371cd254640d981ab1e1255e4b4e82c11b02601cade92731e0a) (q (ReplayFast.packedGroup 6 0x54bc5e39a82ac7f0d3c1fa989f31963ca4b1f5835b4ba14bccb48df5148a10fc734842f1c6e14941a791551b765a8463287010e0e26cc50b8a3d0442327cabf934f32c648cc65a935119c23d549ac8229044e2a7caa08e492e5a3964c99915d306a57041db94bf32e65f24b4f8f051482680451f8d690fa6690490a950f26ce1894b259373268e44e49a491ff1cc25dc4b3d946f1b9e57e4990925f2b4d69765089a5cad43285c51e8227153e5504522855b2e5a5a84875986513d652ecc6793ef1206240448291c126f240aca9390e32015633e50b8a3d21d608a41138a45319e110cc048a3f2c5e2902c67d54121d627aca5d972d30ca5a844d986db148a156c520850505924884b7584a92a4e47f49bc500ba8f25f8a875d0eb27de2404b9150eb9422285c51e8a9f04522914b9184432af25a848ca89b3087e5d2c52082272c5e4f0c0358a3f1012283c875949917b64e4c13a972d23660884b488d811b76327cabf934f32c648cc65a935119c23d549ac8d692afa3c14164940f20165a748158e690a4a65a46fa834f0db63194c6799c91392272cbe49389271e403c25a8483296612dc2579525257a627cbbb98a92a2e5c32807d2a72092403c8ae8ffd0fa645a43129056a01f395c71b89b30db62a7c11095411c92581c80c900f2e124edca12500f930e3e5c7ce95392bfd43ae51f8a0d20165a744d986db2a82291450b8a3d1e9a0934119947f21d6527c80789e51232650c8c589c9090645249c488c7130e4004a4156a194225a844f58a17147a5cb4c3289b30db6089c54f9541148a156ca4593ef120624148e093792056438cbf182c728f243f4adf926d288e457498193cd10da5a347ef82df1481522eaa08a3d297667044d98229044e2a7c522855b2916473c49b8a3f22b21f743ea92813256129c23484a1094668b41af90e3236655e49c9902b00824094a4390292066409c96283f107fa510ac95ca45085e2a7caa0855b28f2419c815992b204a5d2c83a9294a5033d341269280ad4328441a789b30db6285c51e8229044e2a7c522972d232a5c8c9f7843f0a4a110c9e199332e9646ccabc915d2d3a570452082c92c5e01ac51f87d30fb25a8454f825104663dec80e56a1a7265a4413a90570c4a45a495392bd069e57041da83b7076260d450b8a3d278e5a84bbb8f392ab24a328b4ca17147a0884aa0972d209205dc8b496bf2b665d3282bc34f2b820ed41db83b1306a40acaa08a17147a409494a9049254e4af49e396a12eee3ce47c6928da51a3becba65aa9a68e370cd549138aaff55fc82b91dd989e51245ed5723b4ba26745228a17147a2a7c8ca8a43044e08a45209a91147e2834404855b20c64124282972324420b24b969a5d12062414a879a09069e4c244d986db044255048ee8911130625f44c098bd27423e1c78195f91f7e4c0c3c08785288e56e4987941f351e231cbfd4f03ae5a285c51e8625148a2a7c8ca8a43130225f451f8a4105920d3c2ad96951e06549c1b68fb1283e1764a8f88c724ee5fec7dd51dd942e28f41109233193e32d49a88ce1044e08a45209a911ad243445228a9f232a290c51f8a0d10121414b91922105923604b969a5d12062414a879a09069e156c98499691bea26cc36d8e371b7655047248e5924da45743ec91dd1f0e18947e38f032bf23efc98195fb2fda50c43c187812dde3f2c5e390330bb24d849a691071e0a4d3ca8f95d532c62f6ca83957b1eaa414c3d9923f2f92231caff947122564be473451dd942e28f4113822914826a4451f8a45153e465452186db341226cc93687d922ba39641109233193e32d49a88ce11ad243442ad906320921414b91922105923604b969a5d12062414a8799691bea38dc6dd95411c9247049bc90052056174ca18944718ca562c7b295e51f42477482e8e69178e658c7aa98071e0a65e47ac90a9142e28f454f82212a825cb47cc98d32d7e54fc86a9007110a5462854d0a9272a21649fa862935453d665e3934d22ba28f454f88091b0237d41a7950929563d641c188152fa6441c6cb99731e0e5f24948838d2bfd4e864c0897d122228fc506890512064e849bc88c72a4e5fecb5f52f9932a4be2781d72d0c4a291452082c90a0a150c1a795410ab6454c92f8f031ee22394ac8975300ca3c1c9484fc79e9a0934a3e8fc72dfd5466a8c95feb2f31a0c344877a9e072914282972d142e28f4312834f2a82542492f8f03070608dc11c91071efa019480ed3d923156a9ed5390cab4bb291450b8a3d153e46545219a0934220d3c2ad930932d226cc36d82210452089caa0972d2c0e63d4943915d14821414d489063244228fc824897d095e26044048a0d299a442ca879a5d237a4854312901d069e55047a682331f8e3df4adc997929114076a4c901d0f665fec46f88c729563efc87093030e32646ad2ecdbb1b02291450b8a3d153e465452186db136668249438a410a0a48844c2822704526a4451f972321aa08849198c9f196a4d446708d6921a24d84782972d069e156c98494cd2a82418c824910b2a1e63d425b97d3141a2024b03915d0a8665a46fa8e3722aa3924d2e80c901a208dc11c8bdb1eca3df463290571cd2269ccb9901b33025f24d208d7326ce3624b2598631b864cacb3d977126ee4d1c89c934923fe398473190931c9a38f4b208dd7274a) (ReplayFast.packedGroup 6 0x55e46279559054a2f1cae09aa7268a0e441db97c9347a373c9dc94bf277e35cca3798451b1259ecbb6986320a2600c6e19373274a6a7aa3ed47f2f9269046b993671b1251f4c3f9471118e683491f85d934ad51f6b5091a32a0645546dd972d28fa4ffc9ed96ef0c52618cd585a79a2d2503cd3c91d3249e13fcd3751d39cd2269c8e98c650e0e1dfc9f396ef1b9e283cbe2936528de61fcb3d98b120a22f1c9b99aa7268e5f2489c8d73269236248ff986329d1474eb508a17147a23e48b49a79281e6a146b48ce12afe327c9a799631eaa5d748d18dbb196a48cc85f93592afa3c1451f8809136a089c11490f31bea55048ca8e4722aa5cb473489a718ca474caa0834f2d226a747a6825109f242d482593d2a3a74ffc9ed96ef0c4a18a4be291d3242968aeb4e8c6533925f24d208d7328de3624b3d905126e64d1c89c934923fe3984b1896411bae370cc318d952e06634e1918f2ea7cf18a41c88f8f320969e650b940f2a820d3cb968a3d0c421e049ee953f2d665a44d4e9049243a3d3412884f927b242d49e9d52527a5474e6e793670fa647a4a378bc72cf66a9c82897c926e635cc9a38d892272618c8e95a9daa8215141a7921315ae5a443ba82512092616490e806b27b26a748334f01942e503c4e095032e5a28f481a86210f024f74a9f93512d665a4482489e51e02487412897fb204e0834d3c5ab19b9e370c9d99ab0a8ff6a9ccb98bc7294a64b2a3eca17281e5a844e095032e5a28f49098ad72d221dd4128947d28fe41244f2921d2ff60864d3c5353a34636ec50b957f269e658c65a9233217e33847aa93591ad255f47828a3d044e08a48798df5147e55048aa972d206a18843c093dd2a7e52fcb5987ad127e65cc8cf97c9189e5564d208d73178e4d9c9a298452eda5dec6e1932b2cf641449b9934722724d248ff8e612c6259046eb93a51b9e600c89d935322dd69be265941534dd45a60d88f08a6a31e049ee9835a8fa5a42b03d9732f915a8650896a0a3bb432c8ee9052a55328f48d9987333d63f82b50ca450ab65a84954834f2c22285c51e9967148627ac7708f2334c246ccb03931710ea5b7a954ca112551663e2b68543238d62d69ec98b5220d4aa650b8a3d148a4aa4222844323665a84b08998f142e28f4522855b14821414b08978f25524fbc21796a1069e4724b03915d088a110c8d993170496471c2a08543148626cc36d9287306a54ac2579350b06b2904b0896a1148a156c1a791c7306a37d450b957f193e4d3ccb1935719c23d549ac9233196a28f49548445088646cc98b824d189e10bc16485051c6e45546dd8e491cae4a9c8b48a451482141416492a71cae5844b50855b069e471cc1a8df5142e55fc64f934f32c64d5c6708f5526b24aa42178a43147a111422191b3262e4724a959233196a0934627824b1e9a15042a189b327de1b6c94393e71c6e45546dd8e4903662a640d7957903be57947f18f7b2bba31949948c770cca634cb228bdb178e41bc869969f1aea3c14d1596d926ce618cb258dc326e64cac87d9456a2d357c413981e317b6319463b90c9290a32a4c2296b92eda5a7c6ba8f0534564d9cb2593732d7a3984bb8967b26564e146e1598fa72e663a9a8cfa12e695e3e13a978ea8af515cb5e5835942e28f452292a9088a110c8d996a1262e09342178a430db64fbc1a790f3301a40b451f94cd242a3da2b9ad04b2a4a0e0a87dca4522aa5a84b3d96fd1bea375c87d83931b9d4aa65088a450ab65a841a79611261551e65229479255205ec8d9572390824f12b50ca11142e28f452296a114862a7c8ca5a858452089cd425a5daf9235cab50d72d2d421c1cd2e93ef12024704c329722b4bb5a84380870713661b6c522855b2e5a6974c3289eb209a4854b4691fd0faa588c2179734b4bb5a8438091bd13661b6c50b8a3d044208a41138a9f2a822914b96834f34ba149422193c3236660d45208505059268040358a3f26a245747fe89190fa6570490a950f076e18948b495411e9a0934119931328ed45a6a4c96911f8245a47b892a72f724a44a598f0ca6a336ec50b8a3d0442327cabf934f32c648cc65a935119c23d549ac8a45044e08a45209a011ad255f47828a9f147e2024d2e93c300d60b2428298352d4246f422191b3281e14bccb48df5087e39a42178e370a4a0d3c8aa8c650e0e5cb4b0395c513662914d2e842f0db64064b038d811b76285c51e8221193e55fc9a79963246632d49a88ce11eaa4d641138229148268046b4957d1e0a28fc5068a9f10124f0c03582c90a0a14bccb48df5087e39a471b8525069e4554b508c650e021c1c8de95410ab63924b968f4d049a09441198c4f1ef65cdcca1918b27b2120cb7095211cae65947c78dcf2baa4d945ed964b33925f24d2095ff2a7236546cb87ad0f6660f2cb2ce57147e28346b48a4505921c0438389b3147a088454f95411c9248548f48bc721965f24d2093672c9654e43d687b322de57fccb29761288e22443ba55c5a9325a448848bdb04ea6724be49a4126ce592cae284b5090652cc25b84af2a4a5ee4c4f9777204e3bec9d788d3282d571651f834f22aa26cc522855b254e54e40bb90330bb2441c93b951f2a42512a7c7c6511f1e57e4990925f2b8954e654f8e491cae4a9c9b99049268e54e489c9a839b9e5d6aa97c6292c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x155c4048df52a825a848d1950d069e455450b957f2e5a66b438393e71b9e4d94b259373345631e4c658f292e1658ec3889107288e5494a4790b4a96f6a448799311147e46eca66905f10122834b62950f22ba25844b1985922d25e1c0688f65335a485431294b727ae176478093db20d61eb4bfd8fbf27ca237c46154b78f0218248355787947e283440489b3141e4d449eb85d92c863c043129835b06a4f6a780cf01147d616651f8a0d101226cc4e1893b127e54fc9eb85d92c8618943ba8f018efa61fc9f2923eb5535f24a5750438ab6391c2908dbb142e55fc9a79963196a48cc85f8ce11eaa4d646b4957d1e0a5a8452189b311f228fc9158a3d044e08a48798df52a82468c71b834f22aa5cb46c08c652eba410c2ad8e470a4236ec50b957f269e658c65a9233217e33847aa93591ad255f47828a3f147a08a436d96a123460d3c8aa81b10366066cabc8e6928fe5564627997d2f922f1cbe99a411ae64d149b398452c965db49b9977b3551410e924904326ce08dc8d9964b20624dccd348dcf28de59ecbb88e61354a47fc4cc8e68a0875a842ad8e470a42285c51e8a3f141a089c11490f31bea55048d1834f22aa5cb4821969d0a42540caa0834f2e5a285c51e93dd2a7e3c04c2c997d00d6419a821d0432a062024a8686291f4a4f9c85b950f0e0e5e1a821cdcf26ca592c9b9946f2cf65dc47309aa523fe26647345a69aa062024a86862927ce63b67c3870731d94926d2097c52f923bccbe99972b4f3285cabf8a3d193e4d3ccb18cb5246642fc6708f5526b22904b50950d069e45546dd972d232a3ffc8a785451c8e089c1149a852a0657248798a3f1ad237d4abe8f0534f238e49248dcf26ca592cd3480c901a208dc11c91b317b6492c1528e692b820edca5f90431c7236ec9a79963196a48cc85f8ce11eaa4d646b4957d1e0a45549b2964b2a8254fc8248c65323265cc62797c9290a69046b99845296d410eaed9373345569a6d3c8e39142e28f47ff8227148208a48798df51b7655fc64f934f32c632d491990bf19c23d549ac9a851ad255f478291552e5a5a84a86914f147e49246e793652c9669a440489b50aae4654723854534220d3c8218a17147a6a1451f89b5044e08a48798df51ad20d3c2a295c92a0655048ca8e4722aa36ecb50957f2e5a06c40d995791cd25d2c15295c107220edc6e794bf26ca592cb819373268e44e49a491ff1cc25dc4b3d946f34825f246329972a087503c8218a17281e155ca8195410a8a0d3cb968a3d0f024f74b489a9d04a213e484a996d2096549420482a51ff6419c07e80f52cee0c849675043a8fa57b49b99a2b249e410c92594152cee4254cb6904b2a4a490c204915d1ff649dc0799aaca96f51bcbb6967b2ef652dca625a2ba2aa36ec734934722724d248ff8e612ee259eca379a412f923194cb95249aa8215141a78629072257041529067205649247c7919cabdb0d3cc658f292c7654949fd5249901218a41c88f8f24925702b81ce592bb624e4a9f5a69b4f236ec50b957f147a327c9a79963196a48cc85f8ce11eaa4d645208fff350a35a4abe8f05044e08a48798df5229e540caa091951c8e15141a791552d425cb46c08c6534d25c0c06480d1046e46cc5ed924b2bda0a9473495c107220edc9dc8dcf34563964d1e95daae07285cb508ce12afe28f464f934f32c63d547ff914f14826a146b48227045243cc6fa8dbb196a48cc85f93592afa3c14d3c8d8118ca69a471c8a3f101226d42ab8545069e503cb81924f2086492ca0a806b2cee4254cb69125248645741a19276ae07285c51e9a851ad25a846c0975d18ca27044e18a3f101226d4113822921e637d42a285572a0646547238e692e062834c695703ad3a285c51e8227045243cc6fa9a85147e55048ca8e47069e45546dd972d353a4f6c9ee87790c52573c49f8dcf2f8a5c0ad1ec93f2a7d51f68ed95db2a4a529ac69c77f0f025bbc6b48a3f069e5a8450b957f30fe51c4c5888c7178e520c91f9aa722ba1764be495c1214a0e44aff57039cb26992d34ce39069e1514ae48a3d0452465472391551b7655fc0d895791cd20a94ae08391076e373ca5f936532e6592cbe49a411ae651bc6c4967b2ee253149bb9641268e375c89c8dc32692618c8ff9a7134d169e66dd8a172afe28f464f934f32c632d491990bf19c23d549ac8a411ffe6a146b4957d1e0a089c11490f31bea46547238545229e0d3c8aa96a123463604d3c80c901a208dc11c91b317b6492caf682a51cd257041c883b71b9e4d9463299c92f9269046b9946f1b1259ec8289373268e44e49a491ff1cc258c4b208dd71b86618c6ca97030642634ad3cca17147a29047ff9a851ad23384abf8c9f269e658c7aa8d812eba28fc50696a111f2468c6dd8cb5246642fc9ac957d1e0a20244da8227045243cc6fa914f0aae540caa091951c8e1514d08950d069e4554b969a79142e28f45208fff193e36048a796a118ca27044e18a17147a6a146b48ce12afe4d3ccb18f552eba28fc50686db11f2468c6dd8cb5246642fc9ac957d1e0a20244da8227045243cc6fa834f0a8a5724a819541232a391c8aa8999132e39a49a9947d142e28f4d428d6919c255fc9a799631eaa5d746dd8cb5246642fc9ac957d1e0a089c11490f31bea28fc1a785452b92465472391550336) (ReplayFast.packedGroup 6 0xe34afb965b242a4fc4b54974aabdb373c9b2964b26e64d1c89c934923fe3984bb8967b28de690cbe48c6532e53ba66c08a412d4269e46328ee92bda584450b8a3d148269e421e843b348a28fc404834f0a8a572422f95c1076e0ed41d8845b08ae5a8477489b523664fbcb96975524ce540c2ab838f04a2522483b93d909f25e7495296592af2409cb0d902b00d640dcd4a86250c42596c3e992772906176445895acabdb38e4b088a172afe48cc65a90bf19c228f421e843b348a35a486891b3086a39a42178e470a8a0d3c8aa8dbb2eaa499c2ab855104a2092c64f95ed2c8a4d3ccb9936132c632a47828f552d72690c6b993671b12618c6e1932b2eb565d6ce4997317b652fc13999749f3b36049b098071f3a3d54be9996332e6489a774da79142e28f4520843d0876691451f880918ca55fc9198cb5217e33846b490d1136a46cc21a8e69085e391c2a28d812d4254349f7834f22aa36ecb969541153e08a429490672af243cc64f902b00d6503c6fa934f32c63d54c03975d1e0a3ba46708a3d193e4d3ccb18f55153e10f411490f31bea10ec8339541101231948d9834f0a8a572421a8e69085e391ca868cb522aa36ec22f8a0d2b820edca5f99732f92690c6b993671b1254bc6ca8d97218e4efc41c93dd294e4d42a97d1a3205648ccc318dc3265659ec8289373268e44e49a491ff1cc258c4b208dd7274a373cc0188e52bf26414a9792b49dd338e492493672c963ba49098ad72d22662c12895c309f265b4825996eab8737d440493ef069e455456b95c324265a4479782513169570ecb795c09dd337d48aa8a172afe36ec6708a3d193e4d3ccb18f551ad25d7492493672c962a7caa08a3f2d425cb49ee8ee92b864dcc8b293472dde44e49a491ff1cc25dc4b3d946f2656373c6e195f920b6618c5e38d89354e6972cb7d15d32de4dcc9a39139269247fc73097712cf651bc6e78f8f330549269248f9d2f8952de52193ef069e66a49e192872652252c4a28ef92cbd67461a792132d223cbc07e80ff33a16666b34806b31e15d6e9b796f92ee24ddc9a39139269247fc73091db32de65b2b7cd1552cf65bf46fa8dd721e641b499455c3869e45546dd8ef90c52373cae19365076e592cb7c937332e64d1cbe4913934825d6aa53c9e52ff569e65088a17147a69e411096112b3569e65089a78accf44acb335a79ac2269e2774c545069e395c72c95db214a130477494a70bb25d349da9998ade35bbcb7895ceabdb31dc63c82132bd969e650b8a3d14826844abf8cb5246642fc1a791551b765a84b968ce1193e4d3ccb18f5526b269e45218e37234623e4a5b99572c264c2ccc68e470a86540c2ab97f322ba46e4b509a79148626cc47c86db296e6634943896931ea0d3c985950332ae391c8d18e37142e55fc51e8c9f269e658c65a9233217e33847aa9359148245546dd972d127e3604c038c651e0a6864b508c651b02290c4d988f90db66634943893f12c6258498595032c26468c71b8a1719c255fc9a799631eaa5cb4507950d147a2834a66950f30b25a84521998d2fe645744d9950d2e5a285c51e9881103a40b481292153272579431093172cbe06ac8d958599ad261643a28ae92ffe485480285d328fe64e4af28ca90c424c5cb5c965f2a8603540d8819b0f5a5fec3448df51cd256349f2916f29561d3caff88793325686651f8d6b246e6034cad975d2f8a37d4be9936732e6592c65493732d72608c6e1932b2cf65dc47309aa52dba47fc72e8e691c9a06c471e965f2c8218a4d0c51b9a2d257c4139826717b6408451f8d6b301a55f46fa8f051e3e39a463299c919525ae4d2093672c964dcc9a39139269247fc73097712cf64cacc118dc29e3f28fcaa883f51e3e46e485897352096102407992cea04309cc9098a4311f245a44d986db250e258c4b098f5141e543450694cd2a1e408413992130c4a1d147e099772d6540868129215200a5d2cc9c958b09fe1884d2d9a9511be40848b8502d942e28f481686252af2597aa5bda79148626cc36d96a111f2285c51e972d1482283ca86834f2a82089c11494b71b76285cabf8a3d193e4d3ccb18cb5246642fc6708f5526b208a45208227352235a4abe8f052d4269e452189b311f228fc915880921e637d4aa091a31c6e0d3c8aa972d0ab61484723904322d23ca406480d1046e46cc5ed9031058265f4d34985d2fa6373c9b2964b26e668ac7b2915d291e4f44a0b548f978e4774be49a411ae651bcb3d97711cc25b7472e8e4d1c7a59046eb8dc32ef65db4c228c6526853ca650b8a3d148269e452196a111f2327c11482273522410c8b4855b1c8e14842ab95031b7655fc9a79963196a48cc85f8ce11eaa4d646b4957d1e0a26cc51f922b21e637d4aa086db234638dcd08950d069e4554b96940f1e52493c27f84cb291e20241ce83a11f4a4f9ca8787071e9d523e6e793652c964dcca478a17281e0d3cb968a3d0c421e049ee953f2d665a448248f4d04a2487485a93d91ed63e84a928380a91f31947238a3d044e08a48798df51ad2290c8d18e3722aa36eca478d6914860d3cc2a8d69147e0edcb7c93bf32e6618cbe48d731b023622c2ad5c122ba4a24c2a93d72dde5c2cc3199731b026aa2a47cdc31bae590471e8e4d1cba5b7473097712cf651bc9248d812eb93ca62ad8e470a42)) (q (ReplayFast.packedGroup 6 0x42469a499c923fe32a473096b92ee235ccb3d8d8930764caacf7d6a12e5a285c51e9317049a290ccf790910e8a46f4bc3578f8a125e3aa1bc5230a4a290c36d93ef2d425cb4a1b94b6a7775a847748a43142e28f45208c651cd236ecabf92e1193e4d3ccb19233196a42fc6708f5526b2601c78289b334f24fbc36d91bb250e25a482f94cd0a3e148c292922b234638dc6c0834f22aa5cb4c0693bb1032656c6fa97d332e632a4b5c9a4326ce592cc798a4312c62584a86950f141a202450788e50c5227ec99095f910f21c1cc9c91d90f02534449f92d9272163ce6e7946f2cf6575c9a39139269247fc73097711c8e3b841fa8a17147a2904c878ee9148626ccd3c93ef0db64b848dd92870a461494b50972d1c8e63dcac49437204257c2970ca1714823ba452196a1136669e49f7922b1c6e3604abf9233196a42fc1a78dbb19c24b84c798d6921a2679c7728ee71e8a110c224997d1c8e39a4be98c6532e63e747829611142e3384abf922732c63d541a795c12d42468c8aa8dbb147a471c87983911bea373c9b2964b26e64d1cd419a432d72327c65459e7942e55fc9198cb5217e3384c798d6921a24b8451e8a411dd2290c50689b30db65a848d18e371b025cb4507950d34f24fbc1a791551b76679c0d88577087e46dc22591152be2391c6fa91b330e6155c2a8921304e6099c98b8c9f189e2f6c128934f21925914cb18ca926c23d54b5c8f05348635cc9b38d892c96618c9b98dc326565be4bb88e612dba39747268e3d2c82375c6e78fa52a1e4062cf3d61125c2285c51e8ee9148628344d986db2e5a5a84507950d34f24fbc1a791c72a06679c6e7906d1f4a0e44a8795c122ba5fccafb80c9019e46ccabc99bf24264062afbd72d2d4254347d2950f0c52285c51e931720ee67bcabc87452bee3e3caf859e7869e4b849808e47238e15442ab96a11dd2290c50b8a3d18ca39a4abf9233196a42fc67098f31ad243448d18e371b0245546dd8f8701aa03246fa8bdb3392489ccb18f55300e3c149b2964b26e64d1c89c934923fe3984bb8967b28de690cb5c8c9f19514e46bfd87729f1f1d44b594f87942e55fc9198cb5217e338486896a1234645546dd8a3d262e327c128824b269e5914cb193611eaa3c14bae93652f8a51bc9b79373268e44e49a491ff1cc25dc4b3d96fd1bea375c6e198631b1235ccb5c8ca928fe67248de99e117b563ce9708a17147a2904b508ee91486468c71b8d8134f20d3c8aa8dbb2afe3384c0683f52c7e37d4c798443089247bc64f8e471cd24d3c632996332e63d54cde8ca9300e5ae47829a4326ce592c9b993472c226a0ac79d2e1148269e41a78a17147a63cc2259329222963ceb0896a11dd2290c50b8a3d14823194734834f301a37d4b1f923725c228344d986db234638dc6c0972d141e69e49f791c72602391c99481ab337e484c13998f32d3240646e791551b76285cabf8ce132e6489ccde996326c23d5478293652c964dcc9a39139269247fc73097712cf651bcd2196b9193e32a2c79ca17147a0d3c52092e1238e4ca4cdf827317b63b8c9808e47301a37d491b96a11dd2290c8d18e371b0254348aa8dbb2afe5cb467098f3262e313c64f90c9269e66f4a4d8ca926c23d54b5c8f0534864d9cb259373268e44e49a491ff1cc25dc4b3d946f1b9e18a41c899ef1f0e1d147c75a83a38e44e41c89a82a033540c91588e50c520e449308f0b2a0e5704814915d0d521aac80c9390a6530fd48d9962f265202341c78380a5c3285c51e8a412d423ba452189b334f24fbc9158e371b0255fc9198cb5217e0d3c8aa8dbb2e5a3384aa08a9f044e08a48798c9f1bea4d3ccb18f5526b2601c78292e11ad2679c0688237047246cc8d890313332202452189b32456543450b8a3d0c5227ecc769694b333373c9b2964b3331679e5208d811dd2290c71b8a1719c255fc64f934f32c63d546dd9233196a42fc9ac98071e0a4b84d3c834f33ce3d14221844932fa570472383b718ca39a46c08a1719c255fc51e8c9f269e658c7aa8d692eba36ec9198cb5217e4d64c038f05153e089c520822921e637d4aa08ee9148628344d986db2d42468c71b972d141e69e49f7834f22aa4924cba93672f92592c6b993731b124d1c89c934923fe3984bb8967b28de4cac6e78dc313f65a54c318707218e4efc9a9974ab3cf360450b8ce12afe28f464f934f32c63d545208ee9148638dc6dd9233196a42fc9ac98071e0a4b846b4975d153e089c11490f31bea5504b5089b334f24fbc91591a3069e4554b9690672af240ac03596951b9e4d94b259999087e131c27f99e71c8e59dc9b999d127ba495cae78c6532e65f14be4946f1ae659ec6c4977130c639846e197752db966668d18e6919c2327c9a799631eaa5d74632924918ca28f41148a9f2a820d3c8aa946f2cf6575c9a39139269247fc730977126aa391c71e99992c82484c1398dd727ba2f6c6e199c92f9235cc6c498631f26573c4fd91d0ad2b290c5068809136648ac36d8a0f2a1a239431489fb1f4a57e4c8290b72a1e5a54a55925f2052542446398b70bb225844b1985b22e23c04bfd9666a5c3285c51e8a9f044e08a48798df52a8226ccb5091a334f24fbc1a791551b7655fcb96990f07ea58bcb1f9a01221e46c481882c125c247bc7238e691f4257b4a86950f1012) (q (ReplayFast.packedGroup 6 0x45a650b8a41301e28f4c8790bcac472424424950d30ca5a3450b8a3d0db627ac4d987d52c4624dc4a1893d128e45a4b2f53159482603cb509a792e5a619450b8a3d242a596c8159315147e26d42e99a6b31de4c5c06796591ffd69aeb508a171482603cd3c972d30ca596c81593152a1a5a3451f88cb34d626d47fc8d811ad23384abf8c9f269e658c7aa9233196a42fc868980718ca174c90b8a3d2f1a391ca878e692a9e5eac06796591ffd5eae30991a11c72285c670957f193e4d3ccb18f552eba232cb969233196a28f498b8f4d049a094412597ab189e2f1c865934519525ae46b999f51b12594cb9197a12ca20e8c83b56539b9e4ee48c2946f26de3f3c6fa97a106ba45742a283e52ca20234b29838f070d4616cf69863069e587cb1390952ea93f3e71c9a6528de47acb3d98cb34e25314c2298631f9d4c5650b8a3d1482603cd3c972d30ca5a84b2d902b262a033cb2c8ffe9ee718a44fd8f0aa62b2904c079a792e5a6194b50965b205642f2832c8e510824192c07da792d425cb450b8a3d044e6a14a149005301e40c48d9580f947e232c4da8a3d04525504a8698652d1a4014818884912121f44b5a951b2af249e4a23980f147e232c9ee96911e9a4c547b9974b12a2253ca9f580fa0521b94c078f4d0e3246144a7974aa85328fc46589b52a1a6194b4694292c85401651f88cb136a08a4aa0950d30ca5a3490a965b200a40ac90b8ff920ce59648ae9447309252ec81486e532f25c0442f886120d552ee31093dd297619e4bf850bd869e5f4485e9754af1b156c28282c9085e4394993817b2f1a4c3285ec3f50a8a0d3c0469077071e42f2d3cca112c225a8450b834f34f24b8451e939704425194b968ee9148631944d986db234638dc9f7826d0abe3604520998f1cd236ecabf8ce1336a4444af899bf33ae327c2a081b3033606bc7a491692af243ccbf998f5250e4d3c627969d138263dc81882c11bea259c4b496cf2d265cb450b96a134f24b8477493ef0abe290c1a78a3d0442675cc7a89b30db64a1c4b396cf12c625a41369465272e2904cdf90f31bea57c48b498f71386066c627957f193e4d3c0d991110a8266d463291a31c6e3604cc78e6922aa36ec6708a0d28fe55649269995293632a45e393611eaa4d147829a9b1ad25d74be293672c964dcc9a39139269247fc73097712cf64cac6e198631b1235cccec96832aaa31dcb1d8bdb03c2032420c80ad1e7d5a4e51f8d6b2d2648dc7ad927532b666ec3f2936117b65f4c9c58f0533925214b7a968329363d54d4d95ff178e1e847ab98b3315641ccc808fe31f6a199439d888710f2621ad4dca3d0336313c0d78d81148239a48aa8ce11eb6656c5ed97d320de4cd4d21938526ce6a6a774c34f147a157c11096112ea94b8650896111b764b8451f8d6b33763604520923726c23c1450b8a3d301a37d41fa990f1dd2290c4d986db2d42468c71b9a7927de0d3c8aa957f19c258fc8dd85250a3e15042a197f331ea4a1c64f978f22ba25a49a7995b32c65f4c7aa975d2f8a4d9cb2599730a4a285c51e8ee1088a46cca1b59739c8e4dcccb981b1340e3c7acb9d1a31cd24d1c632913932e651aab1fca17147a29049708a3f301a37d491b990f1dd238dc5219a79069e5a84abf963f0892112c8339329238d58fe51f963f1b7635accdd8d8126c23c148d1834f22aa338473494b11ad636048aa8dbb19c228f41149669193e391c9a799631eaa5d74be293672c964dcc9a39139269247fc73097712cf64cac6e1982318ca581aa58d3011c8e3194cb9922732c63d54bae97c526ce592c9b9934722724d248ff8e61193e5dc4654967b2d7252c4995546ba69232a48ff96b91cc2608ca359770a5c33ba452189b30db65cb4b508a17147a2904507950d34f24fbc50692e12376149429194cd20be4a1ca8793bb0362112422591b3262e5e1c50b8a3d321e207450b8a3d2be209cc90989b30db65a84b969317241e67acaf2952b242a182431293d730b668d492e5787af0e1d14bff92152fdd4eee52096a1142e28f45078ee91486283497085410a8626ccd3c93ef0db646ec94389630a46147cbc7924d1b7655fc64f934f32c648cc65a90bf19c23d549ac98071e0a533429291a31c6e36048aa8e69277656246328d691dca3b9c221975d21e6391cbe28df526ce3e1cb258dcf26e667bc9a380c922722f6c8484f87942e3384abf934f32c63d54b5091a322aa36ec51e93651f0e592c064937317b64d1cce4913919524d24b5c91ff34865aeaac4d3bb1dd2290c4d99a7927de1b6c97091bb250e53342918525142e28f452096a12e5a56246e7862913f667bc06791b32af266fcb2f893f204156269dd8d692d423ba45218a17147a29046328e6934f24b84291851f2f1e36ecabf8c9f269e658c9198cb5217e33847aa9359300e3c144d993ef0db646ec943896312c25cb4a8694cd2a1e150c2a08a0d234638dc6c08a0f2b12150429185251c6e290c50b8a3d01aa545417b83e5286e391c7c3827534f556266fa95890192034406791b317b64f0ccdf99c91c8e484c1338ca92c8a5ae4aff88e50c52696cc2d9260ab134eec6b496a11dd2290c50b8a3d148231947349a7925c2148c28f978f13664fbc36d91bb250e53342a085251c6e36041a7972d262e3e1c1268e472b12252c7b4902d2429) (ReplayFast.packedGroup 6 0x290412693172296467c1369541044e56d4b96921327ba290cd04941b2066066c4d88a0f069e156c8a890f704ea503c16485052892541c8839521306a3ee4a2f944b3356641c91f5507a066290c7778177093e25a4bab84ad2d8a1f4c82586d32a42543ca8355b5942e28f45089966b22f05dc253849ea29758448a5597ba94265ecba6514b948a285c51e96df146e066c8a58809147e2904c8795f52a9651e68d9920ea29728448a550f7947a066cd489955321e033c907514b942e5b7c51b8a3d049a65ac522855b069e5124b9699671e46290c8a590f709fa10fc8bf9a2534226824aa0822931fa28fc4d89479148263ec164978f3336418c927991723ce134482495b522ba0dc41b683752d7e5484a6496992a0e267cd3154c9947a09340cd9449281e467ca648a5103de4b9c2048f61066951e650b96df146e512451e824d148a156c8a5834f1e4645fc11498fd32ce290c0cd8a3f136210fcd0484fd2e5a484c56b9691272647e4068969928f229049278f65325256d4b63915d204e40d4c398fb12af649547d99276b0e7267cd31514b942e5b7c51b8a3d148a156c1a78f230336452c221987304526804b6f8a37142e28f40cd834f148a156c791914b088661cc292822926c6099c13a8dbb19c255fc628944917b64324913824d32d6658c7aa99bd193e32a4b5c969f1e0a659c71b9233196a39248aa94a5244235a46b99a4126ce69f47c98a4121e637d4b2596d2b40328fcd008a40b4fb36ec50b8ce12afe5b7c6288a3728922f6c8649227147a0934cb599631eaa66f4522855b193e32a4b5c969f1e0a45541a78f232296110c9b1827504ce066cc398525244235a4d2093671ae646cc907803f045255049098e6932ce38dc5219233196a3924a52972d148243cc28282c900d637d4d3e964b2a7629142828e691c923e64b5f90d5209236046c498631b864cacb3d977126ee4d1c89c934923fe3984c0c8205257954eeaab9373268e44e49a491ff1cc25dc4b3d932b1b865decbb6953b308948861a78a37049a066cb9094b50612138ccb6514b942e28f4522855b069e3c8ccab82292296285c51e8a4532ae08a4aa09967148668246dd8ce12afe5b7c6288a3728922f6c8649227049a65accb18f55337a156c64f8ca92d725a7c7828e37069e3c8c9198cb51c9245540cd94a52e5a2904879850520c668046fa92211ad235ccd2093672c964c8c7c996d2a64738dc6fa915526ce592c8648ca92d7235a46b99049148a141452189b11cd248cc65a8e491b765294991921332523194c0c948526e661149a3976d22725decd555323ad7e555cd31952734ca24144818dcf0c524c8cc7194471122221444089f90fb24c8497688d130fd452e51f9a9114815b4e6b48e6918ca5214c22976d2ef6370c995967b2ee24ddc9a39139269247fc7318e4d1c7a59049d28d81300569e6472862913f65a86c9a9506adbf5b7c51f96a134f25b4c50b8a3d2296088413696112be206bc50894d0adbf5a84b968a17229669e4c3296df2c862424818950d2d1a284451e822128ca157c13696112be266fc9b181b3035e438c8d991d92eaa49944c58fe0a9a3157c51e822104da66fc8719754adbf584450b914b2d425434d3c972d30ca5a345078a11147a0884a32855f04da57c4cdf81b3035e438c8ec91c72eaa2c044e091bb148662fc52097f30db626cc31086130f0260343ea91cf141a5b7ca87896329a24c5cc8892352366219c42d82c1304d452e8a58a11301d452eb50950d34f25cb450b8a3d14865b4c47c86db13d626cc51f91fd239e5fcc4b0896322ba6194507950f2c864854b2d914b27f240ac31086132dbe3cb40d88a0d0aee5264a6899111482229c27f82e323ce5fec83392a928521884a689a5b24ba237c7cf91012b1d50a622584ca9e5b1884c3292152a1a5a34507896312c266b4506893b127e53443b99911114e5feac07ca1734f228f4520980f036215dc21a8f2d351628fc4da88cb285240c43e8927924864c548338ffea853285c520980f2e5a5a84d3c8a3d0aee06c47969429086a40147ff531581a20be4b3b580fac22290450b9a792d425cb451e980f262a50a4c8790bd019e59647ff50bd942e28f4c8790bcad932394b6453159482603cb50950d34f25cb4c32968d1cd2285c51e9315121245a451f89b5119660043e896b5291a49e45e394c31f3252b4be590a51c724da437289531292269c389984aa6d3391c9b480d1019e59647ff53699b9e285cabf9233196a42fc6708d6921a2360451e9317193e0934128824b269e313ccb18c6521964d147aa8ca9308a601cbae96b92eda35cc9c2920533ea4ecc9b4936f28aa59ec6fa97a10aae1544b2298032f09530ed3c972d30ca45a451f88cb2d42543498a87d1291a2f1c48496b5210e60046e7968d136a4b5c50b957f246632d485f8ce11ad2434442494c320622904c078d811cd228f48d096cf2052477431092272c461514cb18e392c263d54c04843d300e5d7472391b318ca4c5c64f824d04a2092c6548c4f2d724d146b999f51b124d948c2946f26de3f3c6fa835d081e5e842ab85512c8a5874c3198c1079e525417b95dd011a41dc5ed838f219e0e1cbb682ad30065f4c6e2933d1bae5be4af357cb8daa3e6448489eb13661f54be55169942e2904c078a3d321e45a406796591ffd)))) (q (q (ReplayFast.packedGroup 6 0x5dc47349aa0a8fb2844b08914b28fa285c51e9221019e0344b2c8a43234638dc9e18e47236239a4670957f2dbe314451b944917b64324913824d32d6658c7aa99bd1b765294c038f051b0203546fa9233196a45546dd90c918ca5214c2396b934864d9cb259373268e44e49a491ff1cc25dc4b3d932b1b864e14bb68c9f3089488650b8ce12afe5b7c6288a3728922f6c8649227147a0934cb599631eaa66f4520947d27de452c1a791551b76066ca52972d281e467c98b969104ea5504113822930fa149464f93dd21e65a7c9108df51e0a35a46b99a4126ce46d41a78a3729726364b2c996d007e116422e929aa36b290c71b91a31362592c91591b51cd236046c496a11b9e573ca3798632cf6370caeb99dd268e61a2b50c8e52d4146d6114822723695a867b98fa513f618a4b509028a8fb5844a3e597bb0ae4a6ac6cd4a1069e28dc27c84e1040e6364cbd93fd27f65d349529243276a4574b0d9742a8fb284450b8a3d28fa03546fa8a41019e0344670957f2dbe314451b944917b64324913824d32d6658c7aa9233337a32d4ada8e4722960d3c8aa8dbb03365294b9698e1193e290c71b8ca923465ae4b4f8f051dce155c6dd8a1719c255fcb6f8c51146e51245ed90c9244e28f4126996b32c63d54cde8c9f19525ae4b4f8f05229651f4c708a43234638dcd0880d51bea2904b4c9233196a56d4723915503365294b9689b111f248ac6c09a4326ce592c9b996cf2296285c51e96df28fa638452191a32b6a391c71b80d51bea36ec670957f18a228dca248bdb2192489c126996b32c63d54cde8c9f19525ae4b4f8f0522aa3604d2193672c964dcc47c89b12e5a29045079503019e03441a7819b294a5504113823720ce1484d48997d1ad264ec6b98d89322e432465496b91ad235cc9158e37148648cc65a87ad15ae3c2cb7790292da63d948ae93e53265645e9ff96ef322d5b3eaf897c12c266634909854334a25914b67941f1b9e23943148c6524c252147ab9845178e5db4bdf93851b8a4e9499599249dcf4c24bf1930b23766554aa082371ad226c447c8d73348269449b3964b26e636047738dc32ef65db4ce998449dcf3b9ca52932b2cf65dc473096dd354a39748ff8e4d1cd238f4927964125ba375ccee8dcf2dde27ecc9d541fa6ce592c9b990c919525ae4a529a6528de39a4b3d936b2ee235a47308d732dba362472e98631c9a370c71e99dd2c814f969f2941eb27740d4a9f93c1327551f65088dbb142e3384abf96df18a228dca248bdb2192489c51e824d32d6658c7aa99bd262e61f4b4f8f0522aa08a45208227352235a4d2093671ae643cc6fa914b2e5a55040cd969127ba327c8cf8275281e56d4723834f294a6844a3e8a43234626c447c999b229651f452191a32b6a391c6dd8a1719c255fcb6f8c51146e51245ed90c9244e28f4126996b32c63d54cde931730fa5a7c7829155045229041139a911ad269049b390f31bea38dcb2593731ae65cb4aa0819b2d224f7464f94a52a064ffcb778d811b12645accdd3092376150ca0d96451b024db4734999b2cea479c81882c111a64ed48ae836d06ea536c7d8951f2a42543c92d5917b0c6370c99599dd324b59ecb51d6412ee25a8aa3eca17147a68446dd8ce12afe5b7c6288a3728922f6c8649227049a65accb18f55337a4c5cc3e969f1e0a45541148a41044e6a446b49a4126ce35cc8798df522965cb4aa0819b2d224f7464f919f04ea503cada8e47069e5294a0c94b928fa39a4b228d8126db3624c318dc3265667749b658e181a20d3c51b824d033652842a28fff20ce0a94c7099252e9956d6b088a11142e28f4520855b2f1e5b7c51b824d0a0a0b24ada9917148668248a588f9069e066cb96930b32c2684411b85431dd664a4883951f1482452c50b8a3d2dbe141416495b5322e290cd0488f9146e066c4d89a51049a0d3c2ad978f3422033c791930b046e65842a18eeb21aa38dc06a8df51b763384abf8c5128922f6c864922732d6658c7aa99bd27d25a7c782915521ee35a4d2093672c9635cc5078c9f01a2468cb4c94a5220e5b6c8a58a4311f2141450b8a3d2dbe28dc0cd90491296487483f8fd13266081cac5840907de45749fb8eef2ce15b6eb6d903b1b023624c318dc326566774b3d96412bae38f4a348e61354a47fc7348f6522ba49ecd4493e530ad5b6eb96834f14820b2450b96df146e28f4126996b0ab6066c28295b5322e290c8a588f934125e3cd0880cf1e464c2c11b99610a863bac88395211362694486a8e3701aa37d46dd8ce12afe3144a248bdb2192489ccb18f55337a4fa4b4f8f0522aa43dc6b49a4126ce592c6b99541193e0344bf191a32d325294b6d8d811b12618c6e1932b2cf6575ccee96411c7a51a47309aa523fe39a4c7d924f1eca46bcb63915d207a1024813968b24f60eb4ccb903527ae48b4a0f88d12ff53cde90991ac9ddf0c8c96759dda46632d49d2980333ba5db2775ca371dd63bbc1008177093e3cdcbab84ad1e7603ac074915d25265cd2c8bc55b146e09340cd94a10a8a4694c8b91b3054a5d32adad6110ab60d3cada854314224c22adaca17147a5b7c51b8a41049a4c5c8a5919f04da5504ada972d24264f745219a09283640cc13a819b281e0b24282855b069e541ca8f9107209605dc256849eaa0f285c51e96df146e) (q (ReplayFast.packedGroup 6 0x2adc8718c9f19525ae4b0988e52bfe391c164850502f64c9c866849f2b3e079c4b49799250d584e50b8a3d2dbe618451f8a3703365e4c5209a8521ee57c4c8792c921c6327c55b9221109e093498b96992426584c91b8ce12afe3144a248bdb219265accde922732c63d546b5957d1b025d74ab48a4311f2468c9b58e69301a27ac71b804b2e5a3dccaa98e47059214140bd9327093e567c4b495b7250d4b2650b96df146e28f40cd8a3f049a43dc98b96992be2484cb09923719c255fc628944917b64324cb599bd244e658c7aa8d6b2afa3604bae95691486468cc068df526d639a49108e3700965cb4985855b1c8e327c6548f732d722394aff4f739ad636046fa8bdb219232a4b5c95ff1ee618a4aad96c920ca498481486ad259143de51f8a172dbe28dc51e822721ed6a1650b9861147e2904b6f8a372a9643dabc9d861147e285c51e96df146e0934bc98a41350a643c98b80cf32256186508834f30c2285cb6f8a37147a0934910819b28925cb45208f53148627ac3ef89b132f60344c3288cb2d3259f4c2b90e5141e5f7c47c96d1206a3d9c7d4959f27824a6c15d930914823d4c9108a17147a6184cbd88cb21ca5f7c81a96df146e290c4f5824d03361f7c4d8985711f23ea49e082bb33860804a6596d12b3e4a6cd44967d01a265acb9695030aae15447b78a4313d623e47b389630fbe5a2cc3289b12a82419c9ee953f206224fc9f08fa32daa46bc5068ff09edf57c4b0981e903ce3dbc9e79290a6134c24bc797e31ede40c4ce293e12a3e3e7c92a8a0d32793fc681e97faa1cb5cb450b8a3d30c229047a9997b01aa4884b4c97232dbe28dc52187df1362232ca118df5019e03444f58e3719c255fc628944917b64324126996b337a489ccb18f551ad255f40cd8a451c92552c2ad82c90a0a43948408ff12dee61f411b94011ae6435499d99f51b02418cc949818a0c757fc73483771ec965ee52189b124421f7c4f58a172dbe28dc51e824d32d6066cb96919f24225a44aa088cb2846615ccbd8a43148a156c16490631fe241240f196bf2542549c97b4f538a8a285c51e96df24422904c308d6919c228dc126996b18a251245ed90c9193e32a4b5c8d732afe489ccb18f55267666f4abe99f51ea65cb406a96992e46373cd3f8df5019e0344bd7819b294248cc65a9613261268b4aa08227046e419ca8185571c8e50647348d811b123e4c50b96df146e28f412692211196066ca5089eb0fbe26c447c99c330ae3ea4d448207040252e415293c72a4a5874b609767081250ea7c9ce391f263624cf698631de664ecb784f939f26378c6f294a3115e613cd134f93b45a391ca379a652cf6395c72c984f23d65dc4260962b1f266a5cc318dd71b8a600c1529107011e5db41c398e5219d689e9df95feb4ff232c51b824d148a156cd169a7f344d3d4e2a28a172dbe2904bd79221146e28f40cd921111963d4c6fa8d812a825cb4126996b2d22467cad193dd044e08a4a0c8e6904ea503c670957f18a251245ed90c9337a489ccb18f5530c235a4abe8c9f19525ae46b9933b33ea4c24a8193ff21e6285cb6f8a37147a0934cb595412e5a4f749ff92211196619413a819b13d61f7c4d894232d0e23e4bfe985723a23ea4acf86d320724f0494d918109ce174497796c0a1e75bbc71c90c919525ae4d168e4711960934a5c90f3278a57fc8ed90a52bb64634a92904b011e102409f8387275a0434967883f31bd3d4e51e8a37233e09d40cd9211281e0934a209463081e3d4c907820730920b049fe915d3182586cba253c590824f14c0086293269568e522855b059268b48318ff103c6568acbdd3dd2fbd69fe51b87df34fe26c4239997ab52f4d9cb20964b1c7a4ddc7268e63352d6186520834f142e28f4c8792212dbe28dc126972d033661940259861019e619ca3e8a4313d61f7c4d888f92da24e34acf929b061262049c991b320ce4b42c33d72d142e5b7c51b8a3d03364884b4c80cf321e012c1268a452a96156c84082c930ce644c8dd8ff122ba0c24521994f2536567c97b980b265e47044ce9426b0c3285c51e990f2dbe28dc0259221049a066c8cf9211241e6a14c408a4322ba0c244f589b130c24a6c0f481e32b3e5b448e152d183c64b42a3ed7933225488657b8a112c224884a3e8a17147a52d406880cf236266eaa5aca17069e28f4b6f8a37033651f451f824d07ea012cb90940f233e484413a822704521494a5a84e3209647bc78e8a40b377285c51e80cf01a24f0c72380d51bea5b7c51b819b147e36ec6b599bb19c255fc628944917b64324913824d32d6658c7aa957d1e0a452cbb18a4323465c848aa94a51cd2627c29285412be25f0464f827519525914b5c9a411ae64d9c6c0936cb13f285c51e834f2dbe28dc0cd8a3f049a0fd4b9094b5313e138c520996d019e034451f8a370096093411b90671e563d14ab5960f2f2965b6af897c1238e4254204827507ea412ccb68381060250ea910d47d24425844b6f8a3f146e46d4734936b148146d650b8a3d2dbe28fc8a597631486468c6dd8d6b33763384abf8c51146e51245ed90c9244e0934cb599631eaa55f47828c9f19525ae4d20915526ce35cc06a8df5069e0344a528a41246e6554bf1855b1c8e36049b65221a8fa584451f8a172dbe28dc51e824d262e089c87b8a40b543) (ReplayFast.packedGroup 6 0x65fc1a092b8b14f28fc51985db29e2466c3059214aa0328cc51d8a4513f618a451f88d333fe550c37386e50c86291447c8a3f136228cca05950120521f648f693deb297484cc5a58e7a74a639a8d5d1ab3296629ac90d155265562b68aa9366a3cb28fc46c87df1362508c8f298acae5b51bcb7e972caeb328fc46c8903120a4094bac9920a35f46bc90c519f946628d4ab38bdb178a32a48298a38a42313fc51c53519c7a3984a6096dcb3b7222c44194aab53f59ec9b3905126e66a7ab96d36f355d53065228e472346530293cca3f11a6202493c55ffac8a57fabc8cbc517b6672cce359f3989e2f1451999f32f213bce2038ef2b2bf657c83f58b1947e20244da98b0a3670b242ad849ea8f7290478a947b204d535e0cd82e100d60394a6b5113947e201c8895a138092684a99ed33d22aa45b28edce571cb2476cc2784bd026a46ca864c1c12e4d66962bb99a4a623291c84b83a3073259649885449b226425e51a827301ae425acd2c4353349426606d9098aaff4d3c9ab5a5f94662364308869f24a14a6e8ae8fa110ea0dfa779c3db07b15efe9d296fcb197632cb5b97bea92341947ab50c1a18247fac46c0df311946ce09b8a50a8432f145198a3517b65082c2bd0892745672e5e299cb1465551eab499f5246e551a997ce3d28d25284d4b93471c9244e48d195fcb55f29147239aaea667613cd325421aace4222ce7ce612346673aa50d5d726ee468c7245791a3e6433ac30c69f2f05591e89f9646a283038c0729650a887510c8a0589d840a09ccc4e56dfadbe284452352218f4248f2ca2c27332896ace5088a46a97f31dc63c963b297e084cd5956df95ee285c51e96df146e0934910961132d54886b089221142e5b7c51b98612f2228fca508a431362232ca1093ef13d61f7c51e824d03364ccc7b3932f3016567cc2b92a1285e40d49e091b3142252446fa8ef32536130c734981934be38dcabf8c5128922f6c864922726ae33846b490d132c63d54abe972d33b635cc99d99f526a2034406793c31b02391caff5351947a4d44aa09210a36728f4522844508860afc8d9919f03d2078c9535491adbe28dc81a93c1142e28f4126819b2e5a15e406a949130de5a440f481e32a824f7452282bf254d52869109791147e285cabf96df18a228dca248bdb2192489c9ab8ce11ad24344cb18f552afa48cc65a9861147a09340cd94a52e5a52842178a4514224ff410097d918ca5214c2396b91ae64ceccfa94631bea51e44fd93c4a8f3373cb088a3d087a10ec2178e47086a39a451b824d033652946709479007e327cc0698451c725db49029a651cae114422a9584a8c7285cb6f8a37147a618421e843b033615e4a3c946314814ff650b8a3d2dbe28dcc30843d087646cc0cd824d27fa3b74b08920eb01b118422d929aa7fb28dc9fe803f2cb15e4650b8a3d2dbe28dc12697912c2265aabc8d611142e3384abf96df18a228dca248bdb2192489ccb18f551b02676cc3d8a41246e285c670957f2dbe314451b944917b64324cde922732c63d5451e819b2f226034c87986131f2626c94f98072ad261f406793c31c8e5a646c08e692e5a08045218209309a3f2c10297d9244228448d18df513d638dc65a94a5304628dc51e819b321e08141008a4331f2012c9f7824d1ece5674cef972312d2567c94d8309060e0c34ac0919903ce0d3ccad95f127264f0429285291e8e4c7ac11cd6b304657fc9ae88e51082556c9b388c318ca2f1cb2590d326e667f4d4c587d942e3384abf96df18a228dca248bdb219266f491399631eaa28f40cd9791301a2904c87923730c263e4c4d929f300e3604734820504025f64104820704065cb450792211422290c8d18df513d638dc9198cb5049a52948cf93172422483c13a81e903ce327caa0822930fa14942968f2b2062110c7a38c6530ee4664c3d96731c8e521419f90dd2aa255a4c2299ab2ada4104bb69521270a60d49ae877d34ca43d46e7884113f664d446159dbadbe314450b8a3728922f6c86494a519c25ae4ced9846a53f11242259478b137488450b96df146e28f40cd98611482643cc7c8a112f22290c8d19237301a37d44f58e3719c255fc628944917b6432491399631eaa66f402593ef049a5cb4c4d929f254269cc73484ef2b3e3c948ae87df0faa4a1ca3c95811ad6258c4b084432afa391c6c0975d2ad269e4b4c91ad2dbe314450b8a3728922f6c8648ce12d72327c65451adabfe2834472884113f618a44619a95118a5fec8d65a799486468c71b8a3d146e0934b4892112a8261f49ee95ff34f25dbac7cca3d03362914aa5844328f1677ecef959cb01b285c51e980d14815e4650b96df146e28f40cd9861087a10ecbc88455148228f451b91b3233e09d4126819b00964ff427498f9321e58bca3c946d0ada5784ce282bb25614c5e2948527262d472e1028201040e080c8e55861ac22285cb6f8a37147a48840cd972d30c2202451f9865101e2044b468a412ffe40bcc8790e328f260ac1609881148645744f591c10da646a44c9970f226a5baac30ca1130c151e6a3c8a3cb0c3285c670957f2dbe314451b944917b6432451e824d32d666f491399631eaa61846b5957d033628fc02592212e5a5e4c5218e3713d629049b5980d321e48dc7348df5350a468c47c8d812eba55a487b95f12592))) (q (ReplayFast.packedGroup 6 0x3d548299a0b2afa32a46288f0532fd587e52289fb147e3e94519960b1362234cbd886430c525bcc4418879288e651c7d68f5723aa40a456892dea18f28e41a791551b9e28f47bf9161148a290c78c907b1b76468c7238e3719c235a465a8bc5269a28ec91990bf21a2283c5068df51b02290473496112f82431c13994513316093c64f934f32c63d54abe975d1e0a6994be2961f2c4e591484a9a36a18f290c8d18e371ad232d45e2934d246642fc8688e69147e28cc51a8bdb2ace190c829922732c63d54abe975d1e0a6994d2097c52d72431ca89933ea0f7290c51f89b1141e283457b8a3311a6584451d96870fbe508c2e890db2a0a190c9ce907b1469458651c8d69147628cc7bf961115ee4584b0597591b7636045208a3d03365f0464f8ce11dc2156c1a7978f331e3c8c98085412c8a50d471b8df5196a2f149a69233217e43449a799631eaa55f4782975d2f8a62b4b258a33146a467cab396b91ae63624c318dc3324259eca3498032eda3194bc854699c6e290c9d298e71c7a51a4a50986eaeb32104bac51619ad228ec5198f7f2c22327c57b8df51b0229047348a3d1b9e45542ad9957069e663c22293010a82458451c8dbb1dc233845e2934d269e658c7aa975d196a48cc85f90d12afa28f40cd97c12f1e5914ab497c52e56618c6c48d732d7250d48cf572ba8de59ec71b93652c9636ec5218dc32aca375c71e9469352e5284724972b2d7945861648a3f148626c446996870fbe0dbc2e890db2baa0eb451a8f7122c13dfe51c8a3f1efe28dc4da8a330bb628ec3d0961133c25df49f7842f11a622fc460942b226259bca729178b3c33dfc51d8a3d147e28cc521992d0366678451a88d3314d45e690c943325323fa64cb8fe922f240a27bfca3d1efe290c7fa9611147a3dfc5219141285a0d54baa95032efa4fbc5078a0d118222dc45f88bb146628fc4698fd714763dd4b05951b14713dd6b088a3d1efe290c1aa975522825df446088b7146628fc4698e391fae391c6c08e69147245542a88dcf19c235a465a8bc5269a28ec91990bf21a25844a168f75242628f451f8a3303365f0498b827331a2093c51a8bdb29f2327cb0196452ace58a49a7919f26c2658cb5c8f551ae65d746c499f530c64d949d9936f26e64d1c89c934923fe3984bb891f52f0a370cc018dbb2eda504c953551ba4262914b088a3b147e28cc0cd827331a228d43149543326e498437286e70d463d5c3f5951b1dea548c8ea55fda27247acafe4f7f947a3dfc7fa8f7f147628cc51f89b111a6230445f94331fae28e452288f9136248acbb28a3514660d5451e8f19141e283446088d32c225ca4aae83d11e9a502ca0d93d720522b8c8e489e5326662dca818fa125ca4dc440b99ab1faa404a7bfca3d1e323dfccf08a389eff33846b48cb5178a4d3451d9233217e43445198355147a3f5c5228f192346391c6c08e692c2228d45ed95671efe5d548a0942d1e7a63448c78f75193e093c51c8c6521ce4d3cbc894a52d7232f4cb190d92eda35ccabe975d270a4814cfa98ad2a0228ccab39233196a35a451f8bc51b9e4ecc8aa85512c8a600c6e297851bae41449b9934722724d248ff8e612c624cf48b68c51274654dc6dd4f7f946628d4ab38bdb19c235a465a8bc5269a28ec91990bf21a228fc45d89b111a6230445f9433141e28347eb8a4511f236045208e692c2238dc91594471472319487394a520a65ae465e92271ae63624a828dbb1efe2f6c51a8a41178a28ccc3193b1218e544a7bfcf7f2e264cecbdd8dc32afa551cc56992126de6abc8fa89fb0c523eb49ef85d129fe48fc7ab869f32621b9480695eeaa273144c9895e2aa0b23e4519861513d63d9cb409813114e5a3abddca35196a28fcbdd92051b7660bca40d53718a13f5eb088fd7147628fc51c8a3d0336678451a8a330c865bcc5078a0d117e234cb0889b106aa66a4a404fd7948610bc7eb5481946628fc51d94812c223f5c77093ef088a59acc68940b2a0a4faca7d951312fe25ecbff94fd0ba253fac37d9cf2d794a9e62890ceadc728cc34f8a330c1e4f7490999ff2dc6498ab96ce372e5a290a873ca39178a4d346329aa7193e32a2c1ccc9f293567a65198a370f4228fc2ed88d322621854be399e8a90310bc2bc8fd6b13b066cc4e5435a0b209cca1651f59b9e45548fa57f7a33e5fdc51c5759947e236452189eb0fbe26c4a119759286a50bac00ca430fbe27ac51988d90c2a26c447c980124565b44a4086d33072175c2e890e7283557feaa395feb3d328fc51b8f8d0bb626d4cf45455a7664dbcbc29454a81b28fca068a32a43328dc90a942ab2ff36046b48a3f178a28ccb5c8d7334823624c5693b1207b592c6e19aaf235f6484b3d52d5b1a2502aa06c5d72866503496a58a7946e28fc51998a73259692e5218a4511f2506cd2595eea2f70d542ba917f148a45ec9158a33033e5f0432196f3288e234c5219a1126166634a818557281246bca058621207a3d343ce87a7222e45c4b59874d250d49f651f8a370bb61e8493e919b242944c6519860b226168761a7855b3439682e51985db0f4228d494c960d2d36682ad0eca3900da09ccd0e95d4a24f40a43079126b05b5a248f9592db25a28da883ca3f101228cc4698dbb1ad22f149d290890592441c5f9962b305a196481384b1247e) (q (ReplayFast.packedGroup 6 0x234c7bf9611069e45fc52292990abe4724a0d940b1e9a557c51c52999ad22f149a68a33147e234c51a864314765bcc7bf89a314860d3c4cc89a52c2245fc94c8c512196489c9ab983926b633847aa957d17b6559c99f8991133e291491595732346391c8aa97f71bea373c71b8a3d034e32d4b5c99851ae636ec99d99f534824d94a37964b2cf64dccbb88e612dba530471e9565311e5db464f90ceafef3dfcb08835d22fe291451d8a3f146a28cc32196f311a628f40d397f721d2157c9e58449239259ac96a941aafef3dfcb08835d22fe391c5218a45234628ec5198a3f117645546e78ce11ad22f149a68c9f2afe43449a797f7244a3d54abe8a350c865bcc4698a0f141a54146dd8f0526ca38dc4cf8991245655cc5ed9567117e26944cc929918a25554b9f9a4128de4dbc9b98d73196a433c98d976d27465dec6e197851bae5dc48b69350a533290cb088a3b147e28cc3d0912725324cdc7ea9a4aa24f28fc51985db0f425a248935481946628d4ab38bdb1b9e35a451f8bc518ca5e44bb6977b27664dbc9b9934722724d248ff8e612ee247d4bc28dc3263652046dd5687947e290c4d888d32d0e1f7c2e890dab30b290c47c8a3f1362584451d8a3311b227aca119813301666143a696e29eff28f4b088a3b147e28cc5208f7f11a6458451b8f8d0f42176c89899412b4250ac51d8a33147e234c51b87a10bb644c493e8a432c224652a15d42b0c9240948188a39146a09cc9ce81af0356425c811594194763dfc8b08a33147e234c51b87a10bb644c493e8a430a8a2bdcb448c4f1bea36045208a3d2c222f146e7911122aa0d3c7ff919534ea10f45228e47147231949a29941146628fc4698a370f42176c898927d148667a46dd8bc5189e432c73486432de6502c92b8fceb28328d484b9940a85728cc51f88d3146e1e842ed913115ee5a24b3789b528564a64a199219133a3fa2ad0ca33147e234cbd8864310a24862ca0d0592b3709ccabc911ea2c358448b0959b0a8a4442acdca3914824584acd8a3d148a290c51f89b11e325844ca0826f28a23d34ad08a3b147e290c4d88a3311a62bdcb0897e92866291447c940b281246ec88855a1946628ec57b88d32fd250ccca9806d146644442af80ad083256848dd8eed2c7264bca0d5941947228cc51a8a3b147e290c4d888d315ee58448b08a3d2b36291447c8f192fd250ccaae8f4d281650248dd9110ab3728cc7bf959b22c25844ca08443088a5dac51a8a3f11a628ec2178a432f620d4ccd486432de6239457b8a41147228fcb089941085e290c4d88443088a5dac51a93ef147a28ec519826d2aba3d34a059a332b52562ca7a876b2265566e8b08f7f15ee28cc51f88d31bea36045208e69147a584451d91110abe566c1a791bb0a8a150c2a093ef148638dc64f89b12f9e4584b08834f14820b24bb48a39222215042a18a3d04da14140be99b51fa15f3e5228e4723463c649159a512fd247cca19941b2ae65f3c13798952ed6574c7939918af9f28ec519860f2c225f3c6708d69178a4d34abf90d1269e28f451f8a3517b6467ca0594f1244a3d346288f5524c65554abe975d04e25cfcaff5161947228ecb088ce11efe2bdc8b09679218e291472397a3217e28f4139942d2f7a036c1a797d0a17f38e44fd8a332c1635a465a8bc5269a48cc85f90d1147e234c6fa8d811cd228d45ed95672ab65ec432186292de636ec4288a3918ca529482999cb244e5f74cb196b91eaa35ccd20957d2eba67d4c56964b276231443d092992bc6596c8eb954f0cf2456a9d8cd811ad235cc6c48bdb1c7232d45208a3f178a28ccc1793b11b866484b3d94c52ee2639c9bb9803268e69c4afe52cd947e28ccb37929b29e15e8eb3c90c7148a27ec51d8f7f1466582c8b08af7147e234c5208a3d2c2226c447c8f1927be61b451a94511e9a28e4139806d285a4e74bde80db281a5f44b2c90df288e40bcbd19905209217448f68fc51252247c81495ef259a5a74cfb586d946628fc4d88a4511f2587c9efca4513f628fc3ec966123da1b9c9ef50c7a2c258448ca567994724584b08834f1ffe10f47bf9a750a8a465452296791c8e45546e78a0f141a2bdc5198a3f11a637d46c08a411cd228ec5e294a5286a28d45ed95670c865bcc82990c72c8e116c23094a51c8e29147348ce1147a28d4c368a3f1466190cb7989b10336234c30a964d2d0e670cd2f9251252e4cb42e8987f27ae1a8c1049951300a3f34bff96811fda5ad2c36cc651ad232d45e2934d246642fc8688bdb146628d4ab39053244e658c7aa957d1b763c14ce598472d7235ccd20946f353e375c6e1986d2eda327cbc850c79c72431c6b48ce114762f149a68bdb146628d4ab39053244e658c7aa975d196a48cc85f90d12afa28f40cd96111b9e28fc30a953718a25d7c99f96b91ae6551cba39a65240a5db464f99c6a18f36ec7e78c6533953f3e71c8ce11ad232d45e2934d246642fc868922732c63d54abe8f0526ca592cc2396b91ae669046c48c9f1f9d5d1e5198e5731ba114422a9746a86b50d451e5161947252948b08a45218e27ec51e8f7f147e290c4d888f91e3241ec6dd8a3b245638dc6708d69196a2f149a69233217e434457b8a3311a637d45208e692c22587c51a8bdd04e651449ce8f4d193e5034ced934f328e658c8f9902918ca) (ReplayFast.packedGroup 6 0x249ca7d9028ae5b103c51e8a39033628446e78dbb1ad243547bf8bc5269a3194d5397c91ae628ec110923319c232d464f97912eda5dec6e18dd7146a0d3c8aa957f21a24d3ccb18f552afa3c14d2098ad267608a4d438e692a8228fc5198a431c6e5cb44d8855b0a0a0b24a3a9511240e482c1dc8ef9213e511405995572166520484e8e4922a248aca0d93d720522b8cc5b903722ca0f8cca558a7946e313cc539127298a52b4c2b916caacb516cc568dbb1b8647d48288dcf1bae4554ab294c5265e38dccb396471c8e6a7a997d32f298963a689b915731d24622c9dce571cb264ecb14582d978a28cc9a29343305a3142c9dc4bf32754e7651a8a3b1ad228fc519976d2842580462887a130c1488664f8a3b24663dfcaa08d6914665084b00922118a15ce672397391c9158066b496ef2c0143565088a46b50f6a1c50b8a3cb50f6a1c86a8f7f273a08a451d8a332aee6a1c51d8a3f146628dc3d097f92d9955de51a960b1f1a40c4abb8f7f0452089c51d8a330442582c7c690312046534c927999f146e28ec51987a11efe2a7cd468a43086a089c114924f09f654cc26998fb204601a451c82731efe089c54f989920b257acbd691092136531cd024f8d947628fc5198f8d146e1e849cc9218b1f70d5ca7354d39466506451d599f947201ac27f999f339a57ac06d97ad20fa534c84d5419947e234cb05927cb50f4e747bf822704522a7cd438435283228e2b24d5eb01b6072c8945a87a73a43547bf8227045228fc52189b1147628ccb059a872c9210fc5229905134a598ab24ca331efe08a41138a9f249e069c51f8a43147213fc4d89a872e3e28ecb05964931f628448e084db342249ac5198f7f0452089cd438a3b0442582c5219541147e190cb7986292cfe27ecc82922b32e159fe3148a43148a59fcd04904929f64fac30787810d3e54fc44092dea4d728d4ce691f704e601b4a9681c72d8257ac9358f65336e408a778ca3b1efe550451f8a330c865bcc3148ef0b2e3511c7d650d5a73a4354cb88a37147e3dfc54f82270452493cb4b9577136a28ec51987a10bb610d4a0a924b0a8a0d3c4699541147213fcb8f9a8b00d649e4cf198b12d12134ca2192cd2536682ca6a9230a1ab28fc51988d31476290c86a8a370bb61e84898927ca88728e41d883b527b2510acb8cf7f0452089c54f8435283228e286ad39d1422290c51f8f7f1466234c113822913626a1c86a91a332e23dfc54f8a3909fe5c7c50881a714860d3c51f8a3311a6089c114924f044228ecaa0843f0ab6687416495353422682451a84db329253ec32196f32d9a3d5c814944729fe183c91e93dd265a4c0c7a692132b3e47e4c5a92a1279e0eb2cb8d97123d23142cb8ca3b1efe4e741108bc5269a327c9a7996314723194d5399711ad236ec50b97c93482516c71b91551b9e55fc9ad957d1e0a4d949b78e4726e635cc6708a9f09fe5c7ca5281a714860d3c91982270452493c65a9345308a5db4bbd8dc323ea375cbb88e612dba530471e956522da37d49d1942101be668c139806d1de644a4a49952d07c658640e09a11089252f286aca3b1efe4e741108bc5269a327c9a7996314723194d5399711ad236ec50b97c93482516c71b91551b9e55fc9ad957d1e0a4d949b78d7319c252945088a43246632d454f9541147e28cc5228e492cfe10fcd0e8177341228d45ed979129f6559cb66976d21aa3144bbd94211b864e94bc293a32ee245b49bb8e3d1c9a398cb6e93ab1b025b5a8f4ca3b147e28cc2ed87a123d244c4b2d5a87a0566a1c8f6539d9422291aa2dcdcf22aa51bab62cbc5146628d45ed9567219d5e466328a39146628d4ab39790ab8f591cae353a99b9e4ea281ecdbb207946ae8d58a3ead87141416196c2b49369248a358d78d4249528f4ca3f13761f4c8f457e18c2a5f8287cca3331ba53fc2eb96a7946653fc996962923d6183c10296a721f15ce651c806d04e610640cd99f9313a68fcb9c56cd947e28cc32196f311a6202489355aba67e32f2a26ca392c6e28d40368273033614148c5944d2b5606ec0e196cca813237c47396f3319228cc4698a4313c248aca048f5730c2635ca7f879d0f4e17448b896c528b664caa67c643299e4e7287fca4713c243fa7bfcf7f1422291a956ca45059214149565861b0c228caa22c60f0d3e51127bfca171efd5f56a7297d4b29b290c4d8899f2455516e3e9945aa35f44e4c2293492eda47fcbbd8e611b8646bcbb857f9934a5fe2beacfc5286640a27bfca111efd50e6a1c92132fa961863079860a7d7290c51f93eb20521f64ca64f7f9efe5844ab984351ffd55ceab98a3b147e28cc7bf8a43134a64b2ab9d5731efe10d4b088ffeaae758447bf9573148a28f40d3929928a23d34a069467147150365078a0d133e268c4c88a43146628fc469961114765a6c06d80d7281a46c4cc6941b0c1e48f4be397832ffe469c3e9927aa53358447bf9299086a3ffab8fc2752e3d4a6651c8a3f146628ec7bf9299069e157c8e496112ae6291451a86432de6234caaf8f4d2816506a94cca41147628fc7bf8a352c22290cab992992d72290c51e81a72c2228d45199573147226c4321899f1332283c8bd979b08965fdab5cca331322267c9ef961ea07b62b481e57f7889259accff5573887e655a94cca3b147e28d451986432de6))))) (q (q (q (ReplayFast.packedGroup 6 0x55d43c292b30a520da488c54dbb14e28f486a83551efe4c6c2a28a392f7e037c8948a3b04e628cca709441082a01b4a6d90c928e62914508960b147e234c1c983a32622501481594e306fe64148b18fa10da6249c8e6531b947a28e4bdf80df21aa44a47bf8a3b04e628cca70841500da629c110954114864c6c06f84151efe5104036822114765504bea979f148a1414b61919aafab28fc51d8a330c866184b7989b12c16202446990292faa46ac2e8911d23824f7a98dd4731df2432452289fb216e28cc51f9a87148626c451e8f7f21aa0884c538a3b148a23e49ef8bdd142238dc51c94a51012234c6dd8ce11ad22f149a68c9f2afe43449a799631eaa55f47828c65354e5f24d2098ad1ae648cc65a8e69305a6114bb6977b1b8664849b79aaf23e62f7451c8dbb147635a451f8bc522aa5bf49d2931b2c02682c62850c99472066ca20806d04e65b0c8c590c920cd5efec538a3b146628d4bdf8a370f42455cbdf8a3d21aa28d4c538355226d455eb0595a0a26f28fc51b89b5147628cc3d085db1efe0884314954128325b34521913722ae1514b2b8774af7f28446708a3b1efe28f486a8221178a4d3464f934f32c63d546b48dbb14723194d5397c9348235cc9198cb52f225db4bbd8dc33242629c51a86291466559c5ed957f21a255f478298ad350e39a4aa08a3f294a5efc6fa88d32c16190cb3d8a0f141a5ec4828835310a252842a296571faa629c51e97bf146628d4d438f7f21aa08846dd8e6919c2327c6328cb52f2235a451c8bc5269a6a9cbe48d73147648ccbb6977b1b862844a528df50c864d3ccb18f5534826484b3d957f21a255f478298ad20a252848ca986c9fab5314c73931b18a2176c3d089b531625b3490a987f0daa1dd47ea8728a94328ec9198cb5148638dca508e37146a18a451d9233196a3dfcaa0977126aa392471e89fb216e4e74c7354a1a9424d1c89c934923fe3984ce794a9273a4e92bdfca3d1efe43541aa8a39033628446708a3b04422f149a68c9f269e658c7aa8d691b763194d5397c9348235cc9198cb52f225db4bbd8dc33242629c51a86291466559c5ed957f21a255f478298ad044e08a4d438e692a8228fc32196f32f7e1514b2b94db1c724dbcb5990c12f7e28448ca50c1948a391c85b96cd1dee314498d93a52dfa5dc49bb93472272649c9a494f72181539ea2083551472066c217850529ce480c83398b900d66a52b59d9272cd5536ec538a3d21aa0d547bf82210a8a595c51d8a3f1466190cb79960b11a618a451c82272a8226c4a6d96b31efe089c110944129b60d5428294e723355ace52290b71f4a23e49ef94472d6627ec51d8a3f1466190cb79862932e15aceb5994e123a9466e8cd9066a9b7649cb3557bf947628fc51a8a330c865bccc538f7f147a4354110960b350e51041aa8a39294a28446708bc5269a327c9a799631eaa35a46dd8c65354e5f24d208d73246632d4bc8976d2ef6370cc90957f21a255f478298ad045239a45218e3713624dbcbdf850529b651041aa8a390336089c114823701ca0f4cb358a3f148626c451a88e50c86582c40488d30c5228e428293c329be0b0cb63992923f24574a6e902724e647b481a958b245a4704a1796ad24aa1eccc9989e913ca4022a6dd19b20ce4f0c81894df22ba47b48e0902529b64202bdfca3b147e28d451986432de618a49198cb51efe55045229aaf13f642dc77b939d2f7d466e51f89b1147628cc32196f32c1620244698f7f2a8240ac03594e322c653fc8cd94e5247e40947788f57288e27e44f894fb0dc227a448c90152189629e6708a3b1efe28f486a8221178a4d3464f934f32c63d546b48dbb14723194d5397c9348235ccabf90d12afa3c149198cb5044e08a4d438e69147e28cc6e79155314e09cc4698809142249f45089a87147e28f47bf90d5314e202451988d3069e45546708a3b04422f149a68c9f269e658c7aa8d691b7628e46329aa72f926904a2d8dcf2afe4344abe8f05315a35cc9198cb51cd25294d0e9739148a3e0c6fa967b2aca4144c47976d308a4d1462891e91c72699472b8e5912f25b34c35527d946e313c2ed87a12cde5a249a2913122ba3e3493e9031148638e482c957932ce4424723909b1bea5594d32988f1cae3964bb684bf33e1426e51c8f7f045255e4113905920ce01b41398221350e5104cd194f72e4e0f8c84d805526fa4e04857826109e6617c7c28f4129da44b47d3907cb0d72f74c1651e9946628fc404966f136a28ec3d085db148a39a47bf954123d26abc3248e372faa249ca7d4f83947a28e40cd827333161064036834f044e08a4a2080df33463bcca4983e32c323e0c2a08551076a61ac7f582bb05824f04a7b912d204e3ccc7989118b14f6a1c7348a3d1b7633846b48bc5269a3dfc86a8c9f2afe434451d8221269e658c7aa957d1e0a28e46329aa72f9269046b99233196a5e44bb6977b142255946fa945b315a370c8fa90511b9e375c5198a352ace2f6c8aa8a3f11a6202432196f3314e28f451c819b147628fc51a8a330c865bccd43880911a628446dd8ce11ad22f149a68f7f21aa327cabf90d104424d3ccb18f552afa3c146329aa72f926904c568d73267648cc65a8227045239a4aa094412e5a659cc938a451c8e419cb3594f72e3247aca7f94810d3e38e44d8916329ca) (ReplayFast.packedGroup 6 0x3dfcaa08a431c6e27ac3ef89b12dce5f2454f8d73193e67049f1933b33ea31449a298452eda5dec85c8df52eb2458c40491ed27724eccb43834f2c9659ecb4083b9258649043c08fc30cb64c0c8468a1111861b4cd578f712fce156cb7250b9946628ec86a96e7147e290c4d887df0c2a236446088bb141e2834bac90b92d0254141dc8a450ab65442782ca3909fe28f40cd8f7f1e0a08a4113924f33c63dfc51e8f050452089c51c8a3b1466435451f88d92a82290c4f587df13623d9c52296d10da665343ce87a723da4134b408a3f14861f7c4f5899f1346283cb4592472fbd653651f90d514861f7c51d89eb1466185446c8f7f2a8265347ee85d729aa49fa7b3c615148627ac9f18581033613fc51f924f136267043ef88d9087e63544cf89a31ece136cbed92d723ca4cb4800903524825c7c1648f4d2fae4e34ae596cb338a46cc95c81e51e953c165088a46b3c7135ccf15759947e2024b059758a1ab285c86a8f7f147a2a7c5088a46a1ab285c6dd8ce11ad22f149a68a3d1efe435464f957f21a228ec110934f32c63d54abe8f05246632d41138229350e39a4aa08a3f146628e46329aa72f9235ccd2098ad314e5efc139806d11a62024b0591371bea5064b668bdd147a5efc86a8a392b4a28cc51f8f7f21aa629cbdf8a3d044e08a489b903d0442587c7b18a110a8a234cb4d80db20b2437cb2c82a5311664ec51c819b04e63ccc80b8a4513f601b451d8a3f1466106498899db07223c5cb0b838506fe4274d3b8f5f0136025c89e91432402100483e94d9243a49147c08205278260440a4903923e15696894824f146628fc7bf8a3b350e629c89b903d1cd236ec6708d69178a4d3464f957f21a208849a799631eaa55f47828c65354e5f24d20961f1ec629145088e471bea62b471c964b294a2024469806d04e635cc9198cb52a82662c20c95a51e2a5e7c8ed982d26e661149a3976d22725decaec5419946e313ca0c8f8d0bb61e84c5896891c7240c4ad0964b20b255e45ee99f32eda5dec6e199212cf646bc51c827333f228e4282806d208e106477f947aa35f2914823960d24ae2844a6298e708324224bcf91f2abb34d246e191ff32425762b66ca330c8664ee51f8f7f14766a1c86a98a72f7e28f489b903d1cd236ec6708d69178a4d3464f957f21a208849a799631eaa55f47828a3918ca6a9cbe49a412c3e3d8c5228a1113f6391c6fa98ad1c72592ca52819b04e635cc9198cb52a8218a4b7990b732765b349b98c51268e4d148d74f639422465281ed61f147228f489b8f7f21aa5efcc538221207a3d8cc368a3a9ec73d8c5198a3f136228f47bf90d5044e08a4bdf98a7147640f452288f927be587c5088545147244dc40488d304e65504b4d80db20b250cc86f9017054a511cb7d4f63a252093c51e90d52f7e629c5088545226e28e4139834f2b4a3d8c1d18393280a0e147878f5f27065362b7dca4511f227ecced839134920dfc490891b2df540f6b0f8a112329587e51c94a5226e37d4d438a3f147a3dfc86a97bf101228cc46998a71b7633846b48bc5269a327cabf90d1147608849a799631eaa55f47828c65354e5f24d208d73246632d47349541148638dc508961f17ba40f451e8f7f21aa088451d8a39314e5efc89b8a431c6e587c5ee94a5033628fc4048a3311a601b4139954133f262748c582070412606c51c97bf00da28f4139819b314e6274cfc850514763dfc86a82270442290c51f89b1226e202451988d32a825a6c82c943305863bc420c9914b03744a412781c518a2606c89b8df519c228ec7bf8a3d21aa08845e2934d193e4d3ccb18f551ad236ec51c8c65354e5f24d208d73246632d49a298452eda5dec6e199212cf6629ca2997bf208a55fc868957d1e0a6a1c5088a3f1362202451988d31cd227ec7249771110a2234d4b91071185606e282806d147e0b2420c95a5322a175c360981b28f64b6a81eca45207a27ec47c988f2eda61149a29343305a31445f98bf134da3e64a7d86e534a66134b9e8a0d0d8a57bc4f2901f2026294ac8ac55b322a3be405298a32a8a5dfa778c885111a52aab0fca3b147e26c44048a3311a65ec45068a0f2c3e28ec51f8a330c5228e4469806d1efe550428288851de2628c3ec987f25ad587e52288f927be587a89bd8a7147628cc7bf8a3d21aa088411497bf2c1628fc40488d3147201b4139954106aa510420a80df29c244dcbdf8a3d21aa3dfca2099a307c6037c1aa8ef3082a629c51d8a332c1628e40368273033644a4a49931b0a8a595ca6d947329b638e4c538a3d21aa0d547bf822126361514b2b8a39294a28ecbdf82731466037ca709a87147e36ec6708d69178a4d3464f957f21a24d3ccb18f552afa3c146329aa72f926904c568d73246632d473495410c52284432196f330c258a477b9441334628e482294e69def291472390b72d9a3bdcb778c51268a6114bb6977b1b8664849b79373268e44e49a491ff1cc25dc4b7e93a51b02600aa39d8af28e63be4b37854514724114a26566fb24e53da89bca3728323e3489b85db136a62c4b378a43206258dcb06915d0a8a55e4b2b910931d254c484d54f7948a151451c8a3d01be44a40cd944133460f8c03682730442089c114954120ce53dc81596492e4e46740e481c1352a4874b4e8509209258649748775097a)) (q (ReplayFast.packedGroup 6 0x528e6fa926f1b0251baae3ca3b0c1e55bcaa091ccafc7285c51e53edac7a2914b1693ed193e2f149a68a331e6e28d4ab38bdb20a6489ca208a411476285c67099952466314499f95552e265cfcb4f8a372fc637d48ca8e3722aa373c91b8e4914723194a529335267655a4b259725196a5b64934945b2cf65dc49bb934722724d24c52949d2c82375cc318d812f995c962ad8a392f1e1414164834f04424444aa697692e495f8eb16834f148a156ca208a412bea58f4b8d93ed2e9e039422297e2a6cf592c9b35aa1a6e66a829b3d37326cd51be99d97c528de59ec828983f3076375cb20963126ee4d1cae39138ac7b5844b165819948a28e42828a331e6e28d43218e571cb252a44c18f5724c2496490987b30f5a562cc9491053032080ccd988d72c79642e51c8a353216514c7ca99292946484cd0a9260a3fb28dc4d98a330c8661944f586db23f9528ea5198c721ba684aae3d34926ca571cc525a25869e6892912d8f523c14d9e9a3967b22725dc49b29348adb342ec99a8d752db1651651c81ab32896a9e9a69aa71471629673198a4a69739849a551879cc2461a9b2ce6131494cee6ba933aa68f39a49a35569aad24d92bdbd7b726cd4cfe99f9224b08f611c9125863b0c63712b53d6a7146d62d6c5a8a38ab37566c51e57d1afa2291a7bdc5731ef54d062bb9340aadf55bc51d588d8af262328a0ca872281663ecc78a46ad935b2451a59c7b38e28e29a1d05318ca4d0cbee8a39232e420caaa585194865ea427492d320453dee13c8f7ab13b627451c551d94825ea4afa951d30a2575420c82c92c12408c1db83b1076a5e2c86e90272bbe018c024929d252204d491d5593887e156c1a795932fc568ee8e08a370db628cc3d090591366510451c82730a0a55e478e910520fe4cb4824928322161cdc3979a3aa39b66a48e659e9abea67a2782ca43055e151427492d32f52437a8fcd87531cd5046a088a329e6f2914a2096ed14714d0621f9340a7db285c51e59a7834e669ac5dca370baa62eab16ca11148d614e1549852a3fb28dc51987a123fa58b49f6953ca47328e428292391e6e47e2b32ca370f425992a08c5cf2821414e8298a38a6830b8c9a04ff781b63fdacc8cd81348567a651c819b328a4164cd75a17996a5e42b32c7072cc95f3665a92332f995106a208a40a673327c99c556f8c1e55bacf9d9f32072685a855ca431c6e468c85550d5946e28e4a528c65146628d4ab38bdb18a233845e28c9f266951163109444a883510486a99e91475510650b9440a133426451a4f7f869e08a4833965905824f22a20d441147a3dfc1109990a88351046fa8a331efe550451d90d51e0a28f4cc88a3f2dce20249dc98211c7248bc6708a39178a4d346329aa7244e683c7aa97c91ad235cc99d935721a255f4cfa9233193e32d4a529a93148a444c6289345308a5db490293672c965dec508960b2ab6089c54f8e692e22151451990d52ab628d420c911313f628e40368841147e28ec506819b11b23dfcaa0969b01b64164cac88c32622283c152888f2c2e5604d4a98a334ee0824a389a2f288d5c4651e8a3504e6662c20c8a4513f6391c036922f22525c448918f1522ea093c77c97c323b63eb49b98d810f024d1c9df913930064d246e29772b52728cc51f8f7f2a8228ec86a99912772284451e880930422a7cd4953b9947a664451f96e7288220246fa8ce114722f149a68c65354e489cd078f551efe5f246b48d7326764d5c868957d33ea327c1138a9f147648cc65a8f051cd2066ca5290d51b9e4ee4a108a3d2dce2844cb35421948a391c508942121aa28ec5088dcf193e48cc6708a3d1466185451f88d91efe55046b48bc52c8e27ac3ef89b133824f8c8b1942311f231448d09345308a5db4bbd920527666a7c6eb8dc52442580413984191f3649048f98f4d29c24224beb905917ba045483854219c72592ca1094c51c7228ec5228a111c8e373c5198a3f141a48cca5288d9178a54dc3218a0f18a243e49a298452eda48148aa9a64a98b2f748898c51268a6114bb6977b240a4eccb3d94c5302e4224b1596b722aa4cca889ca3b147e28cc2ed9413136a54348899398a88328f47bf99912882338451c8bc5269a3194d539227341e3d54be48d691ae64cec9ab90d12afa67d464f8a9f2dce28ec9198cb51e0a39a40cd94a51466435430a8a3f11b2550440490b9148a391c5088f83245e582c4fd9821216e38e451a8bdd200609cc06f841500da5e7c77c94e1315e4044c1697c7308a5f0cbb68fad2ef648146c0878126ce576c9df98031b8a4cac9b79373268e44e49a491ff1cc25dc4b7e8dd72c6a3bccc9394f69f07435478290b9148a391c51e99912dce3dfc6708a39178a4d346329aa7244e683c7aa97c91ad235cc99d935721a255f4cfa8c9f153e32d4734819b14664ee47c18a3f11b21f7c8b199272e313e0e71c8f832843373c5198a3f1476283450892331472529463288d91ad228d4bc895370c86283cbb68c5121f25deca109454ae335104113966b2e32419a85bc9fb147628cc30a8a3f11b23dfcaa086290c8642dca0e949120ca43c2c10c615147e23644f593e32846608285cd6e71422659c51e56e799c235a45e2934d14723194d53922726ae4344d078f552afa28ec9198cb51e0a39a4a528a3d1466435430a8a3f11b2) (q (ReplayFast.packedGroup 6 0x290c8d18e372882290491b91551b9e48cc51e8c9f2aaa5cfcc3d9569278637d4b258a39294a3194b9293352f9a60fcc31926922814f0e2ad95f52e365d3c11393c2b193290c4f0925311f228cc3219441136248acc64880911a6502477e97171eae53fc7a698c5103a5f5a8e7d0d530e9478e35288c929fd4506a2d8dd723ea59048c1d5d726ea60c2cc3d4452051558e51a86a10bc649529afca4324a628cc3a389e126be558a9f0d253148623e44d8922b14661854c0588d927c21b4ccc351679466190caf192531486459cb6a5117947a066c51986432de60884469826d24a651041f083550af2445c8c18f4d228261845218efd11f226c49eb8ae3326662dc40e91e2a73f290c9298a33119e4e7c8e758bfacf658b2bcbd79725814c669299319317d655e9348df52ab636eca9e52c1b2d607340e792c0a2cf494c4e189c114662834c984efd9466234c92996f31df93cde5088a46ac5b290c71b91a32bae5dc4c18d34726ca4d248e5ca192271607eb6c953cb4eb0d5cd3a5a03b406607ac15c43b06be60aac5fca4313d662fa87cca0d21f13ddebb6946ea25f28e451e996b049e103c51c8a3d04da066c2bc835d0abe44bc7bb80e323964874118817930615046929950d1466233c9cc94112cb541ce36d9072a6cf28d451e90972b3544fe1138229322562965218e3926ea3f4c9a3913926924d94c52913f1c8e5272d50ca431c6e468cd50530baeda680ca9e53c38af20f5407280e327864c2a98cca330f424c62a9ed83b2a7a64849b3563da2aa5eda912c7a10db64892929ca1124a5693e8299a4ea4a7494ca20963d14822914b16843f14724dac51b8a331e6e28d432182e30ab60b241a79167344a655c52191bb0a86550451d89b32fda53ec83487a1142e182c51e9593036253ccbc7902b00d6133c8e095f3288663d4a908f5724b24782929d253148a5574cb38a42afc35f84519555d978a4d345198f37146a559c5ed9053244e5574627933f232a239432197e324a618a4b1e9441148248dc9ab962d1c9229144d98a3b24661e8450b86db19c23d549ac954b1bea556c6dd91cd2a820884be4956f193e32d4b4f97912eda4cecbe294a92aae60ecc90967b2a7a41449b9934722724d249b2977132ce38da8e6d253148a659caa5955d146628ec8ca97e31e6e58f4b1691cd148954f68aa90d6aaaf3604c1f54a9946a395c72c94a92aae260c7ab9259b46a49628e6d6652c16470436d87a1136628d447286430c52156c1a791c733ae571c8e6953d31ea4a1c42897b12c0a198c92c914d346a40a2aa5ca3924a65104520962d2c7a552aaaeca4524a6557479b8a3514664654998955b1b7637d463299cb178a559c5ed9053269a489c51c94a5308e4d5cbf18a410c52494c52288e50c86066c91c8a3b142e33847aa93592c1648cca208505321658b4afa92372a9a550411097c90452089c8338c9f196a5a7cd2c910f2056423cbc8823723825db4ca1933b20925f1488590d72d1a57e4cf299fb1ad64ef4d018e373076592c7be554da6623cdc51a8a412c7a46549298a39148a28cc0cd8a17288258b4b9097c12a9a1514157842f09d24694980917d21be0d4c2aa854f05ca010cbd888d324455536520963d232a3cdc51a862924a65f8c51c8a4511ca28cc321819b247228ec71b93311bea3194ce58bc52ace2f6c829934d244e5294c239357142e33847aa93592466327cd1c973f2d3e5104282990b2ab636ec91b954d196a5e44bb6933b2f8a435cb25962d2e4239242ad978f30324dcc9a3913926924d94bb8967b265660ec6c0983eaabb659c521554d947255340e2955ca66328e4520963d24a65104aa5962cafc7494c52297e3178a4d345198f37146a559c5ed9053244e314499f9357147628dc51c94a518ca4cc4d269359193e42ecb4f94411482190c5228505232a18a4929819b11ca48e4c85923327da556c6dd8df5246e58b4cd482210452089c65a9a592672686c11b933b2db25f14bdb983b324259ec8288f7d32ce38dacd4d62d069e58b4b1e8a452602151471b93ed1bea2f149a68a331e6e28d4ab38bdb20a6489c628933f26ae28ec51b8a39294a31949989a4d26b2327c85d969f288229043218505232a18a4929819b11ca48e4c85955b1b7648dccd48a1719c24cd499d97c521ae592c91997211c92156cbc79a6130324dcc9a3913926924d94bb8967b265660ecd0196d91ad632d4b7989b12aba05f47a692ad30c2698abf1d96714853df6c90967b1482291451c850524a6066c8ca8f37146a2394a20962d2e4218a4b1e8e492ee24ddc9a3913926924d947be9818a7db58b4a209253148258f451c954b948a57d4aa5974ea4a73cdc5198a3524a628ea8caca33148a58b4b1e91951486510452093ed2fc628ec64f8bc5269a3cdc51a956717b6414c9138a1719c26654c1c8f55338236ec91991551b9e57d491b8e4914724d0ca51963d148a4654519944114824fb4bf1962d2bea28e4aa5974f1bea45546e78a43338236ec64f8bc5269a3cdc51a956717b6414c9138a3b142e3384cca98391eaa48cc9a1973f2d3e49bc91b8e492e4a32d4bc8976d1b0251baa51d54b2e7e313cba7969f29462914b16855b14725e3c6328c9f05920d3c5198f37146a559c5ed8bc52eda4cd4bc88c7718f258ec65a821304424444bb4998f2325) (ReplayFast.packedGroup 6 0x494c8d19ab327861514a20915532ce62148c18e47267629046c092372e3660fc6fa955b24d25edc6dd983b324259ec8289373268e472c9a493652c62639c64f97ccae3715e4b8d518398a228cc51a956717b633845e28c9f26694f0e5198a352ace45045218c6517b62f146708c51146e28e4a52906f1432284492991a31c6e4d348299227267e4d5c7aa9359356651049e18a41246e3604c03987b2306157c2ad8cb51c8e60bcc1f9956a30737d471b9141146628d4aad8dbb22aa559c5ed8bc5269a414c913933f26ae33847aa9359300e36045218c6520de690c86b964b24a66acc1a78af7142223e48d18643147a327c99a983f30766484b3d918331ce61d4be696f31362661c11091c934a1661e9298a4311f228cccf289b110f248accc353c3a2aa283450c91411486284492988f9288228f4d598a372e4228d431488e513f6283c5198643148248dc17093c31c8e28e463290d5033648b46708a33146a559c5ed8bc5269a414c9138c51267e3d5451b94a520de4cec6c0983f24d24d5c9ac969f2f6e28645088e3724a66acc64f98011b7660ecc90936f35425bf49d2911730e948b6bcd9261245a5a744e094fd23325c7cd4a90413051600692991413566286451b8c9f19c228cc51a956717b62f149a69053244e314499f8f55294a41bc99d8d81307e49a49ab93592d3e5edc5218a111c6e48cc30a980113d635acc3a986332424dbcd5096fd274e32d4cb5876b0eca4c128a0d1411422291ab58d6b129fd450650c9140b08f4d348299227308e420c99f5141946628d4ab38bdb178a4d3482992272282313c99f935719c23d549ac9233147a47f42a28a11310a32d4ad5973f2d3e5104520971b1bea5d7c9bb87a1246e45546e78643193e671cbb6933b2ad25c546e79441148248dc5198a352ace2f6c5e2934d20a6489c8a08c4f267e4d5c6708f5526b248cc51e91fd0a8a2844c428cb52b565cfcb4f91552ebe327cce3976d267655a4b8d8df532ce391c9bb8d811eed5c5671c9714a283450471c8a39294a2f145ed8a33146a559c829934d244e3194ce5984726ae33847aa9359246628f48fe85451422621465a98332e7e5a7ca208a412e3637d49bb87a1246e45546e78643193e671cbb6933b2ad25c56b258d81307e49a4a2d967b314a59046eb983b30c636ecc3a86152e29450651c94a5178a2f6c5198a352ace414c9a6922718ca672cc23935719c23d549ac9233147a47f42a28a11310a32d4c19973f2d3e5104520971b1bea45047239377246e45546e78d8130f655a47bb53f394661e8450686db1366494c47c8a0f0c86233c4f5986528225ba49f995609eef28cc51a956717b62f1464f99c1338e36ec7bb5377946628d4ab38bdb178a4d34829922718a24cfc9ab8ce11eaa4d6451b8a39294a3194837969f147a066c52091fd2282391c2a29441246e45546e79253141e190c9198a11310a5c6c65a8df5305e4cecab49377147a338452091fd146a28dc8a08e47147231945088a332ace2f6c5e2934d20a6489c628933f1eaa52948378545310a32d4c17933b1b9e510491b935726b25a7c8aa95692e3637d492991a31b0260fc934945b2cf641449b9934723964d249b296312c82375cc318c9f2f994dde71c964b1efe49a4a2d967b314a5dc4b2093771bae4d1cc1d9863239636ec9a488cf26ca43e4c3a4f7f946e28e4a528c6518a228cc51a956717b633845e28c9f2db15c6e170971b01c603947bf9650a28328f45089966a3fb5104520923722aa373c5e2934d17b628cc51a956720a6489c9ab9253141e338451e8a4311f22844c1c8f5526b247f45e2934d17b628cc51a956720a6489c508983926ae33847aa935924a6290c47c8a4122aa373c5078643246645043d089b30db628349cf8dbb225e290c929914118ca672c51c94a50db623e44d98a330f42283451a8643141e4e7c6dd8bc5269a2f6cab39053244e2844c1c935719c23d549ac91a31c6e5104520923722aa373c9198a3d27865c946fa8cb5193e693cc22973f2eda5a7c99d926f2f8a592ca2d967b2bae4d1c8e5934926ca4dd4b208dd730763604c1f512f9c8e3604c03926f193e44ba8feca37189e47f44d98dbb141a45ac723980724de327c6c08a4324a6319451c89b311f238dc5198a352ace2f6c9198ce128822f149a1973f3486516c9b7962d2cf647d46fa983b318a60fca5793351ad648acbe9516b869e28dc7ca8a3914861b6c51987a10c86494ca2095f50ab6571c9eb928723762794ceb9a0931fe01ac17281af31e245ac11b92bf265a4a0c8f19148a25f3194ce58a39294a38dca209237178a2f6c5198a352ace414c6708a3d24a668e4b9f987b2a92516c9b7962d2cf647d46fa983b29ae60fc8979a172ed93e5652186db14661e8432192531f2a3e5c2ea86a122be43bc46493b51f4262dc4b0896322e25feca38912b1fc945065e2934d17b628cc51a956720a6489c508983926ae33847aa93592882290491b91551b9e31446c098072282391c51c94a518ca41bcc3d9569239e327c5198a352ace2f6c5e28ce1294a41bc71b9253266a60fc934945b26de58b4b3d91f51bea618c88bd1172f99473e6c08e3724a635aca57926928b64dbcb1691f5239e618a8a0cbc5269a2f6c5198a352ace414c9138a1130724d5c6708f5526b2601c6c08c5124a6)))) (q (q (ReplayFast.packedGroup 6 0x525c8f99878a7e7494c9f98a3321fe1e845208f371422291cc2392532a1a510451e988d15ee0d3c2a291d7310636ec50c9885196a37d4cb38e471b0248dc8aa8dcf246633845e2934d132e28e463295e304e66a9c8d19227337a658c9b08f5524de4504c968d6b209a5d74b9f97c5295e60c29f9d3f311f2578a9f9d3f32bc560c6a2d983b2cf6375c828964126e658c4c185141948e0d3c51e97a92f7a4502af1ce39146643fc3d08a411e6e2844523984724a65434a208a3d311a2bdc1a7854523ae620c6dd8a19310a32d45068df532ce391c6c09237141e190c8aa8dcf246633845e2934d18ca6a9c91399bd32c64d847aa926f2c964134b9f9a4328b659ecc5297712c823f4c6eb93473076472ca5793491ad64d94c6e95e2a09b327ca1f58839466190c4679883209a19fc46153f3b08e43fc79b8a411422291c1a7854515ee475c51e8a19310a5104c468df532ce391cc158d81246e28cc3d0864322aa373c9198ce124a62f149a691a327e666b47848a3918ca36eca228273354e489ccde9a0f26c23d54937998b141a28cc3d09253141e190c8a9860b27b622c497297e50f06511cb19871332ba53f47f999aab317596ccc58fa11fda234c6b5975d2f8a516cb3d905126e64d1c8e5934926ca58c4b208dd7307652bcbe49891223e10f482c4fedafca58cccae867f1fda52aacc5cce1178a4d346329aa7244e28f45238545310a683c7aa8a3904e6662c0368dbb196a5104c468df532ce391c1a7923722aa373cd1095cd07e60edc9ec94bf220a13e48259833147a5ea489f97c0b067313c9a298332e7e51bcbb68c9f3089475e51987a10c86475c2e7867b2d61421651e97bd30a13cdea208a41246e28cc87f87a124a6283c32191551b9e611c6708a3d178a4d345218e371e6e23e44d986db27e628341a7988d147231947ca8dbb1bea6a9c9af922726ae3604b768e47210a2f149a68c65354e489cc1c8f54a10b4214c03926f2c9658b4b3d945b2f8a5d746b588d32bc6176c915915f32621cb4c2653e1ad3a65729edca330c86494c8a987450c4a182c45893db0cfa58caa22c34f1466190ca20944528160ee4c32d3b5344543fec238a3d288228dc87f8a111432291c1a78a3904e65ef452097a9228344fcbe850ff978a4d3462890cb244e4d5c51b9253141e28cc32191551b9e611c9198ce1147a51045218e3711f243fc5088a0d30723d549ac8a411b023decc039237311a391c6fa8a3918ca4d148a0973f30f655a4b25962d2cf6516cbe292691b7652bc467986513d635acb79949727c22124a8258bfa8b662fa7bdc55b14825c841a798711ef654728b5cbc519c25cfc64f9554a283529464f9a38b1ff57d4c7f5847b08e38e49299141356645ac2a28a332c165edca86968d178a4d345ed8a352ace414c91393572466338451e944122aa0d3c9e18c4f267e3d549ac8a1132ce391c6328a19310a290465a92372e3656ac6fa955b29e25cfc6dd8d6b2d3e690486b964b1b0252bca9e983b1cae3964c908977097e59ecbe998a5305e47e29e1d25322826acc1a7916b0a8a28ccb0597b72a1a5a3451a8a3d2882284450c8a412e36556ca788d8119c248cc5e28bdb146628d4ab39053142245048b58a3d32ce3194ce58a1924a66acc1a78a39294a4f0cb9f934d244e60e47aa94412f6e2834520971b2ab636ecd218545310a66f4b4f8df5246e391cc238e390f4218a44728a0f0c8635aca57953d1cae3964c6e84c12f124ed4a0599b3214953c6a208a3311a66794a7895f91f4240acae6913f07225d52c23cbc517b628cc51a95672f6e28e463299cb308e4d34829922726ae33847aa935914324fcc6dd8a1124a6468cd59916b0a8a51049198a3d22aa659cc428e47148232d46c09807246e5c6cd278df52e7e690c86b99c7288228f49299141356645ac5088a332c165edca86968d141a2904b8d88f913f628d450786431f4a578ccf292150d461a948d38879264a4152ce3cd6b295e60ecc90967b20a24dcc9a391cb26924d94b1898e730ea5db464f99c6a2d7290c50c8a332f6e283451a93f313664504508925311f2582ca86968d11ca6acc4fd8a0f0c8628f4a20834f1f2a29048b59441147a450451997b70f42494c52186db143228d450789b311f22834d59834f1f2a290491b8bc517b6559c51c8c653396611c9a69053244e4d5c6708f5526b2582cabe8a4324a63e9490a9166aafb35acabe8a11234638dc9198f19294a655c51a9253141e5edc52189b311f228cc3d08a0d1f2a1b6c8a0960b2a1a5a34321944107c222cca0593d7250e62dc4f28fa12c664b94a7e871b2649655ecab834f1486494ca208a332bea156cae393d7250e46ec8e49a0931fe12241728043211e4afc11b9942b2af4f0c723973f1b0261eca579956a2d745acb32965b2bf2660c3f699fb22ba5d44ca383b91f9248329e1cc9f347148369068384af6f5edc71c925322826acc9e18545146628d4ab38bdb178a4d34829922718a24cfc9ab8ce11eaa4d6451b862911ca283c3219233147a51045088a19141a659cc428e47196a28e4632819b294a41bc8c1969f26763dfc52092372e36655c72b8e592f4e63744ba92612ff62324cd996a6af6f33845198a352ace2f6c5e2934d20a6489c628933f1eaa4d5c9ac914118ca28dc51c94a520de5a7c51e8a191422) (q (ReplayFast.packedGroup 6 0x56c4b1299ad2d3a27044e1907920e65104b768a38a0e7651c4cb90731f6a40a430792a314662464bf652a3a546249cbf652a38db626cc97a92872092279495191490e662374c7559ad94663de4b05925330e228dca86968d2cca57e4b2d962511f256c43f687a1141a1b6c4d99847147a28e413989fb335a3c2450c8a0f2e0a494c51b8a332c165994b2d90310f42284451e8a3904e66acc520806d328a68fcc78905922fa413c114956f34755c16ca392f32e0a258448f91a712324124520921d1f6e40a4a2392250c1e188c3b492df220644ea7dbca371f6e68d42ea97b4b0e33de4508984730e2642492988f9147a28e413989fb10a2203c3f695b1123e659cd245909b0e228e451e819b1422494c47c984735665104c84969d23ee2904bd49245153e644c77183592b794916c238f7935662904a208a3d2f5228e4139924514225ef4793590994326422c89c27332256426a209871055e3de4508925311f2611c51e8a3904e66acc519960b13f65ef4cb38a412f525964c84910f21be408ca3097b30c92283450792531ef26accc389847288228f4bd49659147201b42748545055e066c47c827313f628ccd249705122e647c8d390492e96058490e98a11f46443c86f9023037653fc90f93c922520c94c495909a88213a492981613212647cc44566dacb2443c86f966cb0e33de492988f9308e28f451c8273356627eca208a412f5261c4c03903110a2203c3f695b120ce692448c891d1432611c7bc9ab31482510451e988d14725ea40cd8a1104e628ccbde94cf28a22834cac8f4d23be3c9c92251dfa4a623e4c238a3d147209cc7bc9ab330e227ecd24896312c2066c5199705141e41248d38a5328e248748ef82090ed24bfac03ca19308e3de4d598a41288228f451c97a9142209ccbde98071e4e4912c03d84724a63de4d598a3d147209ccbde8e37148261c47239441311a37d4036923719c22f149a68c65354e489c64f949b1eaa66540cd94a51422468c519960b13f648cc57b8d81300e598c90a8c51268a68e4b9f987b141a283ca9e96d51f1240bcbd9910f210e494c4fd95830dce6acca208a330832676ca2c97811126446cbf4833f1f5a1df481f56d59466494c8d18f79142238dca208a41246e6acc51e9847311a37d4c388e471b0233845e2934d18ca6a9c9138c9f29363d54cca9807246628e4a52960b15ee598c90a8c51268a68e4b9f987b2a7a283c506902527323e8c92988f91466676cb6a94feab7b5a74a2095bd05820aeccdc90229e4f5104ade82c10742419c8118f2722f954f646788d31b7635acbe294af2a795b568d39146acc7391c6fa8ce1178a4d346329aa7244e526c7aa8f791422494c47c91a3246628ccb3196d52e9666b49cc8d6b135e283c628975d268a68e4b9f94af24d254f46dd8615119e2104ced99592d1e451ac38ca3900da510451e97a903365c84139925330e257d4ca299e933f26274d0f9943231650d482c90df2596409c2428203040e15ccc294f799ef2494c7bd950d14661e849f99847147a51041a78a41317e4fbc47c8907121265545219399229e28e4d14909700da09cc92988f914865104b3b8a32b453494cc5f88f914864fbc2a2834f312159de113913f20b2443c81596773452467499697e130ca44c2c5fca411ef64fcc5ee98472466338451e9441178a62fcb9f8a3918ca425cc1598bf147a29049f98a39212e3384919973f17ba611c64f8bc518ca6a9c51c8419069e28cca1f9343196a2fcc5f89a6d2d6e5d04c4a959933121aecabc908727c160ae52182af0a8a60acc288c4f268a327c5e28c65354e28cc9a1983734714f869f099ccb17f327c50898bf147a611c5208a3904e6290c9f990973226286471c9441147a611c520988d1bea373c6708bc5269a4d3c6329aa7332a526c7aa969f246e45546c0987b2ad2592c6278a3900da09cc52199671c8e151420c8f7b27e62f749198a33310a32d4cf9976d307e49a4a2d967b2ee262947e99641268e375c8e5983b30c64d246dd987531964d94a09984f2d363c52c5fca11178a4d3464f934f288228f4c238a41311a37d491b834f14663dec9f98bdd22aa373c9198ce124a6468cce08a3918ca36ec1399097354e6654a4d8f552d3e49bcc5f99671c8e644c6c09a4328b659ec8289373268e472c9a493652c6259046eb983b213260fac5fd1551b9e3dec51999c11b7633845e2934d193e4d3c6329aa7332a526c7aa969f24de28e45089441147a611c520988d1bea38dcb2598bea1335db4cf98cb50abe426480b5913b2ce0d3c929944109d25ea480b96593226540cc84816125d162fe92994411b025bb4d218e47317d69d650c8a3d34ea5f4406d959ab3e731945e28c4f268a67cc51c4f7b9ef628445234f7ba7e6611c9198ce1147a29047bd973f193e28dc20c834f178a31448658bdd2aaa50fcb5b8cb504de157cca998429ef7611ca208a3d146e2904bd48a11069e4fcc9298f7b055e13a4c15854532ce28e4139909728926144b2c90173212058447c950325d34124c8f9a4925d2421cade4f7b99c22f149a68c512196489c64f999529363d54b4f9441147a611c520988d1bea48dc5088a3727e62f748aa8dcf2466494c5198a431c6e23e46c08f7b30f6391cab4964b2c5a59eca2d97c524d236ecc1f94af13d65db46b589b12456) (ReplayFast.packedGroup 6 0x28d492999a51486468c9a08e4727de38dcbc7923709ba06c46e797c1238e36ec937964b26e666446c09a4328b659ecbb8934b22724d249048e5d293a59046eb983b307e31948c159919c8e494c52191a31c6e37d451d8a1719c22f149a68c9f269e3144865999529363d5451b94a514665d7cd1c99d92d3e373c8aa8dbb24de592c9b98a352ace2f6c9199611147a06c4cc8945b2cf65dc46c098c91ad652bcc1d8dd72c82527472e9209230e44e485593a930ea61e4bb651c79466190c52194412c220b8c92988cf0c2a28448e3854106ee0dccaa8928f063e26c4a0e932d2d4a5dba7fbd6110896112451e857728823fdcc4c51f5a6e660eca2d8dd723ea5a8ab08d6111475451e8a392f120925aaac23da3933b155a66e79155148248dcab45611942e6acc1a79ab32c22611c7bc9253356661c483f91f720622144407908514662c04ad887ed288228f45208a43147241e40d581af1f22190ca244f91b08e494c7bc8a3923ee3e447c5903110a2203c3f6907f160256c45199ab330e2421451b87a11482510451e988d20f206bc83381ab20b2624452185451422688c8e350799316265c5068a11146628dc3d0944124a66acc51e8a41311a41e44e189c12d3a290c2a28a3904e627ecb559105223e527c82498bb34ea5504110822720b23c7499691bf0e66656432188b5208e63acca190291ffa4bd2cacd253138627044fd8a3332b25ac4a3887790eea19f477c91c4a10b510451e8a41148615141578a3904e6286484251f7a882494c7bc9ab3147a611c83f8a41311a41e44e1969d30e2290c2a282af147209cc519960b13f647dc3d0950d242a596c2e793992056283489498dd06b20d4c1ab90df2cb26564abc99451e425974b559105243641248bb84e5237e4524820897525ea421c7ae990d2c9d637650c98dcac9f1034b2758dd9466494c7bc9441356628f4c23907f14826234b0591f72a1a5a349cc8a0d138661c452185450f42596c2e796b131ba475c5ee969d20f240ac8948c4f242a41846fa92371b02270471c8bc5269a3194d53922726ae28e49198ce11422262cc7f8ee31fb63eac8df8e47214e44fc2f4843b2cb24e1c833905925963f9c39d9a31304a48a4813933f22d640e47aa93592d3e61ec814953d1f895ac6b588a32a253290c51e8a3904e6066c2749105037e071490d912901ae59628fbd441356628f4c23907f14825a74c388a430a8a0abc51c8a37033613a48fb97a91e0a4b4c8a08a9f2b79450651c8a37148228f41398a1128824504521507fb5660d3cc2392531ef227ec51e8a3904e641fc7c88f8b10a2203c3f689092b62659c9798ffd14665d2c51b87a128826accc388a41311a01b49b380db035e28649cd932d20623b74acd954131060b94a948edf1486151415792eb1ad661041889a473362607404d92b326fe3cd485152ebb08e494c7bc89fb147a28e4139907f1f223e2c428880f0fda2424ad8996725e63ff4519974b146e1e84a209ab330e24bac3728a41311a01b49b380db035e28649cd932d20623b74acd9541310636ec9198bc518ca6a9c9a6998119c25174cde97c92d3e327c65a82e52a5237d491b8a11189e47cc7238a430a8a0abc71c9a410832433c3218add17ba411c78b960d309e495cc0f50cfa4a63de4d599233178a3194d53934d20fe2424407974b146e2864c238a3920624d9c76e8a3d01b6566ccc089fb04e63e447c588510fda56c4cb392f31ffa28cc3d0944130e24bac3728a41311a01b40d7939b265a5504c418dbb2f926904670945d337a5a7c64f8cb505ca54a46fa92371422313c8f98e47148615141578e390832433c9298a3311ca3d5cba883b931b5433e5ee8f17219e613c985588394661854467887331064b8c7ee86c1208d4d9ed59834f1ef26acc83f9031147a419ca20984730e23e2c428880f14665d2c51b87a11482623450c8a111f22290c2a28a391dc6471c82c98913446190c9b35a23a8920e4447299fb34456246c419366ae9741fc8189ab330e2290c2a29441055e611c51e8a3904e628648428a40a0ff494c7bc9ab31466582c83f8a372cb65d2c9f78a41069e44fea209ab3147a40acc388a430a8a44fcc48574b94663de4b05925320fe28dca86968d2cb640acd5998711486151451c9847147a5104520974b0356437c8eb9448ae97494c7bc9ab3147a611ccb38a3320fe28dc3d0960b2cb6173ca86968d273248548308a412e962864508902b282261c451c8273223e0d3c5218ee3256d447e51e822901ae447a95bd177146e290c2a29441055e494c4fd92b72cb259b488797f52436421ca75959f25e64ed497e89771f8a5882771cee3044e5f4283fd25330e2290ca209847147a28e4139907f120e290450c9140a0ff5104c388a43055e3de4d59854509d24b4c51c8a3d32ce611c1398a412f52284483f90872cda2864bde507f947201b4a208a3d1e0a5ea452182af0a8a13a4969819b2e4209cc92989fb25d6412483f912d0a122864bde9085256e5964b36910f202e3db490d83252d8206f41f695e8b2cf61c45218a3d1422659aca1ca3d328a416451c850500da290c217854528820abc13992531e5e650c8c591212e6212147a184e526f64abac38d847147a28e413992531ef228ccb0589fb11f261c451b96650f4254344d986db2cb62834b4695f90fda))) (q (ReplayFast.packedGroup 6 0x64849b793732cf65dc49a599a12692482472e949d31ce3604be65213a4265e6aab1d253146a283c5198a0d268218a432188e52c1627ecb0895632d921a84abd92130f5a4954cd9993f1f5e2324a0399ab28e24bc47d69190b39728ec5198a3514865844a2099cb146e41a43d089b3268223943219a3514765104b088a3720d228cc3d0935f31ea46ecc4259cb9476290ccfd93ef2c2210fc51c826d178a4d3464f934f146628d4ab38bdb20a6526cabf923326865c4c9ac8c653396290427f81b10c864d044728e4708961124a2082e324a6468c71b8ff71b765c8484599531e9a52945088a0d142e283ca298ce1319a65ac88698471bea5a7cd209253146a283c51993410c52190c47296112d921a843b787ad3366501c4cc9748b48361846b59a4121ae592c9b99a03266a3144ac581cd2d5e4a2ccea97e8b40735ac723925323463fdc6dd93412c22680cc90967b2ee24d2ccd0934924125cecc3a93a4afd3290c4d98a3b288258448348a3333f61324bf484c30442112c9f78a4132664a1c8ae99d706a6437ca558043276a285cbcb586194864d04b089253288228cc40489b130c267944cc89a527ae49c4ba499332bf264fc40e9594b3f7510452099fb268228cc51d960b24a627ecb0882e3148623e451c81b109fe4dac13984cb2a5a28dcb3297070f4241a4a86965b2bf250f4b4687ed25f663d448c9a09228d67ee9a08a331476582ca20961114820b8c5218ff724a628d44728643147206c427f936b099623e451b96652e0e1e84834950d2cb668d4afc968d0fda63d4cfd99832ea20d3c8dd915d07720e12af7d5ef2052266ca4f543d946e1754a1e5899947258442258449087e4fbc9a0925313f628ccc4c946700ce5504ab7995d27ae5a74caf558b9472562c50b8fef038a65aad1aca35346a635a7fbd6111fee15dcd594ff7b56658447fb81b114713fdeb088ff72882648c1718a409fef58447fb81b114713fde5218a331fee6704aad4ff7ac2251041718a40aab728dc520955b2882584426e8ff7242258427fbc4cb142e3fdc51c555bb5665844aad81b11471556e5198a351476556c32188cf2dd25104b08989732464c62aadca33268228d4aad944114826a0451b96112882039407191b12fd6669ac91d611324651027a6cf4d0f2e65aa9a0d3411422291a9a0d611288228e450b8a3d268266945205341ac2228ec51c8a17147a290c9a081b1148226cc8aa841900da13fca20827314661e84aaa95412ade47ec114822721da540c1a79403237645ccccb90672bd60c0c1828f1b2b75500e9298a4311f228ec36d8a330f42500cb08515594664d045218a3b0f425554aa091fb1b76373c8aa8a1719c22f149a68c9f269e540c62790cb332a526c7aa97c92d3e49bc71b8a3d044248cc65a96c52eda4ceca208a41246e5f14a2d936f2c2215dc4d98a352ade089c1a786db24a6468c47c8a0d141e28447ca93d731ea4a248dd915d344a479c723974f26e637d4b3d9771269644e49a492091cba5274b208dd730763604c1f5555aa064d0451d8a430db628cc3d096111472285c51e81b10aee494caaa8273223e519c06d91b1331a5fb43078a41136623e4a01d8f528063edca965555ac2228ec50b8a3d0aee290c9a08a411366510491b8ce1178a4d3464f934f2a06313c865999529363d545ed8a33146a559caaa92332e7e5a7c6e79155338236ec937834f24a6468c71b88f9141a283c5088f9522fe391cc7a91bb331a6214224844b196a5d3cb628df51b025db4b25987b2a9260fc8fa58f5a4a6290c47c8a3b0db628ccbf698f5250e183c9ea5503ac2228e450b8a3d0aee5104a818ff726d62902a81d4411472285c51e9721268258440d885772a0663541108229044e63f452084ff26d65c7c2248529236266bc03582372ba23cbcc5a992934ce66747899144b1ab6354a20961105c62902c6aca3b246628e450b9341146a540c6dd8ce1178a4d3464f934f17b628ccab3905329363d54cca9611288213748aa834f14861b6c92991a31c6e1e8451e85771b9e635447c8e472fe632d4a1f973f2d3e49bc520923726d626cc224844b141a283cba78f951bea4d7cb2593731b02690ca2d967b2ee24d2c89c934924123974a4e96411bae60ecc1f97912ed95fce52192532c2228f42bb88f9146a28ec2af99d71466190c52186db0f42584451e857724a626ccc7a97f31dfa4a1c8ae896725823d5c9da94ff28165a12a81ca333382290a9a0d6111472285c51e9441268266945205341a88228dc51c9611142e28f49a085771fee4dac5205341a2aa494c52191a31c6e28ec51c8a1719c22f149a68c9f269e3144865999529363d549a0855f246632d4a1f973f2d3e156c72395032c22510451b8a3d036215dc6e78a33146a5b14321976d267655a4520923726d623e4224844b0a5614a4ba78df52c964dcc6c0983f24d2516cb3d9771269644e49a492091cba5274b208dd73076618c6dd987513d6602cb798efd30261d34a1c5341ac22510451b84dd1472285c51e81b10aee2904cd2936b26821124225975f044208a483399af00d608dc11a95972b0e42840b590af20fa5742bafd611288228dc51d8a39142e28f42bb8a4126d6112c2248ff72e9e37d46708bc5269a327c9a78c5121966654a4d8f55294a28ccbaf9a3933b25a7cb909155069e) (q (ReplayFast.packedGroup 4 0x4d04b0894411466290c52099fb0892112cb058ff720b25ea451b87a120d228e40d884ff04e601b44d996152a5a50f49a0925313f64fbcb08843f2cc228ec5198a370f425994af7950d204a55c43f69898af535844cfd844908963fdc82c944114825ea48338a39142e519a7fbd341146628ecb0899fb087e510452082e3148628d447286431fee28dc3d09069136668d45198a370f42190c9a088e52c16494c4fd93ef2c22130cb32950d204a57e4b4687ed25f65d44b12994722ba3f24bd24ff79fee36eca208a41246e28ec9198bc5269a327c9a78a33146a559c5ed90532936290ccfd93ef2c2210fc9a197132682190c50b8ce12e7e672c65a97912eda4cecbe2957f26b25a7c7239253234638dc5089563294a494c51a9611148228ec52199fb27de10fc51c84ff2882283c5198a0d2e42672c0d893410c52190c47289fb0896112417183e106aa535cb35906707b267fc20284132266550cbcd9261326e69544e086a3302952966fa94a518a21e846c0983f2c7a60ecb25992126e659ecbb8934b33424d249048e5d293a639cc3a98611332484aa52ca3b142228e4a528ff71b7648cc5e2934d193e4d3c5198a352ace2f6c829949b26865c4c50b8ce12e7e32d4bc8976d26765f14abf93592d3e3194723925323465844b6c963d3076) (ReplayFast.packedGroup 1 0x51d96df142e584451e56dfadbe28e2b08d611268215dcd595341b56658449a094411482669451c53419476)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008000800400000804000000000000000000000a000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008000800400000804000000000000000000000a000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008000800400000804000000000000000000000a000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 85, 87, 174, 183, 206, 219, 235, 251] 0x80008000800400000804000000000000000000000a000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
