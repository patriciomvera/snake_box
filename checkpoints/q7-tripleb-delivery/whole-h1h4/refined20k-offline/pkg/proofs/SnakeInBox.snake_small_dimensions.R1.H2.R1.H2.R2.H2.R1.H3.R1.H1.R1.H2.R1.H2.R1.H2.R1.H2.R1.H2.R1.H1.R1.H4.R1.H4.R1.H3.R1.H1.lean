import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c54869)) (.fork (leaf 0x1922a444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd5da4246)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x167ec829a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x106e06262)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeddd43a6)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x11b806)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11e635270)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe2dbe24e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x72064)) (.fork (leaf 0x14227c4d897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc758730c)) (leaf 0x1e62ec59833)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x12be50278)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 17 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 121, 25] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3345686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdc5b1360)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xd219c32863)) (.fork (leaf 0x15229c52889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023f470881)) (.fork (leaf 0x17627c4d81b) (leaf 0x148860))) (.fork (.fork (leaf 0xba15422815) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc05792f0)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x125643484)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe75c738c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c728e3)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x116e2626c)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x101dfc260)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xcf597242)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13365f4bc)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xba15426845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x109e0c264)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762744d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf15db256)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xbc5712e0)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x121e3c272)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2744c895) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x128820)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153876))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11462126a)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfedf63ea)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xcb58f240)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x104177) (leaf 0x12fe5827a)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(bitC h 58 0 1 (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x114a27)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdf5b736c)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x10e615428)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x4e01c)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf8dea25a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc3d802fe)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x13b8c6)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644b889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeadce252)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xb355f2bc)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11a62d26e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844e821) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xd2d9e33a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13666527e)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23a472869)) (.fork (leaf 0x13a2444688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x124898)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1328b4)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12b826)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb956b236)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11fe3846e)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe3dc024e)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1da2c4568a5) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13583a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2102202402803004)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x12de54278)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de39c678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdd5b3364)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622a452889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x10d613424)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x5)) (.fork (leaf 0x1ba2744d895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12d8aa)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11e88c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x10a16f) (leaf 0x126645488)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1298a2)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2c45782f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11862926c)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xea1541a815)) (.fork (leaf 0x1822844e891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10aa13) (leaf 0x102dfe3fa)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xd159b244)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x1346614c0)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 33 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141852))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdb5af24a)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10ae0e264)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x17627c4d893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12c828)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11d80a)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13a844)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x144858))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe65c5388)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1622bc558a7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11562326a)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4e899) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xffdf83ee)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcd593242)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13e84c)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe0dba24c)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x14227c4e89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x110619268)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfadee25c)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11f88e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x129e4c276)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214427811) (leaf 0xecdd2254)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb5563234)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11c63126e)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x15a29416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04262)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd4da2246)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1376674cc)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13623445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd65a5348)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x107607262)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13e2744d88b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee5d53a8)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8569236)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11f637270)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x143856))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe35bf24e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762bc5588b) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x111e1c268)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7506a)) (.fork (leaf 0x14227c4b81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x12ce52278)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdcdb2362)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023c470881)) (.fork (leaf 0x1422744d895) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc157b2f4)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x125e44486)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe7dc838e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17e2c45788f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11762744c)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1025fd3f8)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x122894)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x104a07) (leaf 0x133e604be)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 33 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12581a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10a60d264)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf1ddc3b6)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xbd5732e4)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x122e3e272)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x146685286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x114e2226a)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x11620c05803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b866))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xff5f73ec)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x121812)) (leaf 0x17a2ec598ab)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 18 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe05b924c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e2b4558a3) (leaf 0x175ee42a2))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1348b8)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5602c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12e82c)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc4d82302)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x128e4a276)) (leaf 0x1ca38c52865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22644b889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a824)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb4561234)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15787e))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11b62f26e)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7a0d416825)) (.fork (leaf 0x1c629451883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1318b2)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x123896)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x136e664ca)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239454869)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd85a9248)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2b452825) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10960b264)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf05d9256)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba56d236)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1398c2)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe45c124e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x113e2026a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfe5f525e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xca58d240)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x13d8ca)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdedb624c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10de14426)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x7)) (.fork (leaf 0x17a2844e895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf7de825a)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc357f23c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126e4648a)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1141f5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe9dcc252)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xb255d2b8)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13783e)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227448821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1035ff3fc)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xd1d9c336)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x134e624c2)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 13 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 33 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x133836)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf3de0258)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbf57723a)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x124e42274)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x117195) (leaf 0x147e88288))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe6dc638a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13683c)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x12222408809)) (.fork (leaf 0x1822844f89d) (leaf 0x160eba572))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x130830)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xce595242)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x132e5e27c)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16228448889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12789e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da394568a5)) (.fork (leaf 0x1762b4558a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x6a054)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfb5ef3dc)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc6d8623e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13c848)) (leaf 0x1ea3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722844c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc214426849) (leaf 0xed5d33a4)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xb6565234)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1388c0)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106605262)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd55a3246)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x15226444809) (leaf 0x137e684ce)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 1 6 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11e23445883) (leaf 0x140850))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd5da4346)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15a29451825) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x106e0640a)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ee39c6b877)) (.fork (leaf 0x13e2744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xee5d5254)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb7d68236)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11ee36270)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe2dbe37a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762bc558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x73066)) (.fork (leaf 0x17e2844f897) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfc5f125c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc7d8830e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12c651278)) (leaf 0x1ea3b4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 24 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 21 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdcdb224a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xde1ac33863)) (.fork (leaf 0x1622a453889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10ce12266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023e470881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf55e3258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x125e44274)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe7dc8250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1622bc5382f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11762726c)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1025fd260)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x122814)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x133e6027c)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd9dac248)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xda19426845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16b6cf29c))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x109e0c416)) (leaf 0x1ea35462895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf1ddc256)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xbcd722e2)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x12263d272)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be35c678c7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x114621440)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xff5f725e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcbd9031e)) (leaf 0x17e2f45d8b3)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x13065927a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 53 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2023c4748d1)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdfdb824c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d22e454889) (leaf 0x151872))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x134838)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x4f01e)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xc4581300)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x128649276)) (leaf 0x1ca38c62865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x11a804)) (.fork (leaf 0x17e2bc5388f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11ae2e26e)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x14227c1081f)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x131832)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x123816)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x136e6627e)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239464869)) (.fork (leaf 0x19a2444688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd7da8248)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd219431825) (leaf 0x108e0a264)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13e2744d81b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12b8a6)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb9d6c236)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x139842)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2744a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe3dc037e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17a6ed5d8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11361f26a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x610a212422843084)) (.fork (leaf 0x13e25c4781f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc9d8c240)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13d84a)) (leaf 0x1ea39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 57 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12681c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722a452889) (leaf 0x1726dd2a0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x10de14266)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x85)) (.fork (leaf 0x1422744a88d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc2d7e23c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x126e46274)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1ae27c4b817) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe95cb252)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1de2c45782f) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x118e2a26c)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1035ff260)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdbdb024a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b627c4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12c8a8)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11d88a)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13a8c4)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1622bc5588f) (leaf 0x17e6f55e8))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x115623444)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e891) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1005f93f0)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xcdd94242)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13e8cc)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12781e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x15e2b45582b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x110619430)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6604c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfb5ef25c)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc658523e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x12a64d276)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xed5d3254)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb5d64234)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x138840)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xea1941a825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd619431843) (leaf 0x105e04406)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd4da2342)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0x19224444809) (leaf 0x137e6827e)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 10 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23a472869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x124818)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10760740c)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xeedd63aa)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb8d6a236)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11fe38270)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a2644a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe35bf37c)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762bc5582b) (leaf 0x179eec5d6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x111e1c436)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x79072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12d653278)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 5 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 57 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdd5b324a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023e440879)) (.fork (leaf 0x1d22a453889) (leaf 0x150870))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x20238460881)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12d82a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11e80c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x126645274)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x129822)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1de2fc588af) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x117e2826c)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x102dfe260)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x13466127c)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12589a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10a60d418)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf25dd256)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbdd742e6)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12363f272)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1a233c668cb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17def45e6))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x114e22442)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xffdf825e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x121892)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe05b9370)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc568ab) (leaf 0x1766e52a2))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x10fe18268)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5b036)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12e8ac)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11f80e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x12964b276)) (leaf 0x1ea3b4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12a8a4)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb4d62234)) (.fork (leaf 0x15e29c4782f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11be3026e)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xda19416825)) (.fork (leaf 0x1c62ac51883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105603262)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xd45a1246)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13766727e)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x109145) (leaf 0xd8daa248)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x20230440841)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10960b414)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62744d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf0dda256)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbbd702de)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12163b272)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe45c1380)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17aeee5da))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x113e2043e)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xfedf625e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcad8e240)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0x12f65727a)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 57 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdf5b724c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10e615266)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x87)) (.fork (leaf 0x17a2844e88d) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf85e925a)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc357f2fc)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13b846)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1181f5)) (.fork (leaf 0x13225c4a889) (leaf 0x1458da))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea5cd252)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb2d5e2ba)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1378be)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844e821) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x10218428821) (leaf 0x103e00260)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd259d338)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13f84e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e2444788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdc5b124a)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16eed629e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1338b6)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf45e1258)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbfd782ee)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x125643274)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2644b893) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe75c7250)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1622bc5388f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1368bc)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1308b0)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xced96242)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x13365f27c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 37 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a228448889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe25bd24e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762b45588b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x110e1a432)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x6b056)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfbdf025c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc758723e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13c8c8)) (leaf 0x1ea3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22844c889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xeddd4254)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xb6d66234)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11de34270)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xde19c17827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x106605408)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd55a3344)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x13866927e)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 1 7 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 24 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21cc30a889e8803190c46043f590ee0fd21f4c3e9116d0ffe241844487fb0f4c39b43fb8b5613e21f3c88107cd0fe6675835919d90f0e6a083c31a850fde36489330d8d0fd632e873687e722ec35189570d41078e6ae81e31abd0fc628d87de87af0f5c45943ef8732230a1eac8b3085a0f521f6c5bf0b7a06021f5c33510810fa643c83e78a3617121e9c70107a50f962f1894d0bd10f5e2668939099d0f56459860f090e13321e9c6ff03010f46438887511a50f3e18f891506410f3645f873f12be1ce20bdc17b03210f1e36089570d7d0c4618888bc875b230c19a8224875722dc2db88790b890e963828180874716dc463407f80fe22dc23688be84670be417f8225118d08b6119822d02fd0e5e460831b0646017c1aa818e871322dc43d85c486ff22dc07481a086f3145c2be4377917e196c39b43758e7e255439e4367917e21dc3758736866f0024448882510e6227a19ac7a90f560602198c6d30d9a064218bc8bf05260a3c39b831590ee231a189c4bb11610c3e3a3830e862305b4390830f8e960642186c4bf11610c2e28b87ab09f10bde2c3893f0b010bbe48585c285db21dc45f42eb8dd21bb40c042e580fa22dc43d88be82db22f438e816d0e410b2e148828d02fd0b1e1358271031d0b166be8d8c83e307c45cb42c183e22e5215ec1f117250aee0f88b90856f07c45c740a7814e2a92156c0a715450a8e0538aa08543029c54f429f814e2a720f3c1e7152d0a760f38a92852f079c548427b83ce2a3a13cc1e7151907a60f48a7284ef07a4538427583d229ba134c1e914d9098e0f48a6a84c3088c508425f8446283a12ec223141909361118a0a849707cc4f5421b8436276a115c21b13b1087610e89cc844f08744e541ef937a089c0f789ae8453089c4d54209841219144604225918621dc32e87de843f21dc42042198b0e24cc2c24211816a22ca0f8cb8b00022e32012c8b30162009405b40319176093c018825683db278c4f2807588b201d445e41eb88d622fa0f4ca67036229a20f3ca89151603de28e851f116e03dc46140a79532071c54d40a1892e028445c40a59476029451e400b8016293451d8a3d01fa002c1108223149a029c5008a111446002c5278a2b146903f650a88f1142d029e51e8a3b13e623b44fa400b8452029c1118a130442281410f89f10436278407e81e903d607b40f881e70016362c6c489708017002c4bf41e783ce26320f8c211132d07b60f889a483d707b44da41e983d2271207ec21913a5029e111822103e6086c10e8a271452285450b8a111402280c4f989f513da276c4e680a703de07ac4d689af1352267407e899a814f26f44db89b9014e0892114ca2b1471089e1138999032a266a113c1eb1339089626488b28447281c0e08a08844307cc10f89ee83e7088411181f303de07ac4df89c1137226b44d789a9133a03ec4cd4223843a273a110c21b13b9087e10f821d0432274210fc21b13bd08764e380031391086e4ea81af13ad08660f481f3138507a60f681e9136507b60f881ed134507c610881f11329084610882191b12361c4b74219801625f2108c1e7131507ce0f481ef136107a60f681e9134107b60f881ed132507c60f881f31b0e36144b641f3801625ea0f8c1e7131107be0f481eb133d07a60f681e9132107b60f681ef1b0a360c4b541ef801625e20f6c1e7130d07ae0f4898f03d607b46c08d7f12cd07b6005897483d7079c4c141e983d207ac6c18d8112d107ae005897683d326140f3c8ad1301002e454897280130024495800a83cb0024494800a83c70024493800a83c30024492800a83b3002448f800a800f0024487800a800b00144718006838f001447080068383001446f80068007001446e80068003000446d80028363000446c8002835f000446b8002832b000446a8002832322bc45588ce831f22b445488cc830322ac45788ca82ff22a445688c882fb20cc005417b8ce2001a0bbc66f000d05c6336800682db19a400341558cce001a0a9c665000d05463318006829f18a400141438c4a000a0a0c621001504fe2998006827b14bc003412d8a4e001a095c525000d04a62918006824f13d4001412588ea001a08fc473000d045e2388006820f110400341058876001a081c439000d040621b800681ff10d400340fd880a000a07dc403000503e600383ff000903c600383fd0009039e00383fb0009039600383f90009038e00383f70009038600183f50001033e00183f3000102ce00183f1000102b600183ef000102ae00183ed0001026600183eb0001025e1f48008812b0f54004409387560022048c2ef0011023e1158004811b08a4002408b844e0012044c2250009021e1118004810b08840024083843a0012040c21b000901b610c800480d307cc000406783e20002032c1ef0001018e083800480c30414002405f8206001202ec0ff0009016e04c800480b3025400240578126001202ac0910009012e0478004808b022c002403f8112001201ec087000900ce032800480630184002402b80be0012014c05d0009009e02d8004804b015c002402380aa0012010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1433945938fbe230a2c8c7e7118512de25b88b0896b12d4458458f897222c22c6c5e51171162e2f088b88b0f1c8c45e45838e7222fa2bdc741117d15de38f88bc866f1e1419b4573800207d22b5c7211179110e00184428ad307643cc431b863623022b3c1b101990ac615888bc856b0ad445e42f183b20bc2159c2b3117901ae0d7806a849f093c45d4565832a00b2191c32311810c6618c88c0863f0c7c460431d863a2302190c32111810d1e1a388c2869f0d3c461434d869a230a1a5c34b118515860e38108827304e445a455f826a22d209bc13711690df61be88c489f306c427c419b833622da0cec19d116d06660cc88b6833f067c45b455d84ae22ea12ac2551175094612888ba8aaf1f5c46041e583ca22722aac737117d154e42288c68aa32124463454f8012227a2a6c841118d152e2f388b88a93212c4634541908e231a298c843118d02c605888b289a7134c459437586ea22fa26ac1af0889134626a88b2899b1334459435f8bd222e21adc4d1116509d62f188b884bb177c45c421d86b60d7c46840fd84ea22c407e8a5b145629445298a5d09c222cc51e8a41145e087450a80a1142d03f6298825d147a28ec5158a2f01fa087222dcc5908b6316a29fc8b90bc225142f24131826222d229ec8c710f216dc264453b813e02740bf4539917e19741b3453785fa05fa05bc0b71165101e0ca86790856101a29ac8c512360df2202c4051375097612e8a4487730ee46a6453387723522298c25d148d07b60f689e68a17142c4fb452f834e069445d818f04020e0412b452d980609cc6024507835e0a44283452b9666172c59a452998b21d3462d45278f0622ca042c8bb049e021412845258b3e056c0c88523800a063a290cb6f03ae2db228fcb4116862ccc59a8b27121a2c7a28ecc030daa3012260c5c5116d094e12988ba894b183c2ef439d893e177a1a4c82b073a230a12fc8c110c2219445e82050635092e460820507820c6a111c7490e8a234a110c8c104020d5418f41f3908e07a637588bc83b722dc0d1819e83af184c45c81d703b622dc30d88b283cf146c2be40df857e1d3445e40a78692230a052c195080d028e06f88b48017147428f80a703ce086c54381e904be092c00581f30442088c5318a5114ca285451580a3142e294c4f284a51161028e4f58a03014a285c50a8a5314a227cc4fa80a3098222ca052ca1113fa283c5128a35014a2922125c24b143e28ac519425f9456097c51a8a4b0016299228fc11b156514765638ab684ef046c558421b84ee147412e8a4b0436097c51b451d94c209745228a3b147a297c52988f314a1097610d8a2b146508760f78a1a843707bc1258a2083df097428e851f0436087420281ee8a3f07b44f4451d8a1627e2202c9b7085e26e2003cb7b000e2df21e1cbbd000a2efa1ddcbcb07762f2c11e8bcc877722ec33d8bcc85cf0eec4598c9305ce32521ddcc93080a32521c8c39107762304688881b1a1d0e4645d88b51a1e0e4468843bb9a1e0e1c68843b98772350c1dd8d40877323041e18d43077235021e1c3c3118d14666b681e51add09866ba80091aed097e1258a2504c2142c1108a008497097c28c81ed0495146628589fc83db07b4458411b954e22d4554811b1189143e45f8baf0cbe2ec20cbc197116d143646082f3072d06f659981bd1669142e4f9807f13e914265288a5309da139c0c8403b91621074454803a875722dc28d86090755141e038806a8a070644280c1c1031d13ee36b84fa89ff1ffc3f4436999d60da467644fb8dba064227bc6f7089a1112261c4c306250a2614486d511750d76675835d19d913d645e84f312ba1c8a279c71b117904a62be81290b01133e1458281031d11ee45b80ed08f504be0ad812e8993231c420895d109106860d088b687730ee4263c3bb118112fe459849f0c1e13321ddc85f0776231a25ec8b309a2045c25dc4db03210e0645d81a3034a06a40c7827d07022342046c15f02c205fa02fc8bb04ae00c446083230636023402f44b390b61e6c425405f80be063a258c1cd11690206040818e895712f445844a991d2062a253c8b5021e22d406b8147026d125e0d280d703190e0645d838104fe095a249c16100d5120e460838505f60c6a240c35506ae063a23fc8bd0e42254439141179166134408b84cc858f0b1c128447d8e3a22f20bdc8bf0e8205ec39b447b834a067a02ec197033a017423cc1a7031d11de27484eb11a511d63f987ef0fda1fc40c884e309ca234a239cceb0fea33b21c3c387118911c606c83ce88df113425b43a58e0e0e92236c67d030100be01788b4878735046a183c310c622f2235c8b90c1616dc2f2445d91860e641be445b8eae1d4c0c8445987820aba228c7f70ff6234a220c3d3108110fe5718af8887b2ccc0d58b3488771e1c3ad44398e8224dc39d40b9817222ca21bc725117910d632e8829078d0fa645b861708c616ec1f444338cba20a43f544318a2e0f4a20fcd2703c234a20bdc12502f5106e6758ced0ffe20040c843fd917e197443b83fc817702ec4594419832218ec39240b5916623ac05a41eb908a2534425407f80fe07ac459441798563102209cca103b2328a206cd550819104631f88c083c7078c6b1440d83c63582205c7ef0fda234a202c791117d10063f288c28417082c20044039126) (ReplayFast.packedGroup 6 0x22fc18781910ca215ea225c44b09a904fe09f812d0b890d6e268893706b5106645e8311061e115420c4671861e064431d858689a722cc26c846109a519be45e863f10d211f2263c46509a90f161e284c68cdb1b8436f88d2840f082410388bc8cd70d241d086be8c7318e42244669833623f40ce46678302197c05246658a8e045412e44c391621134261830a8cc722d41c580dd0cc604640984663916a0e2c06e81fb0c9e04c2330c40f014912c625881c90b19197e2a285430301193e088817e821705fc046810a8c93075c03f84cc8217034408585668c8f094448982548c8b05fc04680cc8c871fc43f9819086030bfc179830111822174298407580ea22c2320c8b5029600dc099453785f614da0efc1cf03be2342317c8c101ba0e3c102824b12420c62316c1f90ae518a645d80350c5118ae0a3814b031d18a645d8205071e093a313c247049205fa2efc7a30f4a06022eec7a30cae170a2edc5db0ec60b7c45e45db8ece22ea104c2090c8222ea2eccc2f1871175e1c1823106f9174e6628cda857732d464482ba8b97317c63945c7986a313a2d8cc35189114966048c1e8a43001c5f9451997be2fca1e1cbdf17f10ade15b83c28a1f2ce45a6450b96722d4a282cb0d1645140e5868b2884f309e457c411b82362b5227fcabb15a913de08d8ace89732aec56744b3892633c42ee8cd88927104c2ee8cdc8827104c24985db196d104e2098cc68927124c15d85d91915124e20f85d718e9107e20f85d318c1107e1dd85cb18950eee1dd85c7186d0eee13d85b1184109ee1158521181508ae003850f17e9001e1dd822b04f6001c5d043bb87762f82115c41f045614645b2441f87f6142c5a743fb877213fc59d43b9853e13dc592429f853e12e4587429f84f212cc57d4279845a0a7c572422d823609e4568411b84c6046c55e402d801e00340ca804f045a00b2145c28b0db61b8c140850285d316640ab8524844f22e42a2860f093a177a0d8c5430f3e06c428b850507f5083e174820e80830ba402041ef83de2904113849314b1098e0f78263083e290a1c8c391077117a61c885e88bcb17942f4462599d233f2311cce719f918866748cfa8c3f339c67d461b997a334a30cccbd19a1185663f82c08c273154636460d98ae31aa302cc5518d5180e6158c428c032ffc60a45ff980230522fdcc01182d17e61518bea83e32d640f845f796b607c22f9cb31168917be5978b448bdb2cc45a342ad960a2c62005c00b15e10a760058aee83df0a740f78a1c853b286451842619aca098213bcd651ad103f607e8ad8845303f456b400b81fa002c56d421b84522afa07ec5ed04ee0ab414e80fd04362a122f6c229158917ae1148ac084c3359c13041e39ab2078a1dccd3f077117a669e83b88a6734ec29945e79a7214ca1c8cd0d072117966858390880b342420245e39a0e1012183cd05060d178668183068bbb330c209c5db19650b0664882c0857b323c15e42e7991a104c1738c9a8827104c65445db8bb2176c64382e7192d176e2098ca48bb331c42ebcc5d0ba7311c2e5cc330b8f30742d8cc070a432fc4287c3bb17b90a8e5d582a285432e9c150429797460a5a1e1cb9f04f50eee00383bb07862e742878bb287870f0c5e043bb87762f3a0f8cb6b03e109a65b48268849b2d9c12642b796c608aa003c519056e001c5b0852116e1001e0038b7e8a332d2c285cb3709ff2c8427bcb0b09732bdc259cae1053f2b3413cc11b1571098e52b82268237124c08d829f04f229e452a82628237046c5554493947e107e50c8a2c83db26a40f642c5934e07b2130c2c504c214646b9426184c235ea162c2c5083e14646b8441f84c235e21c8c41f1a4a0e4468c441f883e34c2202c4051a460e4468b4405883e34ba183c3071a420e4468a4307883e34b2160c2c105ce327a160c41319590af615e82e719390af62098caa85770aec1738c988577104c65342a385460aec2878bba85770f0c5e442a387762f5a150c2a10546143c5dc42a387862f1a150c3bb17a90a5e14b82a10a1e2eda150c3c317890a5e1dd8bd284f709ec14b850f17690a5e1e18bc284f70eec5e841f183e209ec2908b7884f7001c5c34269858209a42908b7684d3001c5c2424d857a09342908b74849b001c5c1422b857608ac2908b728457001c5c0422984520a8c07e8a7f052d08a608d8aae844f089c150827b04d229ea113c11b155907b6126850b03da08ac113822908090bfe18388c305fe1e8446043819a360d2468e42578f4a14142d884f883eb1e3445f41f3834e0e02040c0011176095c018808103e904761db83c5078207ca02ec05d116d03be0d7807d092503360d8811d01de0332254c8c30ca613fa224c0010d0219643164445835e1124222439d9172183c1ce425f90ba097a24bc1af09ed11de0d280d70952125a097c8b5006e04ba23ac1af092511c6460835708e111be25988c688071fb43f7847708e90ffe458848d08dd0c2e0d783fe84670bcc11940098012100a09ac1b1061500ee01d88ba821322c425c8935061903ae0e3835701d6051c06c8108826722d409988f5026902e630e8009105a1e4c44f40b5816a02e21e7c3cf11810f961f288b88137070404d4345868a230a2e2c5c7116d0abe15788bc8b87000431645c18fc2230a2d5c7e9118516963f188c28b47))) (q (ReplayFast.packedGroup 6 0x183c1af46a590f622dc43b86a50e7512f607284bc8c7319d439445dd8f3a18e22ebc6ff0bb9090e2eb88c4842f090c10b415b8dfa056a1b0c6db099e1b8c369435d99d633b41ae83608f0b0dcc3c247258e4a22f239cc7391189191e32388ba89ff17ac27f47e7916601ec05b41d581ee146c0d081d5116d1f9643b85488fc721842a047e190f61502181c303060a05fa3efc5af0a611f5e42d88c6842f0c0c10b47d598f60af23e9c42d0af91f46389855c8143028445847cf8c2a18623e6cbdb17c50a26142828911a11f261168279087e053456547b98f7222fc29488bc808b22cc05b88e7017500f601e804503111f1e63187c58e8231dc17347c3900e33b2334c669116d016e02b805b03111f06025805903111ee662c82c318b51c5e5298a51018222c427088b28ce3230465f8cc919ca18942f281e30ce210342f387170bc51ede1fc841b11850a26601828918090a166028c03050a1ed628e88ba8f63300c48e8c048b97172c15d467f918a0e2c3d8446d8cfe11b23d8c54706f91ebe6608cc88cf722cc3c384cc8b4f1e1c3b0875a827322d409c88e5026d152e45c825d1276152a227c4e711610d36461835701da0d32225c5a708ce112a175c2eb089d08f611e867b117501560c2805503151eb645b8b1d0a562c9c59e46938bc61cfc3494479834a11e21f3c3e7116d0e2645b84670b760e223d3c6f90dfa06023d0c8c10782080c286451f9686147c58e8b2688df21dc237479f8d7a17440c8436186c223423ccc8bb04a62444128478586b20dc4461818f0ffe1e123cbc73f199918de229819086c70d8c3fa88c28413113431b8180840f081c10488ba8b4b230c2d5893f0b491e5606888b48f2317d422b84b68f1b1b64001818e858f22ec11882c68f0b000c0c8477b91762304102805e8ef3196c2e14777916e067c475819a8eeb20a411240d981b20d5c1924773842200fc058476f97de3034607851d17b6146224dc8b3016e02d403d80490901056e24d84c682af2b7456f815702b6063a25dc4d909751db645d81ff0ab91d9e46083830495044e45a80dd006a044c09843eb918e21e41f546d3838e06422bbc8bd10c21b4a21bc8bd086e15da3b1c8b9092a225c29f435f890e0d7a249c6e10d4607b434c838109251856370861485771a8c37082ba8bc30b142f0441387021a8c37081ed0d32104c67042e78dc20b9a2f5c3810bd50ade34c82b6800f0e0434c81ed000e2fe214bc699052d0fee1c081ed07f62d4a150c699054117e634c85f884370e0410d411b83da0e0408d40fd870203f21ddc1ed0d320e041dd8c4884570e0434c81ed045514860f683810d3214821dcc38103da0ee213dc1ed07021a6413d8c1e89ef07b41c084f68e9b07b41c083fb169909e61c081ed04f108b61c081ed0459098e1c081ed04c507be1c081ed03dd0a7e1c081ed053e2ca2156c00b0559179616285e487230b141c845e9858a17a2202c2c50809178e16285e28c371a8c30d46198d46186215ec6e105790b063708c8105811d063518cb88e7f1a8c65d420b891a12440c041e58eee0792104c209041622f22b3c0f30acd00ae098802b026d129625288b88e7b1a9445f473b918603d40cf473992060df239bc43d168112f645980e7084212f2178c71305e22342394c6590c651c962bb894f0ad51c8e37a86f703010a2e601828b18091c8621688290d7d1c7e59981bb16691c7611a823b02fd1c6e46385b710f61532270ca5309c2294238cca15142e122c458471799ee33e42398cd719bd1c5667586d919d91c4e136826f11a11c46341870b8efe1d6a384c8c50716043c1be4705917209d42a5849d07d91ba62968bf717b22f8a372c2c519ca1b0c31285e90bc60d160f185e7081a19c214ec6750cf20602114c7f506ca230a005c381053a08a456586a7068a002a114c22900151a9e0a68ab48d47231465782ff19610e0653a80a314ed0b161c088c483db22d435181ed1162107416246a391760b1401c81ec8d331a8c45e86990d4e22ea370cc8519060b7e16f88b08ce335ac1304345843603f2053c6711179025e4618345014e025c34546d9901a202c0c8415382a6164236bc4dd09be234a369c8bd0412115c23e4437926a10da231c8b30322108c25e430b88c60c2a368c65d0fd50e1e40d838711811b3e0fe8217842e15ca16fc6cf0ef20b7c45d46cf8eea22f21ebc0350ac905c6459846907ad04ae095857e82a7054c2c9406380c6063a092c55502e215ec09281908d8f11a42aa46c399ee33e41fc8cd519bd1af659985cf166907be51581ee8d732f8c5fb443999d62034676414d95ba053456f4375917e0c3c21c83750caa11840c846b788ca060221cc439117d0d3646180a7122e0d32106c8bd041222a410640ff83ce146c07f46b395ba167c56f46b196122c422e8cb330ba22cd2357c0dd064118ce31985c282d322fc35c8823044615ea0b3c16702d205fa355c6c312a61b12354cadd0b322b7a353cb9904162e6a352c8770796230a351cb9904122e6a345c3530d1516162bd81250aa903fe07f85848d4310b445944f989f2060234fc191061e19443a1469d98a2319a34ccb99040e2e6a0b8c8bf0ca215ec0b886c88d2f0cc40c886510d911a4e6668ce319ed1a3606f818e8d170d44468467396222c9a227c44f09a910d6216843488ab) (q (ReplayFast.packedGroup 6 0x18442a747fd80f6063a3fbcc030cda30123e4c86d11811e3e2da86fc8207040c189473d8e62125a37ec4670b0519be22b866e8dcb2adc05044638f1e153a0d1c0e708c506860d181a08617113418545998c7e11f2182c5990b3e0642068c0d106090f2639e83c90a911346459860f04f501860e68060836f2ccc0db8b34884312ec25e8421126e1342370c8bb05ba217a1c0c0dd070104ae09e812a808712ac20e8130805f00bc02145218a421492351c7f90ffa234a34cc42b0af916e62dc88be8cc310a433046718ffe06422f3c6db032116e632e88bf0f1611a4440805a8a3f230c66a8cdf0fed107e2f3840c87030f1442d831a857707340e4858a852716e442340a18b7202843e441ed852602842dc86fd05761a640f68381083e31ca259c51f0ce1124e28f86e4860f16e405082930dfa124a162c2930b72028437e82c507021a8c370869903da12cc1834413852616e405086fd082514961498524800f16e405086fd000d0fee05085b907f5180e1498602882f0a4c20b411b8142046a1ddc293014216e437e83ba8a4302842dc8520877302842dc83b889ef028427b474d814216e43a64279814216e413c422d814208b20f7c0a103dd10fe2dc843e853f16e4050829e855b16e4156400b8b72002c5828b1a83c7147c0f1440d8a3e1032448c293184522362dc8b00911716e457e48898526309a0a4c1cb029204da443c771083a12da337c7710cdd112e105844a8acb19742d5404380861592014c8c30a261fcc01447d185ba1f42442c035049d00b60bf853b006a00b2269c035013e00b2026c035009902f60e880bd0fcd09ee45984870f16134c231422b8b720a4c050822b0a4a1bbc13d43458a3e17a41a246d9887a2c72030c8b501ae04e4030818a8c930d8c0e086d888f722dc07688b7034a11ec324819a90fb2cfc584850490230d8c1a341b383662342285c50b04991cde06e88108ddf1ec45f7451f917e147c4618d511106354a28fcd510796354a149cc190526306445f86ef18350a4e45e8293183506ee596851e836f06ec0db818e8dcf22f437387610ad516e6579816515e905ae45b8b1f16561cda0b2c16b117216e40b288b690e70f74463486f806e0942436c32311f60c7a435c53b1165219e01b82710f310b1e01b82c688ff319c23f48658f2e338a431c6810d06060242fc039049d193e08c864e82ef11dc0bb48598ec21c9a429c519109b143c15b4039807222d2425c2050ab906362d885ca82ef11e40c78073031905460a881770b4921261028318908f028445a81570e2e1f2217cc2f9076e1002422c91b05a9210e37588be90830f7446245c383021e9c2e140cd81aa033238cc0a1116628ec270822c8d5f11e40d042538142094c45840a1942a285c38c80a111651a4e5898b27100d1a1e216878b0d951a163678bfa89e722f43b8845709e511fe3ea8692880323041c286ae84c71844413854e84a7098c0f784e11479082645e8437041211fa019c6850d0e12da014c40112aa1642013c0290066094a011c0270046094a41ec8c10402088447d8322906f12ac1898039039a04c216ec2d905b90e5e460818f04060e5a41ac8b90bea14fa419c8b90b5e14fa267cc03099e3012418c24d167a2d42417cc0306c230122d3c5a70a99034e069831a90570abc02b82b4903f22f422b881e849b1bf412642b78dfa0ada134c6fd04d117de37e85f683e31bf40f8422b8dfa08aa290c6fd0a4109ee37e827a904323041e080dd0632248418d481f917a218423e45a7928e1522244c4890b4d145624487650eb5013604f804d0ac9095e28a8256903b22e42a1839c903723141798819870a0df20c2c8c710c21bac2a9416781ba07240b380710309205e46388970df61532409c8c101b60d5c19046b19682147c29586b090230f040c2436386c608a40c742ff85fe2312406cc030dc63012403c43d16791d1e1148746871b1a0c21586be870f0e341c388ba900b230c2c989610b81200e21286e30d811fee66a832f19ad1fde6798cf508e633042e9478599d633b440087848713075c1c4478d8a2e0eb2188c31111791d1e1b1878c8c6f119426643118c6e0c42041c8b90b6e020a39dc8bd0e8e1cea3f7c059033906a60d481a311a1111622f84448fd322dc0d280ed0eed13a646387030a99138e27184e908351bf65af81cd16b903f637e80fd0f822b4a07ec0fd15d51f0656e8adf120e2b2a3c2cceb0f0a33b23afc4910cc1159e1018318860b057c1828566856724240c14083917218242a3825c80db01b404182b2811f023c04482b28427084c2b94499893212740c04583889a135202dc8bf0aaa256c2c1403d831e11e403987c100b600f404d474191760b6c102803086ef22fc37f83768e7f197445f47038e0622fa39dc63d086d0b7616e88d082e322cc3c581708e53062c474818c8c3701cc0c745f3917a0acc47482b48bdb17cc2f68b33166a2cac58f890d163918663af86f10eb50f7e1f2827507be231a30ac6150c350b06160861a852f0b0430c424d849a0a5a37ec0fd15d9186e39f861a85cf1cfc66742a385ce317c63c42a185421a641518bec8da70a845f446cf85422f9a173c2e70e810af663e82bc8917028424588b2879722fc44283cb116d07360e688b48943028425088b285d702cc175424184820a34367435f9172) (ReplayFast.packedGroup 6 0x211e29d80ee8c4b1dc4312462b916e023423c862a8daf1b5c2c7410d963e04321b6c36d19d51d0e3c584610e85205e459807d119d0ffe458877107fd1b6646082f30902100222fc53711e104fe5ec813e833f117c26a415782ae22d2079c8b702fe0234079819e8a2b22d40e680dd0261142e0b285af031110fe4638877102d0d5e32e878b0d7d0a3e14784e8868b0e14462431d99ae0d14461424d84a617ac56988d5097210fc4238b090772093436c850a81b7036c1ab831c88db231c42d88fc818b11b428a40c38186031434548fd8bbe14c2479c8c7066a23ca47dc6a5117d23e646385310a92059435242e585ca065a47bc77f10c61d6a315c0790cd10516087862b0289149e02985268b13145c2c4441990c2106247ac8c70b5e218447348f390ee1322066c15f019923c60bf808d01991f8646385b70fc1122643184888343073c0d048ef8a760b523f1c8c70b5e1f8a40cc10f103511be46386eb08dd06e60878818836b06e40da818e91db33fc2f147c38f8633aa043c08708f113362178053099923ae07a819691d30cd43bc46938d2633aa31cc7a90c71239e2a089650a610dae59e8268850b0f8c46240c794a62944063836a83670a140d9436b8e2e0dac39048878d9e221a30ec8b1092218721a4c349118913ce4ad84f28b8b30443014283909a14ac14144c18a3a2f6a09cc147027103fe45b88c30a3603fc08fc4c1023e171209fcbef0a3a217a08fc11f027d17462e8871f05d12396451822a8b231644188463b861e167411145918c7610da1c0c85b0701054e1058834827f16440a9813f03211a8651e822a8cf71a8433d4293916628f414948d9870a03741e08324903f1dc440f427784ee098221dc897087522763dc85ca8aff167c2bf469786621a5a390c89d14a510d63c584348c6f19743c587208933183c2a1865f093218da3afc42b0ebd039e07280e68877127c21d42bd98c60af22bec60f0af922be3698bfa8d57319415e4697884a1b122c3c3310d2e109435541e78c12151421381e689f3197c27c445388a6161a149cb1d116e2c245658ab71456094c25c829311611896229874b0e4d034608880d085270a4c2828624911b197c0c0842b0c12079a2b2c8c310ee1592433c8c30a36219a445c8b90b5e17d43b147ad8a26170235ec65f02690a065ed88bb119622446018c05050214622cbc7ad113d16562ca859711a518764588771081e1872312c84d0d7a1c7c3128a5314a214240638005036d0d7e2fa835e911307bc25c488797f621fe60886a28c2f01f40354171916610b430b81708bc3332c66f8cf90bc60e4413b8261115217846798cf507f232fc2e9487d97b21e3a433c8c311021974402484796122c4428188d88f43314c633415995ba056456f478f87861474465428396120ee442686d9021909f60d4828304f91d361e2843680bb007403d805c8e8f1ddc0cd807f07a9198607880e3062106f6246878e83672ccc59a81bd0365189655b88b5109a04342e882e985d22b722fbcceb0e8e33b2259cadd060a2b7a1a2c2e70966338c1fc8cf70c4a0d120b3c013001a059a242c679090a1982150c5f7054107c60f882a08bf317dc2fc46fd83e217e213bc1e304ed180e44486028d77222461f46a3911230f207ec0fd111909a65ab82688cdf2ba44454043808622c20b4c82d0d7605a22ccc599117916d637686fc8823219c45d4149829222d21f9c88711610e1e1c588bb070e0e1420883f285d702641754525803a00643d042f98cde22f217ac2f91181090617a8240804f009c43e447f98a211fa0a5c14b0a010f9e45b85b508ce18241f3436d8d4633b2024c049018e084215bc5190a4a30ea026c23b009903be03880ee821b1d3415b404d821a01321b5c36d06d6063a3fcc5fd0be2102a3c8c8af19d51a4e3fc8cec8ca721fc4234421967a142a05ec0bd1165009e32986928047008c01380b4820b0414084427d84fa11e21fdcc451899039e45980e7084109361fd824c8c3b1e4445844638c3a118a2c3c74b0b0d238e21f85028afb109c2be440d8bc61032448cc0f11212386304854a91bf074434546538ca62cf2299ca53018e2942206c3910bc2078c2998277081a098246ec8c1064623dc18e489d94a2032444e46538a562c7a287c50f056d14066758ced08360dcc1b885008b57230c3f886530b55233e0ee80b0900f201c45b46db85ce338a140c6db05020adc451850f9156143a149ca2b156e233c21f800505252036354828a8bcf300c602880d0bcd040e08184b68edf22443d8876e91b72fdc46548d990fa10f459e41db916e073c0ed48d796aa09a21b1cceb06c633b223dc7e908f52356573888a919f28ac4588ab7116a10fc05086a90a112336135876c85d30ba456f48cb981a224213ec27d035123264848198915f226c6764189830e23d40c448ad887e2c4a3e9c60f0fa522ae21f8504915314cc206485390a61492453cc0d112230e22ccc85b0b3122962fa88328f3f06dc002879e91472b7456f815703820c1243ecb1310f9044e45a81c902252286002850890fb2c743d68b2710f9227e5a8824c868b178c1a2489d8196234212ac25511751f4645d822f0fa109562ae88e504a9226e1b88373031d1926675864919d922662e58cca90db16c442fc5190a490e061c088c08fbf231c43087de908f)))) (q (q (ReplayFast.packedGroup 6 0x1b963a5874284cf10bc13383c68893230c3c684488d2b1b9428243b185fe0f2c1d881ea8d1b17c42fe88d28bff2464346438d8cba20a41c643558d2a31621a5c8c3042a0d541a545fb8bf617fc3778bfa904b197448344b984a612e2403c4690f5b1e2c26b437d918a0e2c1be479f900e227a184cceb08e60c24460457390860f2211bc2370ae510fe3cd843e8ea3151c40d88b487c70f84462425d87c60f8412e443b8cee10ea37ac119103506660eb86090331193641e84788c63193431885c285732cac5a0409b817e0ae404d46c98a661e7a33dcbef0a3a236a0d1c0e3034507962fe888f03c9068e07281a2893322cc3c1860f0c6e19ec21686830d02119424c83790301101e20388c688ef22ec23b838b058e23340c7410182021b222d5c8c30f3616aa352c8c70b7a10fa1bfc60f01cd0d6e1ad88b284ab07fc12a41a5834a0dfa34ac75118b50c8e46180590a2620141914633878a0edc47344c78e02131a1dac3c5076a247a2edc73707820374039802b08e1161619a8406808720dc02188ba87e70fcc098448383020a743af445d91760e2c118841087af0bcc29a431185fe1e6c22e41fb918207ec241423f823208fc1eb41179166127c3c3811683d303e407180f1078a0edc1e0831103d2231a2aac78b0cba16142aa833108ca0a74483405990021eb201fc03f00b206622b0c45b00061a32037c06f118d092646386f508d901de46386eb08d900be124802e80df177c42e891e80d701bc03b806a88e311c42b044a380aa1b62215c491091a177a170c2e105ae21121d7c3c5075e15420cdc07f08d2066a1d9c29d0c65099645f86a50aa90266341877f07661bec04c875b07c62312052c01b0515026641483b3013222ec3418265118a08e42ed865d0efe10ac052838b11690996462854507c222e20cbc8c9032d029645d86bf0d960294139891081f7059407d424384ca090a203c8770fca251c2a643b3894622e41f088c484cb099c13280b08133026446283e1117103ee1d9854c8133128c04c8407112e1bec25187110d0619743bf869501f620a43654099815a026432f45619182063c24085608f27138c1b6400f8022003c217842d10d60f5a1bcc42d10520de20dfc1cd037e0f92004c825001118663c3861889871bdc261473f91820e14238462b917608e43a040098f26002201cc039117518a645d823f0c51061e1e081868143028445a40db9182204c48980da87970f2c4618883117d04761db811d118d159e03f8905117d01a607e821b156d01862fa806080cb01a403244f98ace2302009c0130c5502ae05584f88b2322f43b885908be70b8c0fa873f078d013e02788b284f317cc45d402784f2009a40fc8e11171093612688c48d2f039434b479d819e23a224cc4991165054e0a988b88a3f147c46241b9837223123bcc79d0ef120661cd881881b7036c46041a1834222da3afc5450ebd0d7e1af88b888a7114c45e4653903e22f22f0c8270ca510362f0840c8cc303e433043a786920e9a48fc8c70aa2257c29841eb83d6231a09ac543026923f647e88c4819b0bf406646398dea18e20dec6ed03791a363468c58923b22ec16d86288fcb1f944634441815a038446388770881220600c801502ad006e00f801b02ad212645b808d0d5d097e1e2886104be22f4490884880870c4c0e6804280c70c8403181368cab1cdc13f803c8c8f190c0c886550b49092e46080dd0495111e45d80370c8d067e223819e84970e3c125487d90fa22ea39cc3830e711b1e45f88810d8d191e13886469233071c22d46e58dca22d2473c8e7118d0bb6176857a921f22f4102845891bb23041e088dc920322e42d7815291bb23040fe848291370d64487434f8a6e15ca027c2e3009d0d2e461834f12020d2a16fc4bb05bd158610188dc828f06940a385608acf226c2b3818e81d7069407542b381ba0f0415987368307069c0c1491785e6063c240820311b11a3662d87b90d19240e1f088b880c3018448149158b5e21742a840638056018a3dec7bd0da1244601c82508be722f40ff876d0117022c2f9468b91820bcc34583ce830f01cc0c3418380e6060a487c0a3079d1e661c5879891df0b8c477406583fa0194040490d8942125416a484b9096231a357c6af116d242e46388970df6212e3f089630e351ebe2d7885d0aa5163e45f877f10ee197437d8584892722ec1c1884a863b34cc18e82e708de1ebc249430d80e6062216fc109061a163c03a82df055d242645c848710691d5608a854711711d463a8875511a51de631a8778920f20a434341ed8776172c0f68529186120164618829100904d62de813483ef07dc1094027804e227a482c77f07e90a1e63287c484ff0734038864f005509f60d281a704fa09fc143818e858f22ec1c58015002e0b1a1a1c3430eed112619a8181074a1122481c641031d23fe074814491fb0e84118870891e3151c1be40d391820e1406988c083730e840dc439d9172197c1ce418b8396062a126c3a10499147e1cd870889f3145c27c448391820374241440d99aa332c66f851f19f2103230cc6770c311ac6588816b165a1ac2433c0f70a36065a3b9c8c31052219a126c1b91169013e459817f0a76013c3b9402784a617ac56988d516260a7c013824c91c3197c47043bd877a100236ac6d50d89233e1f183dd0991) (q (ReplayFast.packedGroup 6 0x1b044ac86c4808f011c0a2493b870a22d21b0c3610925234e32f84a4910f2f6445d8bef0a3a221a366cbe30cf5192e366864b0d89204646e845e8d771b4c40886ba89db294c2768a5090131f0c40488d292732fbc052851d0a4124de5f788af125924d65f28bf70edd24ce26085209263039442f41ab966a06ac599492f803e007426740e581c603942f34017802a005c267406f918e1c04037492d90fe130448a46198bbe1862495c8c507360bcc3ce492997b221f41e186ba924f148461d48eb89ee23aa250c30f0941249646388770309248e43086eb0e4d23ee1ee88fb0eb123fe01a85368f5f231c3cd83d30f5d146628c8c3891f716bc46348eb963e23ec45b4759850a0f842c64651847e05fa316c8ff031d0e26459853b071205fa22fc09d08bd128632885a2846b125411a4419917a1bac20c4235912e23aa0e2c4a1038a162a05dc2350c5900fe45988b700f600fc05d43138eb20c4a374c8af0dd124565f1877491f722b448a47a7878614623bac83d119119de46283030a3d14f619a853c8c531e9c33b40d3918222ec102862901a51d96463879b0ee910ee45b847911f5017645b801500b90e963b283a5087518d633a86348f331e6445d4921892e1134398872691d71bec33b40a58a0a21345ed88bb10be02941154889916e077447547db918212043e044f389e61f6a287c8b7163e10f428744eb91123322271c4e30f6e13ac1b649198c1e28f2374c87f0dd21a8a48acb27122710f44184045916622dc03d80449223081412c47bb83d61eec2d2434b91860e641a5481390260e5a20cc4191179055e38b8156908b211458486b08fdf2f8c40c40458fde0112483c4b9115621345f7885f0b9e08aa363c8bf0f161b1a33bc7650ced24165f283c2913f227c45f43f190f20fc23bcc8c310f21de2474c50511561c5c174421382fe0b2c10946358c6a175a3fec8b70ffa1aba3aac755116916663b8859891c722d41c2802a91c322d4087838b0c812026675880919d916ce45c88430b66207a3dac8c707a6212a267c4cf0f691c6e46386ff0e35180e2e288110c05236e243860f0cca22d2466c08f156d0c360d3830c89e72b2c27948c990fe1a8c408c6ef17ed099623c86af00fe0992069c17f0a6e034a39cc2f3073208c439c47db956e13fa12bc54304ad19360d384810c991f263ed88108f83230417987c88ce323041c280dd0f920c6417f82f3078a1f94461456b916a0e1428a44b7839a12da20ec2ff0f3615aa01cc41d007117061f088c484a7230c2e080590ce1023e12988d50cde1f0425c406d811e01b41a3489f8efe0402448c7030fca22fa446c84d02ae22aa435c8e31062201421e886a91131f142b08c628c770f4c3f2440787a6101a2cac8ab0d4e14122bec7490b2a18ea293c5450af9133629384cc835b17ac0b5419d83a206b403d819c910723143cd83dd118d016e45f878b00b51a6632f8698891f123c2c1486b963a22aa0a2c39b028921a645b8b1f087a2c9c1b541ef83de235433787c1111113ce4358ad30cde2adc44442f9917a18fc43484f305f11d0e156874283e3140c2f585ed02d607c22edc5db1169046e435811a8d47304c35146bb98261aea301cc130c051b4e60886ba8bf71b4c2fd483d8da62ff2367c6cf0bf520663678bfc84d32cfc1344805967e227a034c069162918c60348b16801701a400540fd81fa2c522f5c0fd162d140e07e800a8143028428145058142141227fc0a11625094e12984fe8b0b094c2f541ef83de13fa2aac555117d019e318818080cb019c032412d85fe04b211dc585118d003e11d800e876703841d9425f84be2302009c015002502ae07080aa87730ee445c42118f5608423cec83d11891de640288c287af0f5c46246f58dea231221fc43f118d06960d288b68eeb245446346ed919a22ea02cc0591185092606782488d2f1dd4461444581c61a5a077c6ed0889027604e80ee8ebf02b43ce45a78b4e231a133c34904cd0c2e37b830a805f027c01740fb85fe03ea0dfc4a1037d1c2e40c88c48df319e43af467d8cfa1be43bc46778cee1c2a1fac3f5117d1d0e2f6874283e3235c0f847438e8607c2435c1ef0bd5211e45b8b1f087a0ae2422c8b7163a14ac15c481787a61c6a1a5c8c305e60d2a176c8bf0cba0bb21dbc3c5076e07aa1bcc54306f10ee62a184a486f3183c1bc410d8772043209fc13f117503be14880ee8a470f84142854a871322cc1718522825b0bcc0968232850704d428b821101461b441198844825b04b42b242118a2e1dd2092c0b507120842080c10102490436141810c8a4722cc029881688271c5c29985230a110c1e209830719e921161ac8320908720a44464619918e1bac43d81ea893f127c44b86188f3b03841e9879c907b0e1408785348d7f22cc213860f06b5040608086be8b3f2b7456f88810b3e19223b7c76f11950f5e1cd83d6906f151c29a48058a36201228cc8cb11221bbc28c47d7917a1bac2bb45bb918e1c04425430b8b760c2a3d7c8770f5d116645e807108b10a5614882950fae22f2123c247108e189a3f1c23d048a18da2e7ca5314a21c5c227882e8357173c0d588b68f5b231c37587e28f1b08040c7456b8372230227ac42d0f590b961e5887b05c90e0645e84f50ad6081c1c0474b87c222e21cec8b907da0e723a1c6b111ad) (ReplayFast.packedGroup 6 0x17dc38f83ba8cb32adc28246559132184a2f6cccb0c25176e17485d18a1e217a052c22b0d52029222ccbef17ee19ec14044459596111400d8906888b2fbc565885f101a241a1bdc53309da17fa173ccf708e613aa0bbc61302470b9c3374113849e00c409140a182262adc0504123824605da16bcbef126608aa0e4c1c91189072e2f7862308e6335a0e4c3e1117103fe2848504805700ac43988c4805703fc45884590b7e16f401588b5118a230445e820505b6047c007c8c1078218bc461882904960b6c11c88dd0c9e14dc0698035001e0a7424189110cb21b52015c459116222ec0158235117d00ae45880ff08b216fc2de88bb0906000414e88c518622c2451588cd1622161407e86b10b6e21a45ec841f05421e5c20b8b1f164e22dc21e894d02ca330446088bd18de0f7445a80dd070a0f640e488c319aa20a432c844507c22d2441883db0ba20bf41bd8cff0c6233ac67683690a020c2440087ff06de00ac0e588d105ae047c0bf802f09a222fa2e8c8c311820e1406e88bd07820c6c103875f117d07264608385116210f445e8a2b05e61cfc292851b116628ec27084870c1e174445e88c107820bcc200838517b22c2455b8505084217b446082f3070a072408a85da8bdb09d441b8cff065e0f9a2e8c38501ba0f040e686548a370f6c04d445988b22312278c5e5189a1f3c2f487d50bde0e4413b82610bc633dc2f68cc90f8e0a1c39c85fe88b30f8445c4323918621dc32e8829025a0c8a1f3ccc11182230c66b83f90c61059e461865911860cd4067c8c31052033a089c9130ba103fe07f88c507ba231a07fc8c509e222f446083c1116222d4125862f022622e407f88bd118222d41258113117223741e0862f040a0b6c08f80d3040622fa089c8b507060f0408981670a6d06ce465876f0366213208fc8bd0522116207fc8c310520bfc1c188b710f2182428d80cf01fe047c32c87550cbe0f9c0d788ff026518a644f85130da113c646284f107ba231a278c8c5116218a445a889d117613c445e88bf04070f8414286f907ba230c46e88c101ba0e141e0821110ee10d41e988b30a9a027417f87a90c9e0c6c10582030a7e07343fd489d916213c444e48d387b6026a44ec8bd050a23041e082f3070a149406e83db013622cc243860f11b612c43fdc18300c5026e1ec88c1070a149406888dd01ba0f0404e864f02fe00bc36c847900f601cc0c181cb01361a2a278c3e11171066603d819888a313c42284629918a22ec458889d11721be445a8629117e0eb645b88c30a3620a41d6462991820e146188a2b0b0a2c2407e88cd0d622d2446b88b7116233fc45c8609117614745f78bd9083e17e43008417117a0f046608b1115960bcc1fc8401156e12e42e8828507ba152c3aa87fb1172150c37c8c6f0c5222fa3fdc6310ff614d22bfc533036d0f9e212857e875b0f9c1d6489d87c22312318cc310a05174658e8b27116e20c42e8886a8ba7231c43d85d2830b231c43d818486bb230c66b835d0d6d05ae318816a8ba71bac2a04405850e332466f8cf9058a09dc130840519e6174c44e83628b4f231c43d83d30b4d22a620b8502912322bc446464d8c1a232c3e7861f18720e443d0864c8a072fbc62288bf17c624dc5fb85e50a061f3c61c861f11960e4400b80e504ee17fc23f464d84ee1f54326486d852e1ada310c3910c410c1e43682a283c70c1c0f14595909a21f20abc8ab02ae16523e6c6d30f9a1aea446c5c50c061f3628e87cc831b2f6462288bf17de14140f6884d110204fc2ff818c8e7324c42d844eb99ae230c67b8cf919d633b421c8cdf06ca13aa15fcc31117a1f1c1438c5918b61ee42d882bf111a04fa338c2971872187c6268391057a19c2379cc450a051b1e30687a1052e1ce235bc61f0de519be1c8866e8c43188413b46a78cba1b1a08dc1ef0d4e046a314c4950c510ff63c586b707f91936432864c902f30e428147c98d3a1ce223fc47f04c11f1666485ec8f2f2fbc30084c10d9d140e2f28c4d0f9e140c39cc61f0faa1bce1c8867190ca19be13b864d99ee18862f182608547318c15145d38ba633d2173c2e70c41184e1738ce48bdf1e5c31045ed8f2e33922f4cc5318d1179662886128a07314463444d58a0617ba20fc5030bd9002e00585ec855b0ab42f643919a661792162cd330bd10986699841e843701d426a41e3858a01a410d8ad3097219bc58881bb11ae1a1443f8c5118ce1f543cb8ce3164e20c45f18bf7119630e46268c630f8a332466f8cf9080a22a400585ed0bf21b3c20b86050f9e188c1c8826103c635aa130c28504c1176e2ed88c08c770f2c3e445ad8c9a230217ac2f50ce1166646988b88a7b14f4463457d902e231a27fc7450af9101e31d88c687e3101c46343b39122231a175c5ad05d5097e2cc88bc819f0fc446140b3819e0eca009c85d04bd00360068012815702cc055429f89fe0a7a05dc28d0175123e379848e832f065c45b419d833a22da38ec7391189028627f80a0842308444614249815a0922374c6e9126d13fe04784fe84271c7410944238c16121c211411b82362352488c38f12211b3645d8bd90d990f1e3c583c6927b231c43d87ac8a9f20b42a7479380f21aba3b2c2110905139614283dd0ec9108e21184db100d0bae24682ea84ab22ec16d825489c71e4c27284e28d8b))) (q (ReplayFast.packedGroup 6 0x27445a8ab70716034403284b9197e0afc61c8c4d0bd20a5c1b080cb0d061a0467f83ed043e335c4328623072209dc13085e319ee33e46758ced0872167c66f82290516143c6648561060d032e45f86fb0efe08d444b84950eb61da43ae8cff019600042eb817f040e2212065c0cb0c22181c40485ef072209dc13085e319ee219466b843f01320fb2065c8bf19fe1bec3bf8495112e1d6c3ae876906f6032c2df85f10cbe09d2065c8bf0df61dfc06585ef072209dc13085e319ee219466b88290f360cdc32e8877081618a21bdccff0df61dfc24a88970eb61d743b48763043e17c466b80cb0d6d0d865f78b09057a1aac62c8c5b0f7216c43ab882f0bb5032e3e1880907a2153a064ca5314a20dec06480cb0d3a1f541ae428f916a0bcc10280dd11c6120446c42878392006c01588bf07ba242a11bc1c9003622c445d8235117d07b637c8897074a16f440e401b839200ac5848a2b119a2c442c280fd0d62107c458801b118611cc3cd882919aa31bc61888bd117e1dcc1088565005222dc58f88690fe21fd421e8b2705421e5c2688417013a072c45d8bdb04720b6c1ee83e1169220c41428cff0a0632fc1e08383040a18ac3df83b3080e09e44158195031e14dc45a80d70649072e46188290f3600a42b287f10cba084437c863507a60fb43b2820b033e06441988425082a1b041f087890efa1fe429f888f0806102c071c59b0885036634e87d5058216c42e58c4d0f8e072a00dcab7188a30c45158585161203f446683e116921d0c35888d70f2e105c458802b03920a141ee88bf01e222dc21e8b11163e2c9c41889370bca006c5ed88bd01c60b6c48d8c6f17de2b2c25c82bf187231342f487d505820a1c06c8c5918b61ee43ab87530bee20bc2598cff0396048c0f686db0c2610b43c58cd7199220a432e8cbf06c21b0206ccc3118de0f845a480e3117e311400d8bdb116200ac0e4828507ba03c45658a2b097222dc21e8b09119a2c4458f8b2710620afc61c8c4d050e161407e86b111ae24dc2f487430f2e105c2f287d505820f6c1ec88bd17de036451e84870c1e22d41dd8cff080a16c411b828f0b3e0ba409181a700e6184c285840d19910a3e287885f1806005c072882f04fa192403984f1081a142a11bc4870c1e0eec1f088b5050a0f740788b4917de2c2432c853f051e1e8c37f85f10bfa143c48f854d10be213c43a87f681b32b2c51584b9116200ac0e480f1116e10f458f8b4918622c2467f81cb0b9616c445a81e3088901961c588bd05b60f04179891d040a0b2c0bf882b01b2019411b443197de2f6c4668b11164e20c45f18bf71596232c14085cf09ed07b651588b1116628f41bd81ec881b0f0465f43bb88c2136427a428797de2c243e3828718b2316c3dc85b10eae1d4c41784b30ba10afe5f78bdb17c62fdc45b843d163e2c2414088b481e316dc42586ff057d006e62288bf186228ac2c28b0901fa23341f08b490e861ac446b8797082e0f740e4828518de00ac5f78b11159622c428e86f90c6a33fc1f68659116a2adc4598a3d09720afc45b8b1f03c610f45938831126e24d42f28c39189a17a43ea82c10776006c62c8c5b0f721d5c2fb81230db6184c66b8cc90f36087c65f891f0e020f4c3e586bc803700ac0e4828507ba33fc6378c311456161458480fd119a1ac41f08b4911ae22c445f86350df20fb415f88b7087a2c4458f8b27106224dc5f78acb156e12e445a8659147a078c07189351872311462685e90faa1d0c3cb84170bca0b0428e88b30776072c45e843101e2070407c85090b9616c429088810036167c48b840d024510c662288bf18de00ac6188bef16122b2c51588b1080a16c414785210e2e13b42fb81230db6335c414879b10ee190c10f84310da1103665f87c48397332c309812307f211cc65f8cd703961032147c8bd05b6167c174812300e61b6c3098cd719921e6c43b8cbf051e243a202c5cb1996184c09183f908e617dc65f8cd7002a072c20243bb988a22fc5658a2b11621f1c1438c5918b61ee41bd85b10eae0ba429042bf8b76207a10fc79b043d078e45b843d163e2c2451588b10a1e21340c6c6a90a0a23a407c850881c730c432a88b7087a0f845a48b09145623345888b1f164e20c43668c39039200ac45d8cff11621be41ee828518de2b2c45f8c450c6a31341f688b5156e12e432c82bf116628f46188a2b0b0a2c2407e88cd0d62235c4438b11164e20c43668c39188a31342f487430f2e105c2f287d5058222fc45d851d17b200ac5f78acb11620eec07880e301f2116c284818d1996184c09183f908e6167c65f81e287772b2c51584b91862161458480fd119a1ac446b888716222c9c41886cd187231342f487430f2e105c2f287d5058222ec28e8bd900562fbc45888e9109a04fc2d883bb0f720dec17485f703da17b232cc3e1050a121c30785990eb2119426384ad09e9078e66b81e28bdb17b409143bb8b0a2c2407e88cd0d62235c4438b11164e20c43668c39189a17a43a18797082e17943ea82c10776172c38b8ccb0bee05da32ac1c9005622ec45886f907ba0a1430485b70a46150c3da88be8777161458480fd119a1ac446b88870d3a1d0c3cb84170c0a1f541608acb117614745ec8bef0cb20eec4268cd7027e11cc2d8865502450eee58486db0c46103409185cb0b3e) (q (ReplayFast.packedGroup 6 0xa1406e88c30f5218cc105840106361d642588093011215ac47183a700c60ea40c1820f00820834008803a812305440c6801b1162040c42d87a50f46082c45f86eb050a150411b8bef161228ac4668b110b0a03f43588869163e2c9c45b843d1162006c0c688c507c22d2441888af083e0a843cb888d117e14a4565815102061e8c3d28945050a2adc25c860f147a078c5f284590f9a1834303820b0b1617f430886eb10b6150443887f707960f6448d879b11860f6c0eb82ff19fe0e2c622869d057631bc11a87610efe0b3416882c905a61d6c5ed886310be06bc2268497187601fc3988c4d032e02dc0128727057a03b410387b3058215741278cbf03e6024401a80f306ba02f404042bb803622fc2948bef161228ac4668b110b0a03f43588869163e2c9c45b843d1162063446283e1169220c44578acb02a2040c3d187a5128a0a1455b84b90c1e28f40f18be508b21f3467f841f05421e5c446879b0c0e082c2c585fd0c221bac42d854110e21fdc622869d0c1a335c3ea82c1066e006c45f852917de2c2451588cd1622161407e86b110d22c7c59388b7087a22c40c688c507c22d2441888af1596054408187a30f4a25141428ab70972183c51e81e317ca11643e68cff083e0a843cb888d04161bac42d8541188a1a7430687d505820aec3d9831d0f8e313461c8c3b185e032c1598bdb00ea1dc4241873d0e4d0cde65f88650c460e4413b82610bc633dc2758ceb19da10e42cf8c4d10161424493423791761dc431f89210905040e5f78b0914562334588858501fa1ac44348b1f164e22dc21e88b10036063446283e1169220c4457841f05421e5c4468cff1182330411b88bb0d9a1f3408183db013630bc61c88bf0a5208d430687a118de0a5c3ea8285063a1f1c6228c4c82072fbc5848a2b119a2c442c280fd0d6221a458f8b27116e10f4458801b031a23141f08b49106222bc11b86cd0f9a22ec3b886f9198223043038611083e0a843cb888d02a233fc4618cd50f561ea419a820b089a22fc294823501de31bc19b88b10836040c2fe8222866f0a1410185d90d8d08de0a888bf066e2fbc5848a2b119a2c442c280fd0d6221a458f8b27116e10f4458801b031a23141f08b49106222bc20f82a10f2e22340a882ff049630bc49b88bf0a5218344608cc10c1e28f467f8acb112e08d45ed8431156e31140658c3909721a7462685b1052e0d8411b433798de0a14114cbef161228ac4668b110b0a03f43588869163e2c9c45b843d0036063446283e1169220c4457841f05421e5c44682ff049630bc49b85290c1a33043e788c10c1e28f467f8acb156e12e40f1893518721e843ea831d0f8e31146264151918a0f7411488c51162006c0c6815102fb216c1428523049205f42984151916a28ac2c28b0901fa2334358841f162221a41508797116e054446288b1003606341ed809b185e105c58f8b27087a0f845a48831126e22fc294860d11820fe46608cff15960a14467887719ae2adc25c8307988a1a7414b861f072209dc13085e319ee21943ea82bd18de313411a82bf18710a1e46082f310ee0cbc1db840082fb1bdc32f41518036230c45f8877119e2312082c8c30cba20a4458842d090e1e2c37286c102a213ec0be84bb03221a340824229918a0f7400d822910b622fc142891e84530a141144263927230ea114c8c507ba230400d818d118a08a41fc88b707b622fc2948c451982183c51e86070c2228ac2c28b0901fa2334358841f162221a41508797163e2c9c21e8cff17de2b2c264891f10ee21c442b8cd70fee098c1f088c484c72d2441888af111a22d455b8605013612e461781e310fe2f9434e84590ce108a645f88c310ee233a111c69309c60db4111876b045108de151831c84531b743be8568844b20841558736801f0274007421f8b7a16fc31c848283db1134263415b889a056a0eac6f1091106360c688c48393171c2f487d5117e14a430687c7039105de664817683931f3c18e418d87c222e20c3c4ed0d91045e51e88b311820bcc5f78b09145622c449a8117021a2fdc276817b17c6071c06d8bdb078a05720bdc8c107061c5c299878d0fb5045e5f7811682bb0c3c2c840a597b62fbc56580a4822f24d446585cf021904060d3818680cb230417983c1097213dc55a87170a660e14409401b918a006c1ee88c68037006c462402b890e183c1dd4029945622c40c688aa8037072401588b1003608dc1438065005222fa065cacb145612e445b843d163e2c2410f402991861e6c4148495117a08d43bf86fb0aca0894014823909320e3432e887705b6159c0658829116e05740ea817b000622d4401847907161db2065c89704c620a42c7817b0202109434086c507da13ec3fc876280cb22fc0e483e3019622cc216801b0c1e045c458849519fe126466b8237112e22f43c382db047230c45658a2b1476138427b8b49050e22dc21e8b09119a2c4458f8b27106207b415f8c39116a034425e802b0e2a2f6c2c280fd0d6221a449b841f05421e5c20b83dd045222f4102811f00c908a665f8c450bca31342f4836110d9087e0f18444819708dc0e4801b112e22f445888bf0df60b6c11a8bdb18622c2451588cd1622161407e86b1050e21a445b843d163e2c9c1f18b49106224dc20f82a10f2e105c62285e5047200ac5f78acb07ba) (ReplayFast.packedGroup 6 0x213449a87cd118a33fc4608cc105e60fe41258c2f18720a1445888b3156e2d243c583d508ca1bac2948bef145623345888b2709c228ec34a8421115e161407e86b1083e0a843cb888d090e02a45f788cd16222c9c51d8695084222bc2c280fd0d62107c1508797111a22cc24c843500a902a666b86c7013731bc3b08711010203841ce405d916a003c45988bf031a22c400d8bef161228ac4668b110b0a03f43588869116e10f458f8b2709c228ec34a8421115e107c1508797111a0a1446188b31162121c24c8c6f0c1e039c1dd841b086a33542948a3b19fe23142378cc107c22fbc51588cd16222c9c45884e10d2a10845ed8be317ee2b2c27b8b4905022adc3e680a518761b1a02ac0a518de0722008c7890bc1003e00783dd1189003e0c680111162003c02e80551169017645d80d9117d01565f78a2b161222c400d818d118a2c7c45b843d0022024400788bf01b22f6c5f18bf7129a16fc2de86eb010231bc2948055119a2c442c280fd0d6221a4457841f05421e5c4468cff07c2026c3e6860d188a1a743ea82c10112313461c8c3b185e2adc458801b031a0b6c46283d9116e02741f08b4901a20e2c00880d917b625342df85bd0dd602041ed823910b605945f78acb145612e40658a3d090e183c1dd805d0ae60ec43d185df0cbe1c140ca81cd02fe0b2c0fb81f90176044c19f853480bb059445b8b090fd203b442f850f05d2069c02e8073015202bc285829b05a903b60b288b71806133c13e819d00e60a241df850a81372d245f78acb1456026c14040d98b7a16fc05bc635090502262378cd70a521f1c18e86db197e188c275862080ab003c00d818d00222534461846f117d003e5f78b0914562334588858501fa1ac443488b1003606344628b1f116e10f40088091115e107c1508797111a16f42df894d19fe2304660800f11761b3437c821f0f9a1c8c4618cd707f222fc294808118de1b1c61c8c2f0a3622d2007c8b514562c24458801b031a231458f88b7087a004404888cd1622161407e86b110d216f42df800f185e24dc1f08b49129a015441f88bf010231bc460808907f214a441c8cc117de22bc20f82a10f2e223467f8acb156e08a425c80b319ae1b1c61c8935057e143c35986a902b902ce41487dd0f521a6419a4091919a2c44593883107c22d22044c8b51162006c0c680111186087c66a894d0b7e16f402a883f117e02046378529198228ac2c28b0901fa2334358841f162221a41508797163e2c9c45b843d19fe231456583e1001e2d246178831082e24dc059818d002216fc02a88c30f52197c45f865d1052335441d8ceb19da01643ec80890fa628f202ac8b51162006c0c680110b7e16f445f86eb0126230402a83f9129a0204637852917de2c2451588cd1622161407e86b110d22c7c59388b7087a23141f08b49106222bc20f82a10f2e22341ed83d9198233fc565800f185e24dc0488cd701671b1c61c82bf013712e455b40938906195c0594091918a230417986eb070608e40b288b71052087c43b865d050e0edc1be81fb0802193c1a9835906a20ccc19c807d0fd6219c3bb81d10b5a09f416e886e80ab006c0c68011129a22fc37588c319aa1a5c41488770fca144c2b2885100aa28f445a80899162006c0c68011043e2f6c4a685bf0b7a22fc375808118de14a45f78b0914562334588858501fa1ac44348b1f164e22dc21e88c507c22d2441888af083e0a843cb888d07b60f6466088c119fe2b2c0078431185e1f3461c860d0f421b1c3e787d519d60da418e83730ffe0dc406387c70516228c27b85d10b8d020624a876111ed015605c8104802323141ee88b502a222c400d818d0022216c3d287a3041601545658a2b1162006c0c688b7118a0f84048815100221e943d1820b156e12e43cd88c301a2216c5f78b09119a2c442c280fd0d6221a458f8b27087a2d2441888af083e0a843cb888d05fe33fc11c838b117e14a437582850a4619643ac866509621504478865f147a17c42fe887110ea0d240d7844d092e03bc0f187310e6a1ccc49a8c450f9a181434e80810f36230c42d80dd0f6610dc1e08183051d020665f829701120b6c01d8c6f046a1d8416682d105a62164103863d0aba093c3368803007200d43628191095605fc217856d038e0204060812481132b2c51588b1185e1cec12f86e7187212cc5ed8c6f120e036202ac8bb0df21dc431f84830e46113424b8727117e1cc414285408077335c51588b10faa2194311839104ee09842f18cf709d633ac67684390b3e3134405850904c500460488bef161228ac4668b110b0a03f43588869163e2c9c45b843d1162006c0c688c507c22d2441888af083e0a843cb888d02a20bfc67f88c119820e1445f85290dd6004400d88bf0dd614a446288c11162063406e8cc101222fbc5848a2b119a2c442c280fd0d6221a458f8b27116e10f41f08b49106222bc20f82a10f2e22340a882ff19fe2b2c1258c2f126e183414285230a8e150c2a28ab7097201044618cd707f20c1a008c8bb0d9a08d43e68c6f00220f6c04d83f9185e30e4142891b0a461b1c478803b19ad0106460838505fe1ea43198335041607ec18d81af096208043318063006a023402a403b91820cbc31984008023063445888bb0df2006c46285230a861c8c17f891b11820e14478854707b6))))) (q (q (q (ReplayFast.packedGroup 6 0xa1446288b5022e2c2451588cd162222c40898125163e2c9c55b8acb09720284618858501fa1ac45a488d7001e20a410883d3027a24543ba8bd917ca04ac48c81e2827b045c4618cd501f222e414288c507ba22d455b88b10226049446088bd19fe04f410883d310ee19744148059001e30c45158585161203f446686b11692235c3a18b11163e2c9c56580a10bf6105c21e8cc10de6059c67687ff06e2142445184d102a20274070860f17b21a820bbc7ab0d4904f66188a2b0b0a2c2407e88cd0d6203e45a488d70e8622d408b88b9050a230c4628b111162044c0928b1f164e2adc56584b9014217ec20b8877118222f41e0838501ba0f7466a8401063208145ec8be3122a04f461c878f1052084409681e307a6155451e41679862330446086f319da20041b985610c1a1f3c0ae413d998233ac67f86f2824b16dc3048522822728ac46088bd186222d407c88b9050a230c46283dd022e161458480fd119a1ac45a488d70e862c444588543128a0f4c0898b1f164e02842fd8417024a08d4637412581f22d245158585161203f446686b111ae230c45c8285118a22d45658ab70972045c5888b1f164e02840928cff128a150c61883dd19aa3304460800f116204f46758ced06e620043ff83710ac2228c306850f0f9e2f940a8815d187221f4414812a827b03e445c8cff128a2b2c5158ab70972230c43b88c1117a0f0461888b5050a23141ee8cd50b0a2c2407e88cd0d622d2446b8cc1001e22c409286f3187220a432e812b17b22f8c3c781e30a1e28f456f86b3090e0eec2ac82530279057666088c10f42171c0acc7d50f8e219466486230d8618820a8c8b10a122adc45a80f911720a1446188c5022e10f45a4800f16122b2c515882902562f641158a3d090e0eec25d833109ea2094232829c827b08cc200412b918621dc45e88c10496081416d82ff025a0bd408f84a901c209ea092cc31117a230458489150eea2f645f2824b0a1e20a4119855915bd044e1e985b707d6044c246821b09620aca08bc0f911720a14460800f116222dc2db8609118a152c45a8755048a043407c88b9050a22dc2db88b1118a0f74304854b0a8a150c46183ab117e044e1e9846707d504361cc881a820b0e4413b8c4508fd040e11288c081f30f8446240ef99aa230c66088c118b2316c3dc85290eae1e14618881681830b6c08f4049818201240c740ed839a0e1406e81650b6e1cdc39488b704fe11e2070c8dd0c9e230412584d30a6d036e45e81c701b60c3c3a640c1916603043f3405780ae0bc206cc8c1035e16fc327811d03f50176515805d116100a65658a2b116a2adc25c8028806f00dc48840cb8c1a1f1c3e78176815f23041e0862e814b0ce419e8320801f003c46383dd118900a655b8028814310f441883e1169101764598a3b09c21a5201dcbef11ae1a14496887f106206ac145401b87ba2312007c8c507ba22c40c6800f00ba22ec45f801b037a02a443d86eb0df216dc30488c501422304179803b085a121c21184690f160eec34f8511116a17241c2812b027a0d2441b8218807722c40c6800f00ba22ec45f801b037a02a437c80a111820fe4660823518de05c4294851d17de28ac2c28b0901fa2334358841f17b217e43008cff118a2c4456580af0cbe22d455b86390972335c1f08b4911ae00ec34286cd0b8a1f340528054815f22c4462818d001e18242db852281531be446181670ec9029661c8c3b185e04fc28d829280bb063400785b7118a22c400d88bf0dd621ec05283dd00b90296304842d090e108c234878b0776201c34f84df0a22172409585cd104620b4346875880bb003c45f887b116205c400d818d037a1bac29485b70c1233fc4628bef161228ac4668b110b0a03f43588acb147a0f8414283d907b6148c4678b4901e2150440f88b5156e151c2a1854505fe0cd43a188d7118233041e28167071612e429a80810496335c3cb80dd07f2100401d8349072631bc617822106a6031c457888d126e015461c811715be0564451855b051203e402e40a190b6186204dc2490b3101765f78acb145622c449a88cb021a2fdc2598be317b60a743258482807728f443580a114a6294438b844f05d1003e00783dd1189003e0c6800f1166183c4588487085a006c01d88bb0df222fc375835b0f16137426f83d508ca017442d80d908da177c447855307a21cd441183c680bb00ec45d800f116622fc21a8cd711620634243860f0776039c00d8529093e31bc5f78b0914562334588858501fa1ac443488b7087a2c7c59384e114761a5421088af0d9a1f3420f82a10f2e223467f88c5118233043db8055187604fc42683e11691015614286c6807722d414288b1003606341f1800f116622fc3c583d508ca1bac243809b117e006c02a846f17de2c2451588cd1622161407e86b110d222dc21e8b1f164e22c400788b309c228ec34a8421115e107c1508797111a14a40c6805d07c62d2442689350f9a183455b88c50716121c30783bb01ce33fc56580a9185e311434e87d50582022401d8c4d197e30ec17980dd040a0f0416b80a5064a1aa4259863f06620d6425040a9803614a461c87a10faa0b040448c45189901565f78b0914562334588858501fa1ac443488b7087a2c7c59388b1001e22cc2708a3b0d2a1084457801b117e063402e83e31692) (q (ReplayFast.packedGroup 6 0x1a5442683c31196161407e86b1083e17e446b86cf107a180c29483f9050a0f74660887f0c1a30e43d0829701aa001c45d88c10706008c17988b100ba003c118839911e2049445b8ab7198228ac2c28b0901fa2334358841f17b617e41f08b4911ae1b3c21e8b11163e2c9c4188be3107a180c02085290a5a21fc3068a3d11661bac1ed83d900ae02e434a884d0786232c61c87a1052e0fe414283dd159621dc67f8c45189a0af418e80cb054631bc2d882c90ec208ac02f877f0d661aa422a40d599ae187c6228c4d057a219467b82c504ee098467f85e28173230417983830e2e13b4299817b0fb6081c06d405791820bcc45d8383046222cc1e082050ece090416d809d09261dec3e080d504da237c0274041800e22ec007823100ba23041c1802305e60f8445988b1117a0f0410280b90ece1f0445b80d506a20d4c1ed83d904821d0404e87d10a1a07440274023917e003c00388bb0a5a0f845a488b100ba230c07c813d116e10f45848a2b119a2c4458f8b271062161407e86b111ae2f6c5f1883d01c230bc43f841f0bf21b3c30188b305c60f641ed85290dd621dc66a828511820e0c11883dd147a330467f804105fe0bec17e80fb0fca14ec42b802301f2017414286eb11860f7402082ff10ee13242de85bf010222c2011cc6f105204b434b856501ee004402b8695109a0f0c4658c390d8e33ac1b4830906e20dbc1b987d1004607443fe405794a6294428484ef08a1010667f8a2b0b0a2c2407e88cd0d62107c0038bdb0bf20f845a488d70d9e22c402e88c301f204f445b843d16222c7c593883117c620f43018529001e22ec29680e1185e21fc30683d907b6335414283dd147a22cc66088c11596015c458805d118603e409e88b70dd621dc14283dd000e22ec460800f05a6084404c8567010216fc26488b501ba036402081d70485015e63787cf116a2adc25c81e30786232c61c86c702ba33ac676836906e21ffc06388e4809733ac676836f06d203740b288bb070608c408184470a5e1e44285818b0096015a081c2d905ba06a40c5405f918207040f48453040e017a070c00f00ba03e445888c3027a22dc00388bb1166027407088b481f3003c00388bb07c222c402e88bd017222dc459809d01c222d205cc28507ba16dc304854b116a15142a1824b05fe15f202ec3e11171001e462800707ba231a003c05d000e230417988c480bb22fc02e88c4814b0adc379405d80ba14a4460800707f2045c5158585161203f446686b101f22d2446b874311720a14660800f16222b2c45883dd073222d41c28ab7097220dc0928b1f164e02842fd80a519ae311405c8487092a22cc51e8c6f11a6078c6178be5082e1dd4302869d0f9e1f5430f886519ee0b1413b826119fe178a05cc8c1001e03e445a88b9050a001c02e88b107320e1441b86eb02a2183c25283df02ca16fc2de81cd0bfa17c4081842d0126120c41d8839029e05a405c8113086d05460528cd71182001c1fc8cc1001e045c622805d0a5228ac2c28b0901fa233435880f91692235c3a188b5162222e414283dd15962adc25c88b107320e1441b8125163e2c9c05085fb1166234c61784170c0a28f40f18be50eea1a7414b861f046a31bc3ea886519ee0b1413b826119fe178a089c4ff0b01029645880f911720a1402e83dd014a1244246821f11e5029643b80f9116a003c45c800700ba22c4375821f073223041c28837024a03741ee82850a4618cc26481d7064202943d487ab0666065c03f85830905029e46080dd09450176462805d117a001c08b80f911720a14460800f11620d2c1cc824504821d4405384870c1e129445a80ed07bd029e08b8007117a22cc46988b480bb22f400380f91172230400788b1118a0e6402e824504821d4405384870c1e22d41ef83850a4a03b2053c117000e231445e88b311a622d202ec007001e03e445c8285118a0e6446088b100ba121c3f187510949017600388c5117a045c459851b1169001e45f800718de22c407c82351171001e00388be80b301744264007822603e445c8285118623141ee88b110ee001c17f821f0991001e07c88b11172230c089821f02a230bc5158585161203f446686b101f22d2446b8743022e10f458888b11172230c14288c5022604f458f8b27106217ec20b86eb0a5221dc3b888c1116a0e1406e83d907b60f7466a8cc11596047446788e708020c6c3d487ab19fe215c42882070416114c29f85f1156e12e40c18a3d0052078c414865d0eca016424b844d0702029c3a2872d09da1acc2f08be504461a34003877500aa07840d98c38830707b42cc415182a222fa09bc1cd026d054607c88b11172230c14288c5022621dc1ee815105fe087c264403784e200da0b3c4b707e5054646083c1022603e445c82851186231445a838501ba045c458831b05560acc0e68211043e18e4105853e827b0f7414285b7024a06f42a288f28227044c45f412b806a1c4c12c411381f222e445886f9186203e409e88b5022e03e445c8285118a2c2451588cd162222c40898125163e2c9c55b8acb0972028445e88dd16922304007821107a605444618829117a230410282db0256047c30780e1116505465ec8be30f1e078c2878a3d15ba2b7c243860f0776129418283df000a03b209ecc39027a31bc4588235117104f607c88b91186) (ReplayFast.packedGroup 6 0x23141f088b8818322f410280c080ab2314003801f116a230411c870b117e001c459801f116a013406588c300be01544608537035e18e43b288b08197032c45f40c79182031c1de8720819722d400f80071166013402f8055118618e414288b110ee1d94054c8c101ba06bc2df81bd023a22dc0fd864480b716fc380854c80872c2445b8b1f087a010a02ac74b1189007e45a8007003e24ac460404f8a0a165461c404382ae213200fc8c500aa010c458801f118622ec31c804f117e1e2c32e836708ca1d9202ac3dd118d013e1f088b8808721cc00f8043009e22c445d88bf046a31bc6228c3117b228ac2c28b09008203f400384e11476046c35885f9162233fc1ee88b5029a0f845a488d70d9e105c55b871910d62f8c48a8285016621f40b8850e809f170445c4043918a015402788c7003e230c45d8007118222c43a5848700b61c0c45f878b0cba21dc2bd83f500fe119426284cb01521dc445a80dd021e0e14021870d03d60bfc3d588290f3a0a741d083568153001c46388c310ee197445b88c1019a077445e83c105960654090802f066a22d406e8385050a13a40b28101034a13e42d2405b91621d2c45d804f118e22fc46188770cba007c054863900b611943b240a999fe22c4003874b1176013c46388bf046a31bc4618877188a015445b88c1019a2f6451585851612010407e88470bf210f458f801f117a30c412388b5156e0f8402b808f16920a140ca8b1111ae2c9c3678831082e2f8c48a80b30cf606e4108882907a604b42aa40838d4e22fa02ac8c5009e231c3a5801f1162230c45d88bf0d4e1c04054404f87ba231200fc8c5003e0f74463401f918a22fc1ee88bb1186007c31c82850e9622c40278491091a014a027c8b10e9622ec00f88c30c721d9445888b3000e1d2c45d823518de007c29488c310ee0f745158585161201045ec804f116a0f845a486fd01fa2adc04786b111ae1b3c08788c1050a0d140a680dd019a1dc451e8cd5198206bc2df85b5089a189c08e84c9163e33fc17f841d00961e74200831b17de0f6c1ec8be30d9a22bc1ca80c70c061f34116860d0a1e1f3c09f8c3b02ba015461780cb055612dc159405790222302029c3ed11e5013e45f88bb0e96007c45888b7037a02a200fc8bd116a0a14618874b117628ac2c28b0901fa22c400f805307c22d2445f823518de0f7467f8ab7011e1ac446b8887009e2c7c2db820280a722fc618801f156e015c443874b163a0a1445d88b1046a31bc1ee83e1169233fc027cc3100961b3445d851d17de2f6451585851612010400380830bf2180420b8c450165007e45e88b511ba001c08788c111860d1406e83c11166014c1d08245083a034c0ee80cd013a117c027802f0c5a22fc00f865d10ee13e42d240d3916e22fc45a8007048a230c20e865d019d032e01c84150296157a041ca3d116628ac2c28b0901fa22c435882b90106046c0d588a0818b099445b40b9916e1e4c0c740959456023c55b4037918222f411782db006e0e3c1e080dd040a0c6446283a100be0f640288035047e2444167826f04da09ac41582b50c5a02540ef40b3998217943e78cd5118203bc61c869d189a0562053c7830df60312041c585161203f435882b90afe046a02bcb09147a07bc5888b1d164e22dc515858501fa1ac445988b106d609a40c3850480972c2451e81ef16222c9c4598a2b009620c44028005036e14cc282404b83de2c4451588b1164e20c440281ab01fd008e45e88c1123a017a00dccc10c1a1f3c66a88c311821b1c0ae89310a01001e462800707ba231a003c8b1004602e445c8487001e001c45d804b17b628ac2c28b09008203f446686b10bf22d2446b86cf116a02bc617841711820a141178083116e006c5888b1f164e10f44188915118222e42438285116a02bc45e822f0c1e0fe42168cc1118a33fc17983990cfe22fc25283df0a5205942de85bf039a18340708c6f0f9e015c45a80af117a1bac460838f01ba21dc17b80b3025e0edc053405799ae015a05cc00f000e012c45d871d1181012e4628cff117e22c40078007004602e445b8b0914562334588858501fa1ac44348bdb008217e436780db087a2c7c5938b4910620f641ed88b9116a0a1446180cb00362f8c41e860315962adc25c837919aa22ec2968cc111821bac29488770f16012c4618877117623041c780dd105208141e082db0496237418c832301a60bfc254809d09a1012e617891501c231bc07c865d10ee1bac372878b116a22e4243860f105210b4676841b09b6068c26b82e308ca0354113852700961f641db40f98d8e30e446583c30a1e1aa4359837481c307542df815a81b70f8446240b9918622ec05c83e11189036637587e48107020c08688c481ab21dc37588f3066a0edc02540cb9176230411788bd123a017c46240b9918222d41c788b9090e0a1423580830b6e14544628227006a0f7402f830b0a79017e46088bd040a0b6c125811f0a6d0176637852d0da618343e7861f0209008e01188c480af31143e4404181fa107a011c8bf000e22ec007823100ba23041c1802305e60e6447888b107b60f6409288b700ae30bc0078007117614b45ed83e1169222c402e823111820e0c01182f3073223c409288b7087a2c2451588cd16222c7c593883117c628f445980410dd60f6c1ec80570172))) (q (ReplayFast.packedGroup 6 0x11630488c70b5e0f842a585430a8a24042d382ff0f520fbc41b40259162035404a801f00be22ec08b81110ee222d414288bf118e230406e838510c20b8c45b82450b5e17d437587ad123e23d41e582ff11860e643a883e107b600941af81c50a9615dc0eb831f008a0f6424d80c30901044614288bf1162017c46380d5012a007c45b8117117a22d401288c307c216bc41a8491091a0cd410883f08093231c43085af11e61eb448f834b07960bfc1a68048804b23041c2824505c60f842d785f507320bcc12087510e7e0d7c14281c50a96075c40d86f50222193c165861711de0a940124117812a22c406a88b3003e017c46384870bea16bc3078758822b231c14283e104922402089c855102a0792086c0e9008d025602f80d5117e025445888c7050a0f84078410383621eba04ac8bf00be035404a88b101a7231c42e85af050a0f8448f842b1069025645f80d500be22ec458809511860a14084409598de2f6458f8a2b156e023c5848b11164e22dc21e88b502060f845a4883117c616140d68869107a17ac20f85f90d9e180c62280d30d9a1f342f2805f118e22ec06a800f125632fc3e78cff07b622fc45883d9012a0a14084409599ae0a1408080ff019228f404a40d397b22c7c5158ab7011e2c245888b27116e10f408183e1169220c45f18585035a21a441e85eb083e17e43678603188a22fc63780d500be22ec142810d01aa22c402f88b5117e31145158ab7011e16140d68b09162221a40818b1f164e22dc21e83e1169220c45ec8be3107a17ac20f85f90d9e180c1428399048a034463788c7117602740698c3110b618fc29486eb0c4a03e43028cd719fe041465f87cf02261a743ea88650c460e4413b82610bc633dc2fb830d05360a9c15480d911dd034e06a88b100be22fc14288bb021231bc5ec8b1f14562adc0478b0916222c9c45b843d116a040c1f08b4910622f8c2c281ad10d220f42f5841f0bf21b3c3018c45122a17940688245073202740828cbf0f9e33fc458805f01aa22fc1ec828507b6231c45d8cd701a630e43c7884d019214140808a3c821b22f46178529022633fc302869d0faa0b040448c4d18721e3c086884c8227017c45d8bd9163e28ac55b808f16122c4459388b7087a0f845a4883117c616140d68869107a0354494884d021b231c375885b050a2c7c45886f90c6a04041f68a3d08da1504014848d092e0f2c03f88888213231c3cd887700b61be431a8829016e0fb409a85170f7a247a064cc45019222fa082c2410dea05fa081c8bf01aa017c46388bb116222cc080c6f90c6a0fb432c40eb81ba03ac080891681ff311445f8c6f19fe24ac65f80d281f3231c43b879b10b61bac0f540ef8d9a30e462288bf050a034a06dc9630a810366146821681ab23141f088b881a73134067c05300ae1f3c3ea88650c460b9c3104017925e005c1448055077e1ca40c480d70c35033662687d50f8e0b0436d8285024501965158acb00ca01aa065ccd719820f9c29486c6816721fc326407980f2063a054c6350df2095c1e9844b090502565158c3b027e213455b8504810f22f43b8841880fb04543aa854a80d728ac46688b109e622b45298a510e2e139c1744025916601f40358025072d017e1ee88c480af0fec2f44053988a1792023c0d7028d00ee0c482b1010e0aba01bc89308c5006e34686d6800f001c42088c6800f001c460801b125622d2011c8191191006e01b8bdb14561614584804101fa00ec42385f9116e10f458f802319aa230c00d801f000e330446088b1118a33fc4208383047222d406e80cb021e121c00483e11692025446b8b110d9e2c9c4188be3107a180c3208149050a0f6c45f8c450f161bac29480530c0a0bb463787490e8a1f3c0238c2f122a02cc34e87d510ca188c1c8827704c2178c67b8ceb19da1a4c1b4850106de1a3407284db119604245fb86e117de0c24126404784961c3c023405382ee0382021c8b10ec2010c0ea404785fe0362021c8b11172121c2df84c30b1900ee00d80230b72230a011c8c5003e00dc11c80231169006e460801b00760bcc462403b918622fc43b8007003e00dc4598053116a006c02386eb11820bfc02f828501f62f6c51585851612010407e8ab7011e1ac42fc8b1110d21b3c58f8b27116e0774622804d1162231467f884105f60bf429b83e100ae016c264838900fa2d2461785bd17de06940258417010200ec5f18c6f17ee010c059405f918622fc32e801b05fe033a023c04d00be231200dc8bf116a2304003892b0035005600a8046803700dc5ed8a2b0b0a2c2402080fd156e023c35885f91622230c43b88b5003e092c45e85290dd6001c45988b100a6013461788c1050a053451e88c519fe1e7447e8841019a02a44708395073e2fbc5a483d9018e235c11686cf10d6105c5f1891517ee006c461813d1161006e28780431872006c63781770101010e51e88cb0ede24bc2e7822d008503361f088c480ab005c0da828880a71d2c4624037803e230445a838f01ba0a144588055000e231449588410472043c46180cb090e00dc3b88639117e1e2c32e88770dd614e4176846500a610a42428679081e19ac38482ff01b2132438685d502cd00de45880551182001c00f88b50196121c49588c3118a043c142805f006a15ac1f0846b116e22fc01b84348197) (q (ReplayFast.packedGroup 6 0x40c43b88c103860a1445a83451066123419a83f1076a0a0a010c0a90032058c46288c3117e22c402580191176231c03180211169018e45e82f9010e1dc446084150fae0bcc45a80dd070e05d418d402180fa22ec01188b10df222fc463823518de231446180a9009617d428e8bef003205945ec8a2b0b0a070c142891b01a62d24419890900de230424688b3147a24ac1c28065119a17ac20f81bb0dfa235c30086850b8a008433a829d103e197c08885230196075c61884570dd6218406e87ad0fbe0f3c1e5812705de05d40b088dd01e6193c37a802f065a066436c40219176008c03e8019038622c445f88c71186231402580d302ca0a1448486f900de17d4419848b12360f6405488c511820e1445988c302ea05bc0b9816102be237420085250c9e05fc40d813100c60d24196832b065200840e0807b0b0e07d405880b5017a02fc04b406f918e0bcc180806f118103265a48111019502a605483dd118902a645b88bf1162012c00c81651176231c06488c5116222ec45b88c7004622fc03e804b0152230437c83ad0c1205c411a8c6f0a5628ac2c28b1d09aa17d428e8bef003205945ec81c3050a04943ac891b1692242449e8543116a2adc246870b0dfa28f461883d3011e019430083eb0bd621142cb841711ae032a064c8bd05f21dc40c288c1118a1f5c17f893b02ea05cc18d409589fa04d203ec8b907c22312011c8b500460f744624023812a22fc29488bb0096032430e88b10bea00640b28bd91456161446388610dd60a140e1893d00ee247c47a8b49116e2c7c4608cc105fe230c66b892b07f2231467f88cd070a0e644458909106605ac0f88c450a6a31bc4598a3d0916123446b811900fa0b8c36781d70092294c2798b270f3e2f8c41e86030c0a1f3c30f839104ee09842f18cf710ca1f5434e8023185e090404640c991720f844624095918a0f74463804b0032059445d88b1117e0f8445c85f5050a20cc2468491019222d404a88b107c222e446382451182030c09288bd003222dc12083990dea0232064c8c3066a11043b24095809622c404a80d3117d02561f088b88097012c45f404f945622c44598a3b09c21412025c007012a012c02788b712160f74462404f916222ec02580950032058c11a88c68097012c1ee88c48097036c04a80071162231c025828501e1012e45d8007012a22c40258cd7050a0422025c019116e057c0b088c50c4e0254027800f1162001c46388bb0396036c45a870b197e2f645a48a2b0b0a2c2407e884711ae2fbc34280410dfa1b3c28e85c50df233fc58f8c6f02ca0a140808077156e30c4025888701dd013e4588095000e013c45d82850211013e00c8095000e0594458804f117622f437c828500ed013e00c88b702be0584462862711860e6445a8105197e0254072828519ae33fc5158585161201045ec80db16921bf407e884711ae1b3c21e8b1f118e31bc0038165117622c437c8101147a2adc0258be3107a180c03b8c31122a03546378a2b0b0a2c240208bd90dfa03f442388d70d9e2f8c41e8603122a014c3e788c5116e0f6c21e8b1f14561614584804117b21bf43678be3107a180c46283d919ae230c67f8c6f000e22c448a80ff0192013a06acacb005221343c78c390de6033c6758ced0b3e10e42e38365082608aa03bc8c70ee21bac42d863f00ee0354246892081cb22c445988c7117602544628101000d036e00c81c30129035646380db0a9902563a588c480bf19241b180e50e3e214a00cc0191189011611a88c680670f14186402587c22d2200cc8b101aa006402f88c7117608d445f401f918e22f431c88b108ae21843b886f90b5e17d432e89250dd61eac19a847d0e4a082c00f82eb00661a3c39683f6803f22c431c83ff09050066142801901aa017c45888bb012a007c45a88bf008a231c43b87ad117a1974460838510521be42d782f307c220d4246833507e2145c01280aa808b231c37c85af04220fc43d483e102a5009644d87ea803322fc45d80250a3a2fbc5158585003223342f5841f17b20f845a486fd0c0222c406a8095003e017c46385af106a12344848a3d07b20f6c46088b5070a230c1798acb008a31bc08d852b127a049440f88bd18622adc41b867500ca105c1a483930376235c06588310a4a031c08b829e823722ec012851d17de28ac2c28019119a17ac20f8bd907c22d2437e86011162035404a801f00be231c2d78909147a0f641ed88c111860fe466b8acb008a3304637816b11ae1a142e2811b1176009428e8bef1456161400c88cd0bd6107c5ec83e116921bf4300816b11ae1a142e288b101aa025400f805f118e16bc4848a3d118222d446183f919ae01146608c6f02222f8c36680cb0d7630c402985290f9e187c67f839104ee09842f18cf710ca1f54622869c823722f4617877110c2115c29486eb110e19840b6860d096633fc3e780c911d6140a08bcadf1146156c32540cb8d9a30e45ec8bef0d0a2f8c36686bb1182230c1fc8cff0195044658f8065164e1e7a00cc0d5117622c437c805f118e025400f85af117e006445a8111021e23041c283d6822308441f887a907c2054a00cc0951182230c49588b4802b006400a4045916222cc04a801f01aa17d4307848711f5009614280951182017c06a801f004a22d41c288b1008a22fa061c3990ea1) (ReplayFast.packedGroup 6 0x150c66b802700ae0a5c30f839104ee09842f18cf710ca0af46228c4c804f30e40218c30804b01bc0248a2b0b0a2c2407e8847119a2c4443488c7117e00bc45b8b1f164e02845f2883d00820a842fd8603116200641c58239000e335c0138c311192014c622869d052e187c1c8827704c2178c67b8865057a313461c801d0cb1006e02488c7117e00bc00c8239071622c400381010821003646188b51256006402488c7117e00bc003806f11c222c4461803f116e22d408780d1005a22cc243860f01ce19242ff83e11456161458480fd108e009446b843d163e2adc0478b11164e20c451d871903c62f9441e87430bf6180c1c580f504720b6c66b8033005e150c45f88c70a8a0f4c67f8571001a183c4588487197e01245158585161203f40378847116e001c45a802511ae2adc0478743087a2c7c5888b27106217ec00c8239021e0e2c18883d911c2230c07a83db07320b6c66b8a3b0e32039c0f1864917ca20f4301804702ca0fb400e86bb007a31bc3798c391862216c2a483c910ea21c421d81db0035011e0248a2b0b0a2c2407e806f108e22dc46388bf005e001c45a802511ae10f458f8ab7011e2c445938831147622c438c81e317ca20f43a185fb0c06183c2b8848706b6230c00c83e30472043c1c5831101a2238401f82db19ae163403d8027095a05fc61884c700a208fc464865f05a6007461c80fe80670034023827502ca16fc2de81cd0096043c4638311116e03d437d8045007a1bb42178479028a00cc47c404b894e31bc0258cbf118e06541f6801d188a1aec302869d0f9e1f5430f886519ee0b1413b826119fe178a025c17f017209ac05b8254808f183c12e402d813a00b201ec0450f0612fc376807f0d5d0036017860f1162121c65f80491456161458480fd00de211c45b88c7117e001c45a802511ae2adc0478743087a2c7c5888b27106217ec00c8239021e0e2c18888c301a20f6447080f507b60e6401f852d05b6335c0ee81d3039e04ec51d871901ce04cc0f185ff0c9200d45f2808d02fe0b2c41e860300f616f4006806f116e0064461803f117e00bc45a838b021e04ec0998035011a22c424380f5073220dc2b8803d008e0c9c035403d809228ac2c28b0901fa01bc42388b7118e22fc0178007116a009446b843d163e2adc0478b11164e20c40ee8a3b11621c640f18be5107a1d0c2fd86030032230c068803f0716043c09d8133006a05fc0d7865f003a1aec0298cff05b6238411c8311090e074c03d85bd011a183c07386490bfe03d466b8c450d3a0a5c30f839104ee09842f18cf710ca1f54637806305a6064c283400d84ea073409b84a70096043c4638311116e1bec02286ed08ee00f400683c50791012e637807d0096216c2a483c910ea21c400d8064809701c445b88c301ea00ec0258179079219a4036807880fb231c3758cff07a630c405983c3090a2f6a03dc1af123e026c025406f8092001c01788bf118e22c41f080f0803b1e9c31a8bda8037216c45884871186006400e826b042a07fc37683470c760964089863f0ee2087401c855703b2203c00d406b8f1611ea031c019071622dc11c82db11620b4c05386ed08f2018c0c74065916e063c186800d05520efc095817e80c7066c00684cd0ca1012e1e28295007701c40b0803a8093231445a88bf118e019445e8285005e22c41f08cff0b5e242451e8b4900de230403d8c6f11860fe46608063163e1eb46178cd7145616144958acb119a05ac0f888d7009201f45ed8ab7097201ac593879f009501f645e88611162115c37580190ca61c9434886890e561cbc1fb404987c22d2451588c3117e231c03288bd0dd60a1401788b100de230449588cd00c605ac46b858503e233fc4528491091a122c2d78909147a22cc00c823900f631bc1fc8cc1163e22dc22b8529185e17d466b80c305c6148c62281d70092294c2798b270f3e17ec20b86050f9e187c1c8827704c2178c67b88650faa1a7448a8bdb0ca61dc434d84b480f7231c2fa85af0ec60f84462406f918e22f437582850fbe16bc3d281151189019645a80191162231401788bf01a602bc4614063918e21842d485d280971e5c454403f83f20362017c8b907c22312013c60f118e0a1446d831102f9008e253818e80430c0c1be401f97de224200cc01907ba231200cc02100fa0a1400c81c3003e22fc458804b0bea22ec46386f9012a20cc1e9848d0475008601083dd1189008646188b1117622fc03e82850032070c054804b0bea059446382350df222d446280d310662424037891b07b60f64460848b11660e14010877108ae1eb406e893d079605d40b084010636081c3eb81fd0532248c327808d05c21cac397881b005e1a2c133832d08e2074401f40219176008c28e8bef00fa00640e18b4917b228ac2c2804b003e22d445888bf050a231c462891b01a6230446181650e1623342f5841f0dfa18045658909147a22cc1ec83db0df201bc354823518de22f46188065082e00840dd812511ae1d4455b80cb0726031c01340219176008c28e8bef17b2007c0d58a2b0b0a2c7c26a88cd02d617e4300841700fa22d44618065164e0dac45888bf118e08d463780c8803f22ec00c804b004601f445f802100c6007c0b180a880c7231400c80a902c60084414807d117622c437c88bf009617d400c8165118e)))) (q (q (ReplayFast.packedGroup 6 0x231c38385bf0a99010e43f86a30dde010a003c007002722c402e88bf118a003400c805f118e21dc032806311820e0c14283e11172123424885af066a0fc42a88013014602aa032c8c507c2003445f805f118e22c402e88b9091a124419a828504220fc2031c8c500c6003445f805f118e21dc27288c480c70f8445c405f87ba231202ec8c500ba0f8445c405d80ba231c45885f5118a0a141f0883280bb0f74462405b917e22c4459848706fd015645f86470019014e37486ef10fd011644a804480a30a1413b404f8f0610b4414865d10c61b2a010c8c504620e64010404b821a063a024c2050a6e2362023c865006501163c085e08087130435c4041920a1462006c00d07ba231201ec8a70982146201dc47904fa21ba019ccf711d900be5f2883c805b33fc1c840298b8a1792013c4170bc9009601d88bc803f07fc109401d87fa22fa00dc05b118d005e14283ae801b0a1445a8049000e231c00d87a50f460bfc00c88c50472003445e885b117e00bc3758017116222cc243860f0e76230c1f1851f0306003c2df83ed0cbe1afc21383df097604a425786b50ccd006e45a802f118e0124003800d117a216c45f86eb0a6216fc2de8cff1456161458480fd0fc2211c0208017147622c44668b1110d20a8458f8b27116e10f439d8529185e335c1f18b4910622adc2fd8719082e078c5f287750c1a13440408093087231bc5ed87a7187231143d080cc802f22d40248a2b0b0a2c2407e88c7000e003445e885b117e00bc37587e1108e0104461801907c62d2446b82a1118a0e2c11c88b7087a2c7c61788b1002e0bfc3d187a50a3e082c466800f16220c445938547106217ec20b801d001a30bc0248a2b0b0a2c2407e88c7000e22f442d88bf005e1bac3f08847118600641f18b4911ae010415088b7087a2c7c4628239002e0bfc28f88cd16222c9c41885fb082e2b2c3d288b10e7616fc04080b718de2f6c5f18915003630e43d3884d003e28f4014401d8a82129451e8029109a2f943ba801d0df201da00ecbdb0f4e30e400d8c6f0ec2020424787110e62082200dc8bd0a52183467f87a10faa18540448c451899005e0248a2b0b0a2c2407e88c7000e003445e885b117e00bc37587e1108e230c00c83e31692235c46288b7087a2c7c458873b185e14c42a481650b7a16fc040809317b6005c565809117c6245400d8c390f4e213400f8a3d0039007e5a48a2b116200ac55b84b30972143a00ecb090051006e45f800d117a14a461780491456161458480fd118e001c42d802f0dd61f84423804107c62d2446b82a117b61b3c20b860d18de33fc3d087d50c2a02246228c4c802f231411c80f503ba01341728676801b231400c8049118608e4006800f00de22dc45a8017013a007200bc0491456161458480fd00de211c00c88bf005e001c006800f116a0f845a488d717de22dc21e8b1f156e023c5888b27106222bc3a18797003e230c068810f029a0f641c588e101ea0e6c11c82db19ae231c45888b30e32121c307878b0056143c07383d50e2a2f9449a807f08ca1aec01282cb004e01c40b0847501d6068465f8017118601bc45b8049001a003c45a801911c2231c45f802f000e0f8406888b31162121c3c583d508ca0b6c11c839b0716043c012802702c203ac65f807f01ea068403882cb08ea2d2421e8b1f161228ac55b808f16222c9c418814d0e32143c5f2858501fa211c46b8bef115e24d435d860f01ce00ac38a804f0e861e5c00f83d919ae20dc2a2854319fe02dc1e983db05a62f6c63786f3003630ec42d885f076224bc02a8746802f12940df85bd016e2f6c67f83db05a6005c63780a4804f08e433b4025916622c43c583d508ca01fc24388b5116e03d400c8195006a04cc09d802511661e2c1ea807f032e0f2c23288370a86197c05b83d30cae021407d80c4804b12940b285bd0d5e02dc042401d809a19da00dcbef186230e431880cf00be171a006c8b500de22dc00c88c3007e0344006809d004d0036459806f009228ac2c28b0901fa211c00688cd162221a402082a11596231c46188bf005e22dc55b84b9163e2c9c05085fb0c1e22c42438019071600fc11c82db000e335c51d80e7003600742ff8649005a16fc2de83e1169209d40f18be5107a180c019860f090e09d446385bd01ce19242ff804517b61bb43d380ed0d7632fc62280530d3a0a5c30f8025189a0af44328cf7058a09dc1308cff0bc500ce6378033069603b2019ccbf00660124003802f117e231c05b88b080672f6c3d386bb188a014c34e87cf0faa187c4328cf7058a09dc1308cff0bc500b600d802f0c1e22c4243825c804f193c016402598720384618401d8092231c45f802f116200641c58239000e104400e85bf0b7a02da00ec01b005e183c458848704b9006e45f88b1005e121c30780e7147601bc0248a2b0b0a2c2407e8847001a2334588886900820a8456588c7118622dc55b84b9163e2c9c05085fb003208e40038cd70186151467f83e3197e2d240f18be5107a180c00d85ff0c9200941f6801d00ba01bc0248a2b0b0a2c2407e8847001a233458888691596231c46188bf005e22dc55b84b9163e2c9c0508a3b00320f8c5a481e317ca20f402082a10bf6180c003854519fe08e40618cbf003622c4243860f01ce17fc324802507da007435d80530baa) (q (ReplayFast.packedGroup 6 0x22f445888b500be016445b800d0032001402d801d032a1be4004809d0ced007645f805d1172183c4588487000a136c27a846500b6016445b88b5118a0344015800d105210b43c5865d013622f402f80190062016c45f800d014a001c414802d013622f446283310dc6041c3cc8035003a060432f858880631b0403788b100ba22e42438285006101be0c0801d004b0464269401d800202740bf4005917e00340528007105200b402e88b9116200ac32e806b0c8606443f58517014e018c00286ad0662055404780090039001646280a700c60e6400688bf0cba0294414800700d6017445c88b10056190c3f5851701ee00b40c880050f16006445a838b013622f402f8059116e1a1c0558079004a23c419d82850036021414e874705b60f641ed803a804b017445c80a7001a20a445f865d0d0e02ac03180a5000e01ac458802b0c861fac28b809b117a22d446280a9004a025c22e402580ba22e4307800d1052029c21685811162121c03b88bf0cba0294003806b0056190c3f585170d0e018c01681910032231445a838b006e026c02c88b700f201f403780a90002050c2d1874f0d1a1684012864f004200d409940ab801a19e40044025803222f416d83c50026001c14a80248153007400640a7801a22fc32e80a51052001c035805d117222c401586430fd603dc0168191000a1e2c45a860f00be016445b88c5003223842b78479003222e400688b10a3e0a1419d854b02ca1d1a02ec3e11189011602e8044814b017418a409b80ba026a018c05d006100de02e80368143017408988c68037017400d401d80ba007204cc05d0f75025e02e8098812b017438d409380ba1de4463409180ba025a047c05d0129023602e80928113017421f408780ba024200bc05d002d021602e808c81070174044408180ba247a03ec05d03d501ee02e808680f30174040403980ba00e203bc05d00f501d602e807880db0174036407380ba0e8a038c05d00e901be02e806e80d70174039406780ba01c2032c05d00cd018602e806080bf231445f800d00be006202cc05d117e11a4006800700e60c544628019116200a432e878b117a0c5c16d808f010601f40428077014222e41d1860b050a005c3ac88db0b660194035805881430f84462408f918a22c4243890280b307344708059031d022e1428ab700262c24515808f0ce60174006800700e622fc18a88c511622c7c1f088b90746006c38d881e80d30174006800700e622fc18a8432806b00d400c405f847a08c431b405d87ba231202cc8b501ae04e2028ccbf0faa0a5c005ccd51186230465f84730015013e0718354808f003c6374027986231140134033917622f40ff808b04a900b628987f311061b42014c007001a0294142846e8017187c023802c8013029446288bb00be22f416d8195015a08e402e804f00c600242a2849d117608e416d83e1014d00261658009197e124c060820504b60d3c0bf400997b6004c5848069001620a402e81e7108e17e4056804f087a2c7c51588cd0ce60dac36780630f6222c42a284290c1e160429385130012127462288bf00a231bc02f88bd1862065416583e1169201ec41881410bfa1fbc48a80290f9e00cc22d859d06a900ce0098b0914562334339883100c6028463788bb04720b6c5ed869d0faa17bc016803310ca1f1466a87c7007e313447780590081029e009815f0c1e01ec0e68795116a1ca40d380a680bb0f8445c4051811222fa022c077091a0114463402d80a2017401640a7802611da02ac055000d00c645c8031118d02961ee88c480bf017c45c83e11189017e46283dd00bd026e02f800c80a3026c02840a380262c24515858501f902860068473000d026e02e8260809f013c4634037806e231a00ec01d118d026631a88c6812f084446340958ebe231a049c449118d02462d588c6802f005c463408d81f6231a004c009118d022604c88c6810f1594463408586ee231a040c3d3118d01f61e688c680f70f9446340798dfe231a03bc701118d01d62df88c680e71e6c463407190aa231a033c893118d01862de88c680bf22fc07c800680bb0f74462404f86f222dc1f48842808b16fc0cf403790ee209c01b403b807622ea01cc3ed118d00c62de83b8801f001c00683dd118e1e6c45f88770df61d2c0f583c501f222f4009843f02ca242c45b830d00320b6c44b805d0d4a22c424a800f021e0e2c11c8099046a218c1f6806700021774018824f006a0b4413c80451162006445e82db049e00e40188279031e01840e382de808b063c45980e903ba159c424400f80e60f74463805f0026003c00c88bf001a001c1ee80f9117a011401f890b116e034421f8165118e21dc37d879b112e15241e282db071608e416386ed08f20624038864f02fe00d42698013001e22cc45888bf0f06003445d838b04720f8445c83d506f21194027827305920942039c3e11171011645f800707ba242c45b800d01f222f4009843f02ca231c43b86fb0f36225c2a483c5061a215400c82db0b7e16f44588495008a003c1c5823900ea02b433e865b058e1bb423b87bb0b4a11e40394075917e001c1ee800d087e231c04c83ec80e707340c485c3080601d4189406f909e231a036c6fb118d01ae45e88bf003207fc06f82b480cb22f403982c30561018e009800e80bf22c411a88be80bb) (ReplayFast.packedGroup 5 0xa4400288c50032193c00480208017026c45e8291000a231400c8239000622cc45a804d0ced001645f802900262c2405182ad001a19740038093108e22dc21e808b06d60a8458f80a51052021c458802d0a1200742fd8c31117a00ac048800500e200c403a848317b624540138079032a00bc00188b318de00d404e806b0b4a1fd451e8a2b116a2adc0058505109a01444828024806300bc00188bf005231bc006865d000e024c45b802b000a01c401a80131612028c1568847087a022c1b582a1163e02944148087116200b4284801d0bf601ac2d28c31012228f4515807d0f7e00c400688bf014a001c035865d0b4a00a404988b7005601f43df802f000631bc01a80131612028c1568847087a022c1b582a1163e20a404388b1005a142400e85fb186228f4515809717b62454013805100ae010442686948063120c5ed8915004e014402b8041109a1a52017c8bf001a1974003802b000a01c4414806b014a01b40418099011900ae46283e1117100160098b0901460ab400688bf0cba001c0498847116e10f4045836b054200742fd802900d60224637802f004e001401a802f001a22fc32e8007012622dc21e802b0062001c00688bf014a20a404388b1005a142432e8093163e000c51e8013161228ac34a4031909a00c2015c007001a22fc32e8093116e2c7c0528829010e22c40168509003a004c21e808b0146211c1b58029186223140018a3d161228ac012802a800b1f541608005050a020201ac8c507c22d22018c00d117e19740038093116e02944148087116200b400e806b0b4a1fb4048890517b6028404b8483003601140328331032231142018415084a013c34e402f800e003445f865d012622dc58f80a51052021c458802d0a120074009843d0116028c423836b005230c44628003147a2c245158043005e00ae1f08b49109a1a52012c03d005e014c02b401d887a022c462883107c22d22005c8c500920062004c003116623140128018800b0034003806b117e02942d287bf0015000e45f805d1172183c4588487001a02940038829005a001404384bb09ea119403f802b00d6015400184d1096619742c980f700f602442f38019118a22d41c5804700262c2405182ad00b2211c04588b7087a0dac1508b49106217ec04d8c31117a2adc02f8a2b05b6027400e88bf001a02940038829005a22c400280870976017445c802b00d6015403d865d0b2610b401b860f090e151437c8409001201dc2b187f90dba110a00ec079030201f400080970f7e193c5ed8cbf122a009c3e7800b0faa015c45380410d72143c5f784b90dda134c56581dd1091001602e88b90136))) (q (ReplayFast.packedGroup 3 0xe2c019803b0216004c05d401580c600fc47780d111690046006800700d622fc052801b0cbe231400c8239000622cc04d88bd07c2004400588b7105200b432e8005116202042a5806703ae181c00b81f505c6018c07a85750af201a42f986c10fea102c27d86df116a070412a80150095005e46280190472002400188b3013622f416d800d000e01ac45f80a5002e0f8400588b7013a0014458890d05aa14fc04f81cd116a0c0c1c580d10a76007c01f81f900c620ac470802280172314006800700d622fc05288b100e60a141f0801b012a207a004c09b117a002c03180091169004e00188b3001a0d041a14009851a) (q (ReplayFast.packedGroup 2 0x6411c8009000622cc45e82db0002001447780d11169003603180f5116a0134181810a800f002c45b88c5003208e400480031166026c45e82db001a001c03588bf014a006c00288b100220594030803909060054462809b117a000c459800b116e0274002819506060f641ed800900320b6c11c80f5116a) (ReplayFast.packedGroup 1 0x231400083e11171000614288c50002003c45a4001813622f400188b3001622dc04e8019000a23140038001001a026c00588b7118a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000008000000090000000000008000000084000000020000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000008000000090000000000008000000084000000020000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000008000000090000000000008000000084000000020000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 86, 91, 123, 172, 175, 207, 234] 0x40000008000000090000000000008000000084000000020000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
