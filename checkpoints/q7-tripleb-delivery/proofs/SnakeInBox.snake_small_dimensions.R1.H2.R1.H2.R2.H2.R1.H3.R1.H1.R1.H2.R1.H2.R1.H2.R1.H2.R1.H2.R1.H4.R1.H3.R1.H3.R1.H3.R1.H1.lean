import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61d439853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c4578a9) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13225c4a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcdd94242)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe75c7250)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdc5b124a)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11d88a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x6a054)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x12d82a)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x101147) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3345686d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd55a3246)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2b44680d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xee5d53a8)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61cc3585b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x16e29c4b837) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16629c51883) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe25bd24e)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23a473869)) (.fork (leaf 0x16a2644a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc658523e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x15222414809)) (.fork (leaf 0x1622bc4782f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12f82e)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61ec39833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x20230440841)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd1d9c244)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea5cd252)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10e1dd)) (.fork (leaf 0x1021e434839) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1722dc53837) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844f899) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b724c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13625449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc2d7e23c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12e8ac)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xea1cc32855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e440879)) (.fork (leaf 0x1722d4598a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4d897) (leaf 0x142854))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd8daa248)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e27c4788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb9d6c236)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x87)) (.fork (leaf 0x1d62bc558a3) (leaf 0x149862))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xf25dd256)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d639c728e3)) (.fork (leaf 0x2022043f861) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14585a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe45c1380)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xc9d8c240)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130830)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 14 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x105603262))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c4568a9) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422644a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x122814)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d639c71863)) (.fork (leaf 0x15226444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de3ac738e3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a453889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x129822)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x110619430))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdd5b324a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a228448889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf85e925a)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be36c6989b)) (.fork (leaf 0xf21d439865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4d897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x124818)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb7d68236)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45588b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf05d9256)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2023846f8dd)) (.fork (leaf 0x102a03) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe35bf37c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc7d8830e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c868))) (.fork (.fork (leaf 0x108a0f) (leaf 0xff5f725e)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbe15c27847)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1da394668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x123816)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3a472865)) (.fork (leaf 0x15a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11a804)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a8a4)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe05b9370)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16626c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4581300)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xfbdf025c)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12589a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbcd722e2)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5a034)) (.fork (leaf 0x1d62bc5582b) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xf45e1258)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1da3ac668cb)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xcbd9031e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x1025fd3f8)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61dc39853) (leaf 0x131832))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c457891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1722644b889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xced96242)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1d239c728e3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xe7dc8250)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc2b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb224a)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224446889) (leaf 0x13c848))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbfd782ee)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x73066)) (.fork (leaf 0x17a2c45688d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xf75e725a)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62d459893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd5da4346)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15e2444788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb6d66234)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762b4558a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12b826)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe37a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc758723e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfedf625e)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x132834))) (.fork (.fork (leaf 0x102145) (leaf 0xda19426845)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd259d338)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea39471865)) (.fork (leaf 0x15626c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb2d5e2ba)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22c454889) (leaf 0x14785e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeb5cf252)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3986b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2dc59837) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xdfdb824c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239c728a9)) (.fork (leaf 0x13625c49883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc357f2fc)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef25c)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd9dac248)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbbd702de)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x4f01e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x12c8a8)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce394718c3)) (.fork (leaf 0x20220438841) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1a233c668cb)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1288a0)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xcad8e240)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x101dfc260)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b22644a889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd0d9a244)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xe95cb252)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43a839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12689c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x340580a012223846010) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11e80c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45688d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xf95eb25a)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd7da8248)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d239c718c7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125643274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb8d6a236)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x85)) (.fork (leaf 0x1d62b45588b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xf15db256)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe3dc037e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d638c6586b)) (.fork (leaf 0x16e2644b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x120810)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1021c436851) (leaf 0xffdf83ee)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd45a1246)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x10ea1b)) (.fork (leaf 0x1762bc568ab) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xed5d3254)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f821) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12781e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23a473869)) (.fork (leaf 0x1a62cc49883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x11f80e)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12222408809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xfc5f13e0)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc4f897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb024a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbdd742e6)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x5d03a)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xf55e3258)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1de3ac678cb)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe6dc6250)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x121892)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61d439833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422644b889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xce595242)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe75c738c)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b1360)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224446889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbf57723a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x72064)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x12d8aa)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee1cc2b853)) (.fork (leaf 0x16a2cc51833) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd5da4246)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb6565234)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45582b) (leaf 0x148860))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xeedd63aa)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc3583b) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe2dbe24e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc6d8623e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc578a7) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xfe5f525e)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23646b859)) (.fork (leaf 0xe618c29833) (leaf 0x107607262))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xba15426845)) (.fork (leaf 0x16e2d459893) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd1d9c336)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da39471865)) (.fork (leaf 0x13623c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb255d2b8)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeadce252)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdf5b736c)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a625449883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f23c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xfadee25c)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2d459895) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be27c4d897) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xd95ab248)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126645274))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xba56d236)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x4e01c)) (.fork (leaf 0x1762bc5588b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12c828)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e639c728e3)) (.fork (leaf 0x2022043c861) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x128820)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xca58d240)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xee15c1b817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x1308b0)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c456891) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1722644a889) (leaf 0x140850))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x122894)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x138840))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a453889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1298a2)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x106a0b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2e45b897) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdd5b3364)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a22c448889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45288d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf8dea25a)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21d439855) (leaf 0x133836))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e2844f89b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x124898)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4888f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb8569236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xf0dda256)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021f42e83d) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe3dc024e)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc8589310)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xff5f73ec)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1da3946686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x123896)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2444688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb4561234)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2b4558a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xecdd2254)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x10114b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17e2dc53837) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c48821) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe0dba24c)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a626c49883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc4d82302)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xfbdf03de)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc39857) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdb5af24a)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x14224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xbd5732e4)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x5b036)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xf4de2258)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be36c678cb)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x121812)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc56891) (leaf 0x14d86a))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x102dfe260)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c457891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcf597242)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d639c718a3)) (.fork (leaf 0x19224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xe7dc838e)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x110619268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdcdb2362)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc05792f0)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x79072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf7de825a)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212423809) (leaf 0x20238440861)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd65a5348)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2444788b) (leaf 0x13a844))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11b806)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12b8a6)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe35bf24e)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc758730c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xfedf63ea)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61cc31833) (leaf 0x1328b4))) (.fork (.fork (leaf 0xae12423843) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459833) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd2d9e33a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb355f2bc)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1d22e454889) (leaf 0x1478de))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12a824)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13583a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2cc53837) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe05b924c)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c72869)) (.fork (leaf 0x16625c49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14b866))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xfb5ef3dc)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1d432855) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de39c678af)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12581a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbc5712e0)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x5602c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xf3de0258)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ba36c668cb)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe5dc4250)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xcb58f240)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf61d439833) (leaf 0x1025fd260)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39853) (leaf 0x106605262))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722844c889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd159b244)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb155b2b4)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722a452889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe9dcc252)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021e434859) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2e45b837) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e638c59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdedb624c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12e25449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e88c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12e82c)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1d439855) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd85a9248)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239c718a7)) (.fork (leaf 0x15e27c4788b) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb956b236)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7)) (.fork (leaf 0x1762bc558a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xf1ddc256)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe45c124e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x120890)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1005f93f0)) (leaf 0x1ea35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb215c2a853)) (.fork (leaf 0x1762d459833) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd4da2246)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb5563234)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15e2b45588b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xeddd4254)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1c22844f821) (leaf 0x147e88288))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12789e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11f88e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc588af) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xfcdf225c)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb035e)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a224447889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11d80a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x6604c)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xf5de4258)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe6dc638a)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e27c4b817) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcd593242)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56831) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x1035ff260)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f845c9503d9fc22e4281dcfe1171d40e67f08b8ca06f3f7c59950359fbe2cc2819cfdf165d40c67ef8b2ca05f3fac5884fe59fca2c02816cfe515fd3f9e7f38af29fb73f9c5784ff195c63fc47ed8ad4a0573fc4568502993621c82813c9af043d40964d58212a04726ac08d5021841e1c244e1501f906229ec41a501d938a261c80dc71d118140664da807b202f0d9407150158fa2404e42c882ea02317cc51e85f0a01f0adc7d6500d8af217c2805c5f70ad6175a804c5570ab2274a803c9c30dfe234c45250059f6e13943e384dea007039c4da5001996e1c7c65c4fff99323eec64d4ffd972e15cc5cc4ffb8ce219cc33a86771f661edc3dc89d29ff326ec0ee85830cc93a564da80e31d2a03a27fbc05f00b53fd644788911f5d3f5e4df82691d3a09c27e8c92b11953f4e27f807f13753f865c48fb917153f765d28ba71fb316144e24fd597822f0c7f1c5a3136d3fbe5d98fc117693fa65ae80df16bd3fce7f98b6f16ba2d7c7f48ff31fda3f7c5b78fef16462ccc5a28ff316e22d345ab4fe9966e27ec59c4fef96be2d7458c89f116353fce7f98fef1fbe2cd47f68b271fd22c5c7f28b071fc63f547ec8fdd1fc23f4c7e88e6f1cda2a5a7e8cfd115493f4e7e98ab29fc33f8455e4fdd9fba2b2a7eccfd915b53f567ea8aea9fc73f8c57c4fef9fbe3fb47f58fe51fce2d245a58b3716722ccc5918b2516322c6c5898b0115e63fbc7ed8fd715a62b545678ac31e4a2b027f7cae315ba2b7c0708fee9fe72d345ad4ff19fe22afc7da8ac09fe33f5c5614fef8a5e26d27efcb291f7e2caa7f6cfeb1fd22c527f5cfeb1fda3f7c7ed8fd715ca2b9c56f8ad315aa2b3c5618f2315813fb67f38af49fd73f945814fe99fd23f9c7f18af69fd33f945824fe795da3ef45774fe595f63edc57e4fe39faa3f7c5744fd59fb23f5456c4fd99fba3f645644fdd9fc23f7455d4fe19fc23f8c7368e6b15293f8e7e88aa29fc33f4c5584fdf9faa3f6c56b4fd59fb23f545634fd99fba3f6455c4fdd9fba3f7c7358e6915253f7e7e88aa09fbb3f4c5574fdb9faa3f5c5624fd59fb23f5455b4fd99fb23f6c7348e6715213f6e7e88a9e9fb33f4c5564fd79faa2ad47eb8fd91cca398c5464fd99fa22a6a7ebcfd315513f567ea8fd71cce39945474fd79fa22a727eacaab1fa726bc5534fd193562a627e7c009146a002a7e6c0091466002a7e5c0091462002a7e4c009145e002a7e3c009144e002a7e2c0091422002a7e1c00513c6001a7e0c00513c2001a7dfc00513be001a7dec00513ba001a7ddc00113b6000a7dcc00113b2000a7dbc00113ae000a7dac00113aa000a7d9c9b1135a273a7d8c9af135627327d7c9ad1362272a7d6c9ab135e27227d5c00b135200227d4c9a500153e9e4d0800a9f4b267c0054fa39332002a7d0c99700153e7e49d800a9f3b21b40054f9b90d6002a7ccc86900153e5e39b80069f2b1cd40034f938e66001a7c8c731000d3e3e39780069f1b1cb40034f8b8e56001a7c4c729000d3e1e39380069f0b1c940034f838dd6000a7c0c6e900053dfe37380029efb1b940014f7b8dc6000a7bcc6e100053dde36f80029eeb165c0034f738b2a001a7b8c593000d3dbe2c880069edb163c0034f6b8b1a001a7b4c58b000d3d9e2c480069ecb161c0034f638ac2000a7b0c513000d3d7e28880069ebb143c0034f5b8a1a001a7acc50b000d3d5e28480069eab141c0034f538a0a001a7a8c503000d3d3e28080069e9b13740014f4b89b6000a7a4c4d900053d1e26b80029e8b13540014f4389a6000a7a0c4d100053cfe26780029e7b132c0034f3b8992001a79cc4c7000d3cde26280069e6b130c0034f338982001a798c4bf000d3cbe25e80069e5b12ec0034f2b8972001a794c49500053c9e24980029e4b12440014f23891e000a790c007091a001278fc0070916001278ec0070912001278dc007090e001278cc007090a001278bc0070906001278ac00309020002789c00308fe0002788c00308fa0002787c00308f60002786c00308f20002785c00308ee0002784c00908ea002a783c00908e6002a782c00908e2002a781c46b00113c0622880089dff113c0044efd889a002277dc3ef00113be61f680089def0fac0044ef586de0022779c36d00113bc611880049ddf08bc0024eed845a0012775c22b00093ba611480049dcf089c0024ee5844a0012771c22300093b860fb80009dbf07d40004edd83e6000276dc1f100013b660f780009daf07ac0044ed583d20022769c1e700113b460f280089d9f04d40024ecd82660012765c13100093b2609780049d8f04b40024ec582560012761c12900093b0609380049d7f044c0004ebd8222000275dc10f00013ae608680009d6f042c0004eb581220012759c08f00093ac604680049d5f022c0024ead81120012755c08700093aa604280049d4f020c0024ea581020012751c05900013a8602a80049d3f014c0024e9d80a2001274dc04f00093a6602680049d2f012c0024e9580920012749c04700093a4601580009d1f00a40004e8d804e0002745c02500013a260028023000d3a1e0028021000d3a16002801f000d3a0e002801d000d3a06002801b000d39fe0028019000d39f60008017000539ee0008015000539e60008013000539de0008011000539d6000800f000539ce000800d0005) (ReplayFast.packedGroup 6 0x43ec71891c11c5d43ee87d89c6a05f39447e68e52a43b39647e78e5aa06f40d45a39037241a3fb45915035a06a487490d902ea43b4834590521b961226e458590af1365400680089c4a43305cc4dd5217a17e3ebc3a6882ea42b26e44b392138ae218f2908c9bb0b061b0c335520fa17e254a906cb191fa62c6a860c9bb0b061b0c860520b93820a940ff82d8a4133ecc903cfbf1f6148164e389670c2a2562901c21b049a07e2900c5790bdd47fe37e8778a3fb470449f8424a3f719d43399088a3e73eec11e91f2a3f31eb44e951f78f161e5425591f51f661e944e951f58f46479a8f9c20103f147c64dc85711372259c35a8642a3df23e453e88f2a3db190c4dc51eb8ae2190a8f4cde9073e37aa8f3c7a91f65479648288f6a3c73f647e9866102e5478614f91df8f4226fa8eec5ed1ece3cf47d951db9386229453688a69ebf26d47aa8f5f0a9147668e9867f21b1475e3f989c0a3ab18ec4dc4f678bd23d9c2f651d38d061a1c84451d185420a5c7d851cf8da215f42f451cd937605ec0b980731f62061c0c089d0a3973104621868b137147266ad8d5d2292207c4e051c7938e254c5408958a01f0acc80751c582fa26ea8e1c8f314ba23ea8e0c433236a270a8dfc421138d46f64e389871106254a8ddc2ff1dca0c128dcc87b10fa3eba8dbc5d3136d46d64bb89b8a36726fc1388fd713860e6c1c98eef1d963ec28d8cee31f6146be1e583d113a146b635489b6a3571d3c3aa8faea353027c0518faca34f0dfc1be8faca34b26d42a58f510a8d468e82d826aa34306ac0da8a0f0d45467e3fa89c0a33b10c41b98426a33722844e151999212241448689c3041609a28cbc6a9137146566f488d71bd5464e40d88211f65464647888891389463e1ec890b137d46361ff83f5218d44261539108a317215442f89d2a3131f64291882ea30f31040c78c42a17f1f6485f5185937a1694316869aa30700bc4d951818e863eba8bfce37089238e287dce2f1c6243ec4b589c0a2fb160c4e2517b8be228e42f75179937a1b14314869ea2ef1d1444788f2a2eb236446f89d2a2e7221c4428faea2e31d143b8515590c645528b7cbf7181542862cd90a0a2db218441d516b89e219a28b4c0eb1369459e3fe89c0a2cb1c7449b90cca2c726ec36884f70c5643aa8b0c1ab1379457e1d289d0a2bb231453888c8a2b743643b951598b4a455e2b38562a2ab1b6c4d351539e9e3d5c2a651519c323f2470d514f940e06aa8a6c9b503a203b28a5c373084945266ad83131ab9451e6f48deb11c623947d95145936a077c076514381da26d28a0c6d10daa400a89fc2a7084144f64da89ed01cd44ee2d088f69fa701f47e989b4a27334bc6a151378b4224cc39f88f4a26b368c7e38da4a26724cc47e51259c764492898c9b503ae039a897ca21084544b633689baa2570dcc20e5129938a1c5c7be9118a24f1c447d950f5a1ea3912892d0f51c85440e88189c0a247234446789d2a243166c2bf90a8a23f260c4bd89d2a23b1b4436486dd21c226ea88dc4310849446646389c4a22f153451c854ea22308448885115931215ec46051138ce619b2888c7071385443688689c4a21f27143888f91221b230c54588c6a21716ac47c50eba1d626ea884c431083d441e2b68fb2a20b18642b150e9932643a2881c2d5142e0b5a880c59d0d7243fe2fc85f0a1fb17e42fe89d2a1f738bc21c8e30a1f31e5451e8792a1ef26fc3b88a750edd43d671f8fcb1c8143ce3a187d70dde1bb2878c583118143be317862d1f5d43b68458952a1d72624874c5830cc5439e2c089c4a1cb16ac47c50e38e7a4312870c9bd02c2431a86fc5a111f943764308832a1b717a452a85eaa1b31e6c3ce89d2a1af1c5c46050d58e3e2712869c9b70ba229542e750d192fa26144e950cf8e2a1e2a866c78d14ea1e2a865c9bd0b561a82864c1ad1379431e0d489bca18b1f4442c8838a1871b2434e50c1937618a44c48662a17f1f5c7d750bd9212168449990bb8e7e23d285cc74711e942de7e58452a16b06cc4de50b3883e271a858c23b046a3eb2857c06509d2270283bc24720ed42b602f907512d22702855c9b7093e17ec2ec50a99f7218842b28562a14f271c31090a592d22552851c6090c1641ea850c57f0bd1427e7dc85650b4e158a84ec1b3141606b284dc311061a3ec284cc59b20e5425e4b1891f134542564e3896112f64232849c67d211142463c78a710f25423e4b4896d05a142364ac89c6a117222c4468faea1131e7c3cc8fb2a10f26f42318169028a06a2842c9bf093e1e7c3ba508390a6216c4e9507b901241ea840c843107a274a83fc2c105863eb283ec9c512fe1c4c46f88c2a0f720347d9507991ce17b283bc23f1f5941d6030863ca0e715fc4468562a0e317cc52885eca0df27141b98381138625d4832506d81e203cc7d8506b9376111403c8172a0d325e44b48422a0cf111420d50658e02234c45150638f7a1f047d750618836417e15e82bb1f593e3e4e087f51f1e1fe282ec2b1055e3eb2809c7bb2025416e143828d1f6141667308e709fff3ffc65250579ffe328a82acfff1941414e7ff8c9ea0a33ffc64e4fef9fde2efa827cfef177941367f78bbaa0973fbc5dc50499fde2eda7eecfdd1761411e7ee8baea08b3f745d650439fba2eaa820cfdd17513f867f08b94a07f)) (q (ReplayFast.packedGroup 6 0x2f1a818d031241a486c8168fdb2056489a9c7c57513714e367f289b2a71722042b4862125dd47e66c38d8523f236141a68d86a3f321144e051f590ce0da44da51f78ce219d433b867323ee1c447d984ab0f1e47d48fc51b19f7626fc1388fd7236207e2830c9c7088a41829c4cfb90272049408a52599ab635748e49258a70f3eec3a687170dd94e167db84e309bd48062fb9200a177242485d5251937a1b24928524b92ce270c4b6896924960e6a901cfbb24054e0e7db809500ea016a921c9672485452e4e38431229544264e382a7086244245058424a70344244e351579f72455a9bfcfb700f2016a8aacfb700be0aa402d4fcf9f9e4552879cfbb21e53f464e2821d1fa1402e80589b6a6fb090412490149ff307447fc537b938e0afc8335379938e259c43f8954a0e73ee483950999f7242629bbc5230c364012752cea51d660c0a9bac30913de0c0a9b9c831148e20e29b8c9bd22c228040d7536f9372191451f8642a6db271c2118a25083d4dae4e384251416107a89ed13d22d1454e8a989b4a243223489053699f7e024a9b3c423138d4d9620d89c6a6c710944e353618cd626ea9afc66713754d7632089b8a6b718fc4dc53598c8a26e29abc66913754d5633289baa6a717644db535185a227029a7cfbb0dd93f267e4893ca69b228c4e1534b918627129a4c8cb13894d1e46289c4a68b3f2c4cd53439f861ce29a0c8c113894cfe46489c4a67b3f34236533b81ae26ca99cc69f13794cde34d89bca66b3efc28a53338ff62702998c7f713814cbe7dd81f8a65b1fe44e0532b9f7a1332994cfc710dd4c9e3bc89bea64b1ddc4df53238726270a990cfb902294c7e16789c0a63b0b4c4e0531b85aa270298cc2d913814c5e7e38370a62b0b5c4e053139f821662988cfb700b54c3e06889b2a61b036c4d9530b81a626ca984c0d513654c1e06c89b2a60b09a44df53039f6a00b2980c267137d4bfe7e18232a5fb0e6c4e152fb8722270a97cc39713854bde1ca89c2a5eb0e644e152f39f920fc2978cfbd00ad4bbe7dc8562a5db05dc4dd52eb82f226ea974c17513753f167e281eca5cf05ec4dd52e584e226fa971c26f137d4b8613589bea5bf22944e152dd914e270a96dc5d5136d4b662e789b6a5af175c4db52d58ba226da969c8a913854b463b889bea59f3f344d152cd8eea26fa965c959138d4b267e789a6a58f254c4e352c58d4226f2961c63d13714b0644f89c2a57f256c4e352bd92ae271a95dc955138d4ae607289b4a56f038c4da52b5883a271a959c1af13794ac60d889bca13b42744de52af8a9a26d2956cfb709bd4aae2a389b4a553153c4da52a78a9226d2952c54b13694a8e34e89bca5431a644de529f9f9e11ba94ec9b70b4224242ea527b9f72188c0b085630afa26ea915c9c3123246d48cd4fe5806a26fc25089b6a07b40f47f28b7d16fe2dd45b98b4d136603e44da8b5d16c62d449158b370a422ce27f2cfe516ba49ec4d98b4d16a248ac59b809d16714a6e0e881b4a53326f434d8a5b0d3d4a5e12682531f594a5605880ad1f594a4e4178a7710694a464da81df007e038a947cbf10bfe2fca946c3771f594a2e7e7845f08dd4a2607489b4a50f3ed43a084b3092d4a162fb900c9ecf41c47b385fb1f654a0e40a881d13a54a067508fb0a4ff24b447c8a7911e1489e9138ae09fcb3f945b350fba1f638d293ed0fb1c6549ee7f28b68a437486c586520da41a2c7293cc92311f149de1208245126623c293ac9bb00f6077c90c52739372139c93752718ee626fa937c9b90cea1902936cd0b051e3432935cc410cf2310a934c9b90ce615ac32252679ab6203c6ae52658a8a0392774c9bf04d23ba413552638eb6093c41852619f863ec292fcc7f246231f292ecc4f18a231046218c35141a30b292dcd0b0f42343292cc81713a5495e33189baa4ab09b44df52538d921a62928c51f0d31493e354869aa49b26fc13889e504d9492e10589c0a49324148f752479382426c4e082a306760b628ffd08923fe3eca922c96312c2274a921c9c312d225b44e0820b072549068408834a47f202c40389d2a47b26cc06d89e501ad48ee4e1820b247310c41c952378e9648d624e8770a467169c2d68faea4631b344de81d503ba26ec36c89b4a45f05ac0b48faca45b160c2f44fe98b7616f47d74fdf93860dcc7f6c3cf07253fae7da84969fe716dc2d88faea06b26e43228a4d0c8140de4dd857b0ce6199a7f0c7c70f863eba7eec9b5200627bc0764fef861e0c2c4e84ff1906629fc4175229a4523fc47f78fdd207e2e8c7f09037206a3fcc7f58fed1fbe2e145b98b87166e2d347f48b3716e62c2405c89b29fd32c445928fe916722cdc5ba8b7316322c6c06e852913693fa65998b2116622d1c5ab8fe916d540d681a8b41169a2d5281bcb4d206e2d5c5b68ff3170d3fc67ea8bcca4532f3c5ef4fe79faa2f2a81fd03f1fce3f945b69229206e2d627f3cb831fca2d9c5ae8b5f17022dd44fe8b729fcb48a45a68b54a45740cc59e5229a06640d45a15033a06648a49158fe51fce489c7f8522ba4362c3a914d20d163d489e56e84b715bd48966458fc51919488e6628fc3198d4886669875b19a9487e90f89b51b2e0da46ca521f9b2a219c6cb51c1936e47044e18e07123a38228e0ce07231e382287dd0fb1c6246d471750fb9386) (q (ReplayFast.packedGroup 6 0x51b6354944b0d4551ae810820d1381479e8f386850d1251aa8f3c6810d121a2c34291e713a551ae3d68fb2a8d30e0c1c79362a8cf1bec9c35465a5da27fc975546382ce05949fe54618af64d82a2fc92f259151767e980772555516e35494598b3a1a8aa0dc4312835515e4e08209061a4c62a2ac145028e403aa29d2a114ae4ce2a28c9372459513e2d985af1f5d51361af809b066945768ae89c4a3bb1e2c3c78f8723b9512e2d485a51f5d5126278867b26a9511e83885fd0bf2447aa22c49d1fd5510e44489c4a88316d449988f0a80b4b8450a92e2a87f27042728975287d4a5694a9404a2af16948ab543f93821c0c9fa5113937615ec889543d9f6642243888794a8774b747c8919aa87320fc4239122a86f21d443b8faea86b1bdc9a754338d5216ac35151ffa3fe26faa18c9c109ce4d747b0932ca85f13c433a942da25a294c9ab542b8dea4e1aa0ac87528293a7e8da843125793a6e74d8e9f260d50a62228449258d509e0aa81592135509646988d51f65508e4b392baa8431bdc9c3541f80ca26caa0ed231039e4ce2923c9c11386082c99192fd1d96491a8e2c9bb25ce27cc8e2541ba36a4aeaa0cc5ab120a23f2a0bc241014a500aa0ac6f9270d4a361ba928ca82727144c489baa82307fc997540fa66e1a8c0b086c5137550364e3844526ca502e0b381651f595026101932ea80f02cca02c35f066946d68da8439138549262d59248a80700c40a09302a803145c95653ff86a221344e053fd84aa095c7d653fb90fe22047d753f98eb220ba7bfcf7f108a0d344e04f7f909226fa7c1cf831efe4d02810d0210e0a26fa9fbcd691ad645246a78d311a754fd64e08841233d425e4de859d0d524b127e6c8471f9a1acc84b53f393664c344f59308a7e3018c99d502b9bda40aa9f7cdc71bbd4fb66e38dd8a43736dc6c5921aa7d735846ba53e99a6e35429f3cd371a954e4e6888d26a443488467d539b99ce33ea911cce71a0148969129222a0a3311c62e504d988e318a829d39118614e7e60d8c30a747306c61b5039a072302a7eacfd517d54ea65ea8beaa74f3f545f253ab97aa2f9290fd21f2756376a90fd21f274e4ea46dc521fa43e37229d3d3a524364e9c6c653a5a7424e946bb53a1a7424e8c6b153a1a73a4e846a6539da73a4e7c69c539da4be4e74694525fa002497c6895001a442400467e5221a442414c8269051195d48869108ce8a0a74e64829939b18e94e669cb939918bd4e5e9ca939718914e569c8939518654e469c8939318394e4681c9391181940e6820903917f141067ea904117cd3fde7db8e7920ba3fda7ead0491faa2f5a927c13d137a050c92789b6a7cb39d47398fb5008242c401653e39f6e027c02f815f00b5482615087a70f620a5c90453e1937a16cc364851b0d3144162d788771f7215fc2b49104a2b33ee4440862d22b14f7e3598fcd1096247c4b989a2a7bb267442850fb87d20472817c44b00d147062348214a41b11a40c9503da07a2d8c90691c116f5412681e9049205e2d928a8d15121f54ece8a893b2a75f4ebc9d953db9bce37e29eccde51bf14f5e6f38df6a7ab37946fb53d39b7e37529e8cdbf1ba54f3e6c08fdaa79b355c6b753cb9ab235b29e4cd571ad94f1e6978d44a78b341c68e53c39a1234729e0cd091a3d4efe81d8cf29fff31a47ff53bd98d63ffa9ddcc3f18a54ee661e8c52a07f30fc62a50339826309a914d229180540f681e9033167d40f659d8b52a0b3392482c50479c8e4162827ce491c993f9e7238e4ca76f4edc5f65229a76e48a45f7504ba0962f629dbd3b71fce413c823903d207e2e829dbd04b17b94ed68258bdaa0b3392c82c50f59c7a43d287dce2d21f54ece71590faa4fb38a493e53b19c4e49f28a8ce0522a14ebe7019150a44f380491353ad9bfe489a815cdfd20554eae6e2921fa75236d27edcd931fb540b66c8902ca26b363c89a921f1b3944d689a8daaa7534e9c9d48d89243e36629d4d1351b4d4e9e6b993a59abe4e8e6a493a19a6a4e7e692939d9a1e497e67c9001a442339281dccb52075410e6599042a08b32c48225223995a4132910d0512442488c65590011975488e9118cc8a443488466b4fff98f63ffa82bcc7920ad415663b9054a44b31cc8295051a73641449128c7124be3202912d225191d4e6e62d9399988a4e5e617939598324e4e604939197ea40e65f190419faa2f4a824cb7924193f568e08fd5209241045cd8b7720713f567ea8bc4a3832d84817cb3b169d40c65679030a43b2b348185059a0b248748178e56a43b487472f5059a0b247048178e54a383487472e5151a2a2385c8e08e0ea2a345447105227a44e38548e08e0ca44f454470f502ba056384c8e08e0aa057454470e4fdb9fb6487c6d04fdba26a36ba816d02d243e367a816d1351b59486e90d921f1b35486e89a8da8a07740ec90d90011985486e9118cd0a077488466f5043a08640ec8008cc0a077488c6675043a4423372822d0452086400465f5043a4463332822d22119b541368269045200232f2822d223199541369108cd89fff3ffc826925f191141369128c96a0af415c826925f190d41369128c94a0ab4154826925f190941369128c92a0a7414c826925f190541369128c90a097412c826903d173e4112825cfd517914836906904b208640ec5ce520d9faa) (ReplayFast.packedGroup 6 0x45429d9d4cd2765489ea669226a75b53349d653d3a9ee4f4a9e8d4f727a140b68fc902c9fb747e46c18fdaabc753dc6dd55e1a9ee36f2888d02122222702aefc5190fb220baaeec13702763eb2929d2531379572e4e08faf2b961bd48cf55db828a051c7d655d9a4ba305460f55d78d121a147d955d5938a3ecca1287112231574e4da83652512400c03b80411f595746ad2931713a1573e36485b50d45541638b9504ab9b4cc4534932cab971f2c3e68faeab9326d404d9288ab8f56ec7758fb0ab8b26dc9a98a4b236d570e68592091a1957064779336ab7f26fc0189404ab7b12d449b878aab770c5418e89d0ab7326fc146803325c556de49689c4a15f42bc4dc55b5847a090c7d655b39372139c34391d4ab6326ec4c4858326c145e64de8629137a45e43628a570d3156be439942525b94ffe9fd93ff1f5d56b64de813d039e4ac2ad5c9bd03a2026495955a9a43a3ff4820928f22dd569e97095a585120a2c4e855a390b220eaad0c7492b3f2104418559d894612647f5559b8c2a18744dd81632b33073c85a5597a4da33fc6708ceaab1343d49d891252b1156569aa8a5f24ad564e39d87411f5d564630b89b8ab1f19d4278935eab1b1cfc47b558b8d5226e29ffc9c312ca48a637c919aab0f3ff45e79587245153de6d894431b653ff64db8ffd137153364998e10a43b48744d954f1a9e22704a6694f7137d47e64d991f927fe26faac4ce4f20b1561e82593b6ab0b146427b92aca97752ec2d089b6ab0726fc24e92371f1a49c2ac0c9c71312220c846555590c25552abfc51d095e5112abed28f17a155ee0dd94df258555e61a3834f13a155de1aa8334aaeb3dfc19e9372aae75484a2b8fb0aae32624441895caadf3ebc7f9956d8a3a12bc7f5556b96ea03e45b95543aa864cfaab4c03f10c226d293dcfaf0ad23fcc4dc8faf237249eaab3c33d0669559637b919aaac702a40538830aac326d4aafc5190a3a3ebaa74c9c129d226fa94ec9b70bf6168494e555d9f5e45cc2c0909eaab7032c0619350a927524c4dd555990f22572aabc9330f153ce67978f39254d3cb69578f2d255552564dd84f12929555649984b51fe64772a71c35d1266538aaa9c9b90ce615bc8f655519212437aaa7c91b2a99434e4db89190ae2434aaa6d18f1385552e49984b50f1555264db85a120153db69618f6d26b9551e2fb85790bd5551603694ceaa873e2c9a05541887654fe2148426aa7b154c2a889d2a98726fc84494c31f6554ee2fb85772021539e4df908929cd54e64df90891f661bfc993553793762624a3054e5a9ca4c9aa7cc9bf0f3e53e2805c9b70bee15ac8058a3726a554ce02f93829eaf3d5ca999524aa6b0f244e854c9937a073ca6455339ea63d7495355318bee3ecaa97c5f90bd954b66fa8dd71bb954ae378934e9eaf3d5c7a792a6a16f10d485b5529937219d42739524aa4f353c6b2552593724d6c524935ca2d726ec84491fb22d5548e27b9256a07b2d3481e503192ce26e2a6fd4df1371487690e8fe520613a666758cfe9d4b4cec9858ea51d323ec2a90c9c100c60c44881551f9ab60c846ae54a18f3e5282a8ecdcb1bb94b6e4da807b256d52fea5f92daa97706eca5d551b9fce411aa75d22d0b0653aaa8ccc17183d545e38f8308aa2b26ec2bb93611ee217c2a89c79f293d54468b491bb20d9543e07989b4aa1b075c864550b911e54128c9cd5b23263572a84cf551e9e4cb27b0cf611eb24cb2a83c90911e53d6e8b38f5b233d541637a934eaa0706ec4db890920155406128824b1f5953fe0ae815f1f5953f60379368a9f71e3c5378790a9f326fc24f8921293953764dc867329b944de4849136a9ef329c8888ca8a9eb080c7d654f39f763eb29ffcd8527fe361aa78cca7204232a2a77c1b9036e2742a76c583125a48b4a75cf2f0be1534e33894d2a9d31bf49938f9322cd539e7d991ff0dfa539651b9324a9c747d41af878f29c312d44da5461937619cca3054df8ae226da8f5c9b7037647ac4dc54dd937206ec8f6856b136d536e5ba8b73020a04247d854d9a5de3eba7b7cf6f23d95356a6a89b4a9af3ecc83d870f100953560eb92b6a9a719dc4e954d19aa635a2a67c05d26215336653946b1951532e4de81d7299304f48634f339e663cac95354a3936e52fca5189bca98f074487054c5a1123ecc3878794a9871bfc9664f35a5aa3cd496b54c19202241c4e9529da53a52fe52491b6a97b24b491654bb936e127c48485fb236d52e66e794b79bc237caa5ac71d12561e52a59d3af275a43d49d88fe7224a411aa58c931259152be33a8fb2a95b07644e854ab83a226d2a54c9090b4224b447a54a78b36167c7d754a5983e30d2a51d2d925b606ec7f1909ca943526c53794a0a93f26fc24f949ea94312b44998790a93f2424a4ed27114d24b32a4dc4ad12661e3aa4cc75d21f1525e25a9164a92b19d49ab54938cea13d49ab5491936a21944da84fd096a4aaaa47d19b1ede4b4aa46c49b1fd5522e4dd85770ce64d82a44cf751ed64d82a43c9bf120652163819483a5a23cdc993548187b60f1aa3fc5a1136d51f64de81b7038e4272a3dc9bd036e07149595479936a02cc0e892b6a36b25e48da89c0a8ef4b0c7ac91eca8eb1ebc3d589d2a8e7270c4db8571123a4b72a17d42f137551c69b28445137551be05080a51f59)))) (q (q (ReplayFast.packedGroup 6 0x4b0ab1fd5ff22d14e3e01c8fb0a7c33f4c03d90c0a7e73ef47d9562f9fa64302a0fcfb908c626f422a845b07f210342038411081e507cb1793f3076e0ed49f096130a4a148c4d98faf271e26f42928fb90a463ebcb09963f1d6e58c4b10950f1dee3c244dc861d2c4626da77bcef727f650844e24ef7a5ea3bdc7f75621ac4226e2b1fc9bd0a3e26d44db89b90c3a43cc84b538f937e590c1a5938f2c7e26fa9c7d64527f61d344de934f213626e430e9621211e4c844ae938f022e4d3445a89c4a7c3118c4dc9637136d59164df89c3041646ca987c71b269d588675b909b2c423b1497a541392ce257280ad01510b2485e3a99216a313462490b53f3ac5e507c230846308aa116c1fc840d080e104420793f30eb626dca09909b261e26dca09909b27e61d6c4de964504c2097caf587c51082590c4185645a7e626dca09964521360c343ad8fb9137a4f84b0985270a4a148ca878faf204a559428f89b32136543c29185250a4e0c3448c86f729ee4354b238e9b1d4a4c1c7f28e931d3a4b44b0c884125e60e1caf55565aaca44442918525138a422c9c35565937a26dc9918eb713721874ab29096a04b3ee47d789b30eb639f473a89c312321bdca7b9647260e3f9496692d1108257ac81291c104b61dfc12c53e1936e58dc4dc530f937e26f4b218fb913660d2c98789bd01e626d4af4895127c242fa987d30f0b3a26f499b861d1371591e7bf88390efa4c9ab22d09b0eb626f4b22964326f959164df901505da0b8c293851f2a1e26d48b4803b096e27148b2c85922c9590e293950f2c75590643f963ca5db26ec97389ed25d957be4de95ef212d504e4dc89bd0c3a504cab29096ac7f51ac8d9946b0df24d42b1ec743286958ee4d9803306964c1ab1cc34b2c014fce9f989b7137a58e435489b8ac7326f42d593370c3a26e2b1bc9bd0c3a1aa494c5635925a58ae3a39550a7e726f49f9962b0c3a26e2b15c9b92c6227144db89bd0a4a3ee42918faf0eae223c28f89b513660c342d59413213641b4b11962b125a58ca9f9c9b7137a4fccab289bd0b564b1430e89b8ac67242447e5631937a26e435489b6ac5726fc14e834b00664b82879d2310d8643ca9f9c6a9137158be23189bd08aa116c2038411136e58bc9f99565212e26e2ab2d2310d921b0c4da90f3a1e626ea9f9c61d13714c3e357930f006626cab17c9b9136e26f430e86a92826426cb1789bd0d5218747dc954f13664fcc1e489c312ce15c4ab2962aac5f26fc1e593f31365407649b901cac5b167486155658a4a148c4e18faf27f65592b15c9bd0c3a1aa494c5629a17e2572b13cf7f10824d42b12cfaf21161c6c3a1934e9d37149c74d4eff9dfe26f2a09c9bd02423bfc4dd5621937a18744b3962112ba504c84d50f380f64862b0bd23126c1507e1d7941eac2b58544dc4ed38b3a4b5a9f9cfef020e4a64b11c9bd0a4e147c7f79623137a3a4c9f98ed31da2425c2ce86c31376059422292eb00f626d4364851f0d45588e7ee9231212d586e28f89b4a83f0b24a0f8463137a0fe4206961b2c46118c4de961707f21034203841121e6562c4db50f3937a586c164941f136e48544e1932302324b0c4a082c921e626dab11c9b72b1648544e1932325fa045cafe54138242504ab10c8731389587e439898712b9543e28f950f136543cea0f92152646270c08c93591d6e26e47de8fb9137a4a6484b85250a4657bc7d795d70e1643ca77fc6c3212d586e30e89b8ac2f118c22a845b07f210342038411137e0b1c164941f137a26cc4dc861d2c2e426c019930105320a74b0d89672486492c4e18eb71dfe04644db89d10d52425c9ac95ef0d8606144dd561b937a26e430e82c9283e26dc35492152c364b0ab0ec07b2571586e2b98fdeac333f747688feeac2f26e430e96172c321aa44db5619a42a26dab0bc9c3022e3f7ab0ac61d2429584e29290beac23582c74a91bb1f61583e04e852113693e4e67b8d151a2e496c671939aa9074c9ca418f931f655646ac88163137558364c492c6ac1726d4078807125114c2e9858eab261154be360952ea9030f24a405609938e058483356078546029c1ae9566ac0b0d9403d82fea11f259c84796038416270ab00c9bf04160f3c98255ff81ea03dc4e855fd9de23ec2afdc6c928b557e63a895e8abef01e48aa512b938e10c489550ed938e262487655f5867a0d2c1a888390e7a26fa824d03d209255ac5ae55f38a3616a4af8c4b1288957be91886c325cd57b64e186f724554b8e4df930114364b8aaf5c9c1263e287c9a855e990c2147c41755e79efe47d41928838a187147c861521f9f823ecaa7bd3fb286952cea3589beab274444ac9934ea99b5334a5951f9a3f253dc90e94f11ffa487a9e7d1f9279d486ea7b91f9243540aea66902aa26b47e489a53b59ffa4ed2912d4f124494116a789044a72f3ff490e939718c5410ea789042a77f53c49df504b9ffa412a7ead21d1ffa3f529dbcffd276d4e7690e94f11ffa4e746a550019ffa53c490e9000a44348747fe94f12441414e7fe921d20a54e567fe921d2729497e90e8ffd29e2497c69353a7a43a3ff49d353999ffa48749cc55e5a43a3ff49cb8c5ca0733ff490e9038a0833ff490e9040a0933ff490e9048a07b3ff490e903ca7233ff490e9391186d40ceac39032a75f53349d75151a99a) (ReplayFast.packedGroup 6 0x5122b75d6eb138546868d093369fb73f6caf053d19fb64f4282ad05520894f4e9db8c00abc357849e9503babc2374289ad1351ac235ea9d2d21b29e248747fe93a4a087410ca78903b19e95cee8218cf0abc7410c6775135a26a578a816cd7f20595bde05a96f6ae734e342ec5737a29227048c986070c0a4962b9ac9b70d6a26e2ab0d659137a02a486481d72ac15cce30f85ab0d52503ab4fcf0f1e161d64b4f54b39e2a223c8d5959329664d3aa7ece8729f944a64d980f32cca4c1aaa8c92d11065542b39d2971f5a4a34b3955afab5e270a9ffd3ff138550c6a1889b89efb3df438b912914a64d22b98c7c52841406e80d89c4ac3346d4b0c50218df24082b30d1b52cc155fe2cf957eae5f06eca6f92d6ab1f563c4dd55058e765412b96c1bb29be4b52a85c7452a15519e43a9466a3df0f3c8c789b70b5647baa39c3cf28e551c630e89c70c3e183ca3854018c361394a00542b8f8650aaa01c2472805446e44189c710e2222488d89c2a46f48dc4df5065a0ca270a7fbce731fed557678a955cae571e9c8e887b1243d59063eb9640a50f127494353f387524fcab94c375054a080c9015675acea26f2ae6d5cd13815c9e0af80b5056e4dfaa4ed49d137d514ea2989bcae4b18642b285a525dd5016a0289bea82b1f0ca0a5723ab223f8c34990c6ae4342bc4d58066a7534ed49d4571fa4621b1484e53f1a7e226cab8ec9b500de4a22b72c6132dc95c6e91881d12b2b56544dd57198eb21d5c7d75717930e4afa95cc9b522d227e495c527ba4f626e2b8ac3d707aa2742b89c9c312ca50eab88c96925795c3e30e92baae1b271c8d392b4ae17271c23192b4ae13469c997570787c253bab82c703137d5c0e6be902ca14f271c44890a6ae0312d42f456ffa886220c95a56fd82765bee0219302adf326cc0189306adef02dc7d656f58ad24bbab79d5a525c95bc64e38465237d5bbe2fd85eeaddb25cc96756eba5ee4bf4b34918f25a95ba6aae8faeadcf0de41bd8facad3326e4b4c92c2ad375a6c4e156e589ca5a0ab71c36106695b864da81d101660d84944555d9e223c34308955cadbf02ac0578facadbb4e34968560fac1e26cab6dc9b52512279c8b453cfa79e4f42b6ccce319d55b5e8ca89c4adab5b04b6189d0ada726d494489e922855b46438892b28315b3e6b296cdabc635e489a526384725a349315131936a011489856cb85e2351aa32d465137554c62fd9530ad933dcc7d956c78ea2218441756b1ad6a407c42096b0ad8b4a8c5329336ad87342c8f08d0cad833434685829b2d7f496c4df56bd9a16287468653eba7d6486ab5dc2ef1a8d5ae64de859d0d864b12b5ac7c92d695ade7f896b5854e2702b59c9bd25464cdc9188a6525d55ac615389c0a3031d248c056af938e4ad45119366ad5b2184b55c4b50f1d5aa6292852322e54aae4da886125555a9e2dd888711e15a969ab8a4f26bd46d68da89b8ad475a147d78757105d5a864da81d12511406e495901aad3f24b4b4ecff311e15a6e2b8890523355a6652f91d4ad2f3bb47d85695937630ac9359693986a312a824c9b3169a4122b48d3ad29735784a5c568f9be64eb2b46c841137d5a2e7fa8757269d53f683694fcad1317dc2bb85f0ad0f26e43399524a1d343a44dd56858f9e1f4c7d756838fa613ec95656819386259cad7567f828e39cc12380312ce159f60189304aa6b0f34a9a567b818e032c774906ca4bb314492e8c2b186959e64dc896909ce4752b3bc2a7088a4672b3ad2b113ee431a88bd117136959ce10d82a52811567e3e2959eace33eb48d49302a50f167c943566f8156599a861d0c31379457e6f48deb23d2457ab36cc412bae310a90bd217105d59ae4df925514264b828d1c9bf079e468ab34c573136d599e03b9310accb025404b8faca7e70e9c4e28fb111c64fcab31c34913a159864b49618acbf57846e7565d8d5226dab2dc6ab122a4b3ab25ca132635507ea0f964b136d596629285231f5d595e4e082092381592e4a78463137226f4b2585232c6d595695b89f52571593e7bf8841263540964de85252049592e4de86a92532149484589c4a83f507c7dc846108c626f41fc840d080e103cb2596130a3e149429189b51f5e593cb28565393162572b28c74d269e1c5438c9374ac9f14947dc85231f5e147c4da89b32c2651ac7bc91c10df21bc437a89c3204226fc08b81192c420f3c4dc89b709ce1fbc3f492fd0c3a1aa48f6883923ea4314182937500f63b9c4dd8fb10ce64fca888c30514320c0aa35d46b222226fab26c74d2bd1592e23189b72c6e26e2b24c2191f6147064e0931913d64c72818c1252431545e38d9516ac332704b0c820b2062270ab0cc9c106964c62812cf0f1e1640944de4e9d9efe20c2b11d62313853a964e2934914a24d1a74dc07b0609507e231941f136e58dc4dc5647807644f2a7bc07b136942be85789b2aacb00ec7d850258d52512c99b54218c3a25a44ae5623a69a292c9694f098c5226244ae4ef79f7a0c6c7d84fed8066468e4df82392345507ea0f89c11f72118c4de83f9081a101c208851f0a4a148c7d789c521163fb44dc50218dea40847ef89be9fdb26d43e289bd0c3a25a44ae8989137601ec7f692192462425c4db4fed8f8a3adca0a93872856270c8108fed137d588608c89b713721aa430e963192d2)) (q (ReplayFast.packedGroup 6 0x627e8d29804b13b271c3e29710b1375af467b517fa2fe271471b89951c7145fe8bf89baa4bb30ec92e574b938e220c9655427a84e5d2c7f7541b8862271c8da941b15164af27b7cf751edd626633c818d1375625e6029591180d57664dd8c2d18725762c4ac9c708620ab495a5893888a611ac48c9c708c20ab48955885937a4a8cc429890b08f271cc239364b1231b244da588facbe3782c46c74d0ea63ebac45c9c706e66222c31cf1f1e36509447189c3079e618ac44c9c7088a4e02c43d38d2609621687997bb2545620e1a5967cad2726e43189692b103242489d527f8b6a49fac3fc9c311a64b4ac35c34b30d561f64e1820b1fbd61ee2d088f8b0f34e6cc3bd051244961d64df8fb10066468ac39c9c3041661ca9f1c07905524f8ac39c43125f961c67d691a920be4dfac37cec51d9e4712c36c20b25c961ae0198272b0d34f9c9f556239386234cb115867860e27cc18458659f0e3e5475258638862082c1b992fcb0ab26f42339854b0c331040c48c42ad2730546218c1f2d253e5e7c48f971d49617e4de84672b596176bba89b516be55ac820585b9f5e5a149a75859888a49d2c2bd71911e161564de80b3299141268249775966e583c59c57e3984230d4bf14f919f0a3e447525591ab225dd44de513f888a44fac29c445054e5d12c28c841309f3f849b957bb80f65eeac26d5e31a05612e2188373225628249b158498e8a1d2c7d75847945646fac22c6190c363eba8ebc9c123ae29fc9985843938221048b35841937a60feac8970aaaff1d24abf583d8b764bba749d11914e64cfa74bce971d264952ba7c3372e9d607618d881b303960ee4de861d253160e6b349358b06f342c8e88d0cb06b41546258c60b067342cb958d0cb06324ccbb889b6b05f0a947d64ebd9d7a4862c16d55f2d8d60ae17f8a1f0601608ec1192c6aecb12dc13d878aa4df49bcbb25829896e01043c85827a6a23abc98c5055a76e41529d2d3b7274948969db9224a0af4edc82b53bda76e4ef27ffd3b71ffd40069db9000a4434edc910525fa76e497ac12c4b70f21467e4e08969233d608e53192beb043564491790a51371607e4e08fb12136081498a581da43e3ec2c0dd0af255a18944dc58198b6a1b242f65817936a026407c9288b02b6054aeb8673238960567d995d70cea4712c09c217265d60467bf875126e626cc3e2834b1381603e49588fab01b4a341e783c6b01712dc02195690f1d60264de81cf218d601e058803f2605601643091dcb00726f423195acb003417c85957ff93761b442c184f12b295ff686a821b2b7a2712bfdc9b52ff301ecb50569d92665a72bfbc2ab0f922702bfac9bd0b5e4942b29c7d12ca55fce19d82a306695fc685f8fb92ce542964e387c521495fbe4da804529a95fb64e387d1258d5fae78a8f11096a5d82bf4d2671a8d5466627925d24d65462873c44521ce26eaa4ec9b5008a3f728ffc9bf211247fc24f949ca31f463c449944326455bbe25696eeafcf575c4dc55ad937a56b44fb94c8afcb342c3d88d0cafc7313460a939ead933cd4b6492d6a923524436889b4afc31d4c259878aaa9f0f4caa789beafbf27149a08a8526955f76420873d10715f6e3078efeafb31b442c1866eafaf37bc6f891951b864fb2bc5cde91bd62394bc557d5a6a628dc96b57d3a64659a6b3489b8afa326e4272862525855f3e35386ad13a55f3625685fb0bd95f2e2fc85fd21055f267e18fb2af8f1874afd57c5937607449758ec324315f0ead2924caf83270c7ef83cf1d973b2c97e57bfacb24a4a958d72d25615ef6257974caf77074490c57b99d624baabdbcfd922b15ed603796d2af3f1d64bcf57b38e8e21049b950058c4a4012bd8c4ef27095ebe35286b925895eb631086251f5d5eae91892b2af5315ac33985f726255e9eaac89c2acc70d4cb3157a58b024bbabd1c7472b3d55c630a9570af431d44862579f8a3a5d22bcec75120255e6e4e39751258d5e668da843125955e5e8c789c3120a26dabcac07b06be0bfabc9c9b506c2010498180c720054ede637973518d94f4e9e993b72f222fa29dbd3b717fd5e465f88bf3140a2f82bc7cfb522e62712bc6cd231a420aac3e489c0af1737a49f98deaaf1324ac4e25787a7f65362bc2c9c30ae21c0cbc1d2c1150a466abc0c5550ab63ecabbfd1b507e64b2abbec33d1d395dee19a834306722742bbcc8411efe593c7759350aeef1d1c438892d120623f27fbd6651fed4d364e1934d14d64b72bbac61f13715dce28b851b1f5d5dc647d8a5911e15dbe233813d03695db691796e726415dae91881d129c217b28a7c9bd229e4322996c9c1108a4cb2bb4c98f25915d9e4c4861512ce5562a63d4c713795d967b68fb2aec7583c85f882eaec33fcc2f4575f896a5d32baed231039e4d5abadc93321bd5d6649695310b4217d2babc92d21b55d564db85f70ada4b5aba9c9c50b0624b49a0575185561f144e0574f867e2742ba6c6d124595d2e0ab815b21355d263e8885d105d40fe49690dea56326f48b089f925614eee9dd903f1882310c61c8c2d141a30aaba3c463234e4d92ba2d6e708624daaba1c9c312ce466aba0c9b912ce51dab9fc1612b553e8e8cd8fa325bd5cf64e392bb14ce4afaaccc9bd027a5662822c0a72bc3583c99b55a7937e46bcad35449916a26ec89194251172) (q (ReplayFast.packedGroup 6 0xea41d39206af033f0cbc059b5acaa26d2ca3d9471369479e62091e7188566ce6208c4331cb0624c7259b1938e05842329846acab01ec0ef96549e373c8478d8f1f2ba949866208c432cda06340c49260b35f1d44ccd59ada0763782ca4c35d046e6522cd5cd0b0f563432cd4d6e7312944fe0b0913ea5f74be451592faa9e3342c68697e529e13fce7f999a78e2e56f27c9d0d530554fce47293f2ad7b6354b5e8f92b34b33fcccc58f3b1e626d2cd1c8410e8e20c2bf5c57d2fd566866ad8d5d062e0c7c4e8599f98ca415accecbfb31a1666e47a8a8711e1661e2729986b3333454c6a5997938e25a431292bab32b077c80c538589da4e12cc9c8412cb2407acc8d00928493a76c8f8e9d2609663e9d5916eb31b3a9c75a9110b31747d41958838b31321049b959878c265612cc2c12524e9660ecb18deaa62719cc9895981a2de3082813d1bb05fe4354813597fa31e23d2cbed16f273d4e4e1af975f136960766ad8d5d2a3e6072c3cd87927254146828922532f74e6cc199392b2f333b467f581d90426072cbbcd1531aa34eaac4d65f1c4a5622cbacd4f2d9d65ce6309054b2e345bc6108c34ae9b12dcba689b4b2df01ecbe255899bc237cc9d69588b2db5e5c47c596b938e5eb4852596980f64a42cb3c9bb088a4732c18c7513061659610d932eade726fc11b96f2a7334e64912517f815a01dc95b54b7a7aa597ca5b917ea963263ca585963874e0ea47d85961a1aa0bfacafc6c32a7565760e59288b2b75964bce5959a44e4fbc6f7595780e25b6aa01c03f012e500abb9d7731f5e12c47f5595591064762ca9c8852a0947662d59632a007073480151d3a3a64762ca8c9c50af623949a5594f8ad64dba90dd21b1f5965364b49570b2973eecb2c53e580624f92ca4c2b50682029c19a594780f65952771c9b523ea2164944906d1d663b8aca2c4b71fb93b8e7718300b28723b4b548830b28321643a88838b27f64ac9f3593da0da5b4ac9dc6a9137164e6ac89433137164de2bf9724b26b21043a3883ab26725cc4b789d2b2633ebca00c4f9280164be364925314c24a8a910d22120024e4c9368ce0b25b220c4c39420b2574e6c9c959298dea4c3ab63c0a70132583cb6389b49f0b0ad41a094069f133e247c29166b24f3c9c8b959258d664b3ac91c9b909ce3d84a9259218c22184c7d7591f937e0d04982591d8e0222aac8dc9b3137e493491e8eef20d96466b2a89b4ae1f271c4b4970eb22f1d1c47e5915817e02f498258c7a356631ac89c9c7055a612a909c9b912ea484ac88cc413132310ac87c57f213d64368638ed122c163f64e2871331f9642e36592c8a4fb50c47d956b9937a18a4b5c53b1937a16ac30e9336afaf375c6e697d71bba4ec2815c97b257d4496892902b24f964260e880b3218d5eeebdd89bab20f1c2ca9559059a1651d468659038e1a54aac80c2b506825132b19c73f2c6563fe2be92ee9ecf4a147d984a91ecd4ec66fa93b0b1774bf497c91b5317563f6471934aa0cf0ad483358fb8d02274a749c9c50af2239474958f98d861a8ac7bc9bd0b564cdab4cd699137163d64389418b1e757fc7ee569992ea15c4b4c58f1ab22058499b534391c64d0ac6eca5331b963be3a88861106d63b60a792b6b1d748bc9b258bd8e3a62f2c74c4b31fd5639e9139588b1cb62647d858e3aa3e3ec4c70cd5b06363572c6fc9030e7e23f2c6ecf1b1e3e636277bcd5b1aba547c77b9192b0ff270c380987eb1b71be438b934eb1b32714a12934922ba1c442bd8fb2b197632c7d955cb8c421894ae558d7887a54faa66d22127254e8646e88e113a563264e298c91f5d473e25a91cea8572214a154ffd8f2228ec3ca521d91c63ecaa78c7a71f653bce0e390c8ae9f26fcba789d125ca3bcc19a53b7a7d64edc8a48d309fa343544e2911914a63f42a8dc6750ce6534c3d28fb2a763489c9d993b121ea4494a8d521ba0be480abebc9c51bae3774beb53a5a7624492c4bc3e12b494d9e4e38429087a4d9abbac429085a2742bc6d78d2eea625c9d253b7af1a5dd4c4b93b7243653c490e8ffd274235d2ad4d8972eea56a28bfd17f299947e6c4b97752f1a4edc8fc5393af1a4e4a9cbd775312e4e5a9e3d78d278d44e6bc691389fab5dd47ea539daf1a5dd4c4b93b727394886bba98972441414ebba989720a54e56bba989727294e9ebba93a6a7335dd4c4b9398abcb5dd4c4b95e4a0735dd4c4b9038a0835dd4820503daeea40f28b7d89722dd4e46c4b9775272140cec4b9032ab0f625cac38c13185143d68bf90f4a24b45fc89258d5af1a34aac69d89718216346c4b8c0eb19f5e3469658cd896e44f2c65c711287a28ec3c858c9a2e616049a058c790ca6316258878aafa740d4be95093938e10a421d9362a3b3476484990d8b187271c9b18a09256963064e2857911aa3a4ab79d74f2de562feac88161253152be33994aeb17b264cba957d3a6ba4dbc8da97d2b17759a4961525facd24752990c12126414006c4b978d2eea40049c9989b24bd56268bf93b32b115e6e153979ab17312d48d291dcb16f6114afd58b5896a24cc2f6504da09a4152c59c8612fb962c64e389672e1d62be48288f8b15b5fdc3e29314b1573b248e258a99de23b3c7d858a78d8a629630794329d4341dcc064eb39d663a84b4b58a386c64a7ac50c49f1f65) (ReplayFast.packedGroup 6 0x25d42b89782adcb148cb72593190ba147cd348ff10c325c62831d06332616a4691a99a332866a2ad3ac14134e96a3e4df82850e7a1e84a72d4e5137d4c9635492c4b51b2104d465a6f936a57fc4e881cd2da55b764df804528d60f941b096dd1db26a1451b9a6eadbb26fc7d6874712120504b6e9806b4df26fc1f29a6f21ee29e49925a8d8e8e20e2d45c5250a4659647f09719269d6a264da804503be69cad42da85137d6a1e9aa935f14ca26ead42c2850e7a1e849935a83938615b446a92deb50356747d756d18ea25b42d3fc44113a148d64df8a7f0f8e3f848c09234b323233c4689990b4fb1104c515a7b8d52611499b5a79a7524a3ccce5801888a6002bdac9b501e25ed2d39c9b506ca651abe7c8cf11a2147c41a885710c6448cbe79a72b3df67bc6f45a7784026034d3ac1391f5969ce48b92cea82f010ca0b5a7186ba0cd2d37c04506c21e841425a6d8c3a1aa4d344f1b982a307c78d89b8b4d7222ca8252bda57a2a2c95d571d936a03c4b8e5a69a66e291496255e1834e5782d33cc4b20ad6996a2188f0b4c74d245299118b417578cd055a61938a21c4c6e542da85a26eac2ec9b3169a6172d2fcd19319d697669893e6a76f61dc93589b8a73b4e749db5a599372414cd2c5a5ba4b6338ad2cd26b30ed65fecbf88f0ad3b118c3e289c6ae0b5c1496850eb938a220c87552078ea2481cb4e5a57937627142c194eb2a87495caa19360b4ab092ccb25a53937e1cf43bf9326b4a333dc92d992aa1d726ec4e289890b0643acad894eb2a873d4caa1518f9d72463aa8dc7a32a35693e1209900b49b3c5c8c95695983e5a5282cd07b0c0e48fa964c85b13221b4c96452ab91f623d42db8ff4aa874cfcaa194891f655386a7092aaa1eb43d482c5a218e8e23d2a4dd49b095a68829fac6f527e9678e28f99e2b49701c48b45a49a0da450ad23c44520be109ad22d08b1e11690e12a8331245e5dba8b7d5c322dd5246b07809929216906ac8861d26c9685e4dd86c30c1e685ad1dc2b534754e5eaeb935aa92f2194a4b59b78e3a2194ade504da09a66dc9cb5a3fa0ae4ef2d1ed0d50e3a5e52d1dc35f1d3568e67ad948322cd45b628f916cb46f4224a1e84ab212168d66b2902cb46747d474d589f936a1b24430989eb463026cb7159db8d92676ad17d73b1a0568b66b3902ca707059c9c15a17937615dc3399a16b457417cb335a29a34e486ad13d089298a12b4a7d54d9a89e5362d12ca43225958f6a1b963d1f5d688eac891beb40f2594d035a219e7a17ba74dc4451d35687e2b4919ab43b26eccc2c44502ca6612d0cc60f295e4dba78dd3a33399411e30794af0c8d3f9e7f39046b40727142c19a02b1bb2714c6e8f1aa2df45bcd0c5a1b8af24d2ad0cd39f30f1685e8968a4329156856b4a9972b427180430189d2b42312dc2f75a0f89ce13d499a4ef59dea2742d06d03d2755682e6819a099a32634abf2d99931aa5f949cd966d30ed67f667099fc9de33bc410c8300b40f21cc7845a0590b25f72d01c9c513261c74bef5a019aaa35a2cffc07b2db567f6911925b33314cceb3492faa8bf2644a2f58439082610c51f9332a78f12a42f65043982a4002bc9c0a504a25e4abb6ce7d1cf25db27fbce791cf63fdab45cf0f1e265a2ab3fce771cea59fa9ded3bd20853ffe7ff9042a77f4ef49df504f9ffe4efa87ad0f5209d3f9e87a8fe6b19f633c9e359fbb19e3502c69d8cf1a7d4f4e9e998d2a0af319c82b58d197fa6342cfcc9c5132a11244dd5885b10a26ea771c8611dc561c6a7f9870b35366a44e34f8588ca3e12ae5ca632b95648ec9189c0ae8b5d144e35747ae8e271aab7d7192add503eac8940ea2ff45fc4da54b18da652c2c97d92f137965564959954b1b721d4c6d5859b0b226eac41d883137d612ec2589c6b3ef147cbe3573fae7e26f2bb5c1cf2ed552ce78994b2a9fb3a14a7e55939e263c54ac94f7d9efa2712cfad73503794896b9a81beb30f1f1ccc353e5812e4f92bedd7db13795ce6b349738abe71d04af9550b8f96542a811d669204562a675a98a8b3bf677c91254db87420e8c83652fba5f6270aad1c8412b45400e4da95ff20062742ae4c9b52bfe5722874c9bb0c4e13ec36190e8ac8f26d40799646a91b1294a46578196ea2dccbc094daa7434e846f559f3b30637cac76c9bb136a077c03d98ed30b15796af29224b3e326ec22292eab307660c6f459ef91ba37aacf6c75111e167ae36190558c1e1a8a973d2191d4e4b9ac85c98d321562f6c5e89c4afc7312c82659cdb39a5f8a9cbd39720a967a642c94b4b18f1c74c6359e7a47e2012cf2c4312d5d678e42e9934a71715fc9c558fb8f3e12b43cb51cb9882310c8e598fab3c345bc9d159df982a5792ceec8410e8e20e2cedc4af0bd1676643889c2aea727144c9871b110a5d4acebc9bb132613f436885832b29549ea93902cb3ab10a4aff59d3969a4002c6acd1731a9674691892c4b2931194ca459cf8a465c62c7cc5b531f16736cdb8c4aa4fb26e47c795cb1eda49f2814d0d52051552e430954ab3974224b5657eb8da25faace4c4ad0bdd671e41e885510716716a21927eb3872dd45b9855d0abe447ace0d829256d66fe7d78f272ec166f6a1794611f6566ee4ca89893373271c15a9846b32b66544da59b7a4d630b2903c4b322e5451e6f48deb228e))))) (q (q (q (ReplayFast.packedGroup 6 0x5f6c4dd4ec7936a01141f28ec71f625ed4bed89baa64f3b1476092fab52f26d48368fb100d65b4ad60c9b9249e16aca07da8913761aa4cf589c52d5224b4b154ec79d9a4bdc76390559d82054ad4ec9b5008a6594d4e4ecb9d964c8ad02c7bb34093b367668ec502a55e9684597a4b3a35354ce850478ad6411a927c51f249e118c4dc86a931ed493e927851f2c2a0dcc1f285ab13721aa482a9a95281e26ec1e789bf3582668a927c51f2c2a0dcc1f284610b560ad44dc86a9249e41548229a69281e1a8ca4089bb234248c4c6b81b734fa0d74bbd515b937e1cfc8ad59358b5626e4354993508c669a4d4b5935936626e42b883e52c2a0dcc48286a925aa25d4c9a9327137204f492790250a4646e448289b90ae21aa479a897528ee3dc47d987012ab222aa993c3c7079e26fc3818841093a1d1c99393ff1e6a3e54b6484e7208e6a244dd53ff915646e42729212aab350944e25935937225d4354961506e60f9428f9055352a5ccc35189bb079e0e2c35d89c5137e6b04b5788710e064f7cc9a9558a583025c9815785923226fab0ac5ab13862414b0a9785136a01144dc92c10c1e26ec0ef9a7313654b064e189b912ea15c435494771e6a3dc47d9870125822a144e2561593862414bc289b5008a26e4b0a860f1376077cd3989b2ac2b270c4dc89750ae250ec8ed86a928ee5b22bc2c9b90d52270c4ba85712f0a5f44b0a85a90b4a24149ff56159372270c35497852c2a139c2b88905138621e4b8996c923b55e164e189b912ea15c4354978528866b242d485a5120a466c37c984535763ebad64c9c3138e5e14d648f9f138624143e189c713721aa428f905513761114a0789c312ea5e142b8906f2886466c3ef921323aa61147da91a700f2519479a97e69f3f24144dc86a90a3e41544dd8445281e27144e1857120de510c4ba919b23b61be47cf86a3308a3ed4c3f8f35234e139c03c91d52fce519282ac6c520a95e164e289c310e216ac4e189052f0a4b3c4dc86a9138e6b2428f98a7137663c44e18975138a588c2b8919b23b61be4c228fb51f3e4a8c23181cf20c261fc79a812509ce60548ea4f9f91a2233c35d86cf1f3d5e1696789b9138625d44e39ac90a3e2714bc289bf0d520f943519ac534d21aec23197cf28e66a52967c9b90d52271cd64851f314e26ecc7889c312ea15c43e19ac108c64a8cd3d86bb0d9e270c4828a7f138627148ed92cf2246215c3ac8ff0b593271c4e189b912ea1184d64837d06fe2714bc289bf28de26cad64c9c7056a26e435494710b5669a4b0489bb358f147cc53587f9e6a61fad62c9c3137225d435492130fd25a6ab11c9c30e02588aa2ed45d22a969561599a54b40f1f14d035ac3a2724f22d60c7c526f56afe1e5828b249951be1ae82b528dd6af60918fb0a9133dd4d129488b57713949095ab98d5215c496b54ad838e52b2d5bd23534716ad6a9885f4ad1b1d6c11c968d10714bce14892f2a90b52144df5ab392ea5e12d58c6f92d356abea7781b49ee326e42b592d71ee24dbad56c56b3431441e2c09724b0ff270ca1292dd30fe441ad55d5a5235e4b92d54d6c925b96a9e4e3861d21495e164e189192f096a96b8c98f4b54746acc7a5aa1ab224aeac51c44731453b6676c89c7138a1f144dc97ef938e1874d4fc96925793e7e84097ceb26b26fc48489bf108264d43a38857264e23f47cf911eab3f04f423383c6b523270cd4dc90510f2466ab88c9c70c3a5c42ce8d9d1256d3b662d58ed90eb608e41279a9b06e626e44df89b310821aa4d489a890a3e567cac8861d0c32186c9b99a5326f6118c951559f849e147c1b98239137e21043ad937334d2567c3e4969d2c116a464dc86a91db2093c11c89bf136626ec307875b352226d41b2946b10825394d4f80992fde3f4c4e291fb0f0650b43488ff0b53f5f6c4dd576d822e047cbb65a9d936a5b74d3a923100ee6462d48c60f0a3e1b143515a9b937e26e44e1897512325e144e25a97936a011435495e1332a5f6c4dd4ed98b563b644dc9a970c1e26ecd4489b2b52f3b644da8045352e118c4dc86a92bc26654bed89ba9db316acd4b846313721aa48615a77920223f2b59c9bb088a01e483596b3024666347d85a53a3023fc4c28854328896a4e0c095a4b5332184c468ff0b52f26e4a359a9728860dcc4e189750ae224148cd5a97b52e26e4a359a9907ca6a5c4dc946b138a6a4cd2995910c3a51c4b578edb057a0e24d3a83c6b4a7147c2d586a9352a28541c489bf33465e8cc7b940f0f925c2ad4cda99138a694c0a0813934ee417ca385a77936a0d9402285ab0d525b749189a7700ee64644d95a77828251ac1f29a7534ee3b64d4d5a53a8d60f941e3954f142a26fc42089b334a66a244dd955d35216a6e4df8841351d5b7609e92c4b53326e4d4989c4b52f26e4a359a9728860dcc4e189750ae224148cd5a9786ba0ad44dc946b07ca16acd4b83e513721aa415a94710a3e6a541ae946b138a6a4c1e489b334d2503c822924f234206dc0ca954134fa5dead4bc9b5008a6a5c4e29a99056a51c4354813d31ee04e409e89b5008a16ac1ae8827258a26cc918990122fe5b72d4cd481078e553c1e68a15071226ccd449a31013626ec19c955d246a653484993630882400ad4bc9b935262712a37d46f06820cd2d4ac3c7027a63dad49c9c3120a) (ReplayFast.packedGroup 6 0x3ec483680371fb944a69c1931b26a23eb47758fb1230644a2d75c46307f2103c4db9ae125de57bcbe789bd13721aa430e9aeb1d6a3a9c7588ead263626cc2ce90972bc248c4d669288b5d726cc0319368b59b47d4afa5743937a1aa430e96b9212e48c49755785a8d6081410497852e855f3e4de89b90d52187428f98f6abdf26dc23189bd13721aa44da851f0c3a63da760c4071d82118c4db89b908223b244de861d2bdd6ba64e1820b2f814c3683689b708c6507c7d88fad230600dc986913d2e6a6ba2977c463137a4bbc30e89b8a5df4bbcbe7963108c626f4d7084612c9a26d43a689b7080e1fb43f8998b269e6b3403d9ae9ad7226ead73d0af2c6358c44dc57cf88c626f4ac589b6a5df26dc23192ef137a167499b86a913714bbe4db84070822118c4de851f0a4659644da944b25de3f644dc86a92e624b1432c9231137601ec90c5ae5b5a626e2d71c463137a26dc2ce9ae3218626d47dd840708226b9496293370a4a148cbe794d8b5cb18744dc5ae3936e118c4de86a913716b864db8463137a6b8435489b8b5c3118c4a887d70fb249444da89bd136e512c4a6840708224b1499b90f32c263f6485489b8af0b5e144e154e58f8a270410494e4b5bf26d4b328fad007e3f72d6ec4b70f156b6e292852335b157e6afc85bb0b7a42fad6cd08b1f5e42fc9c356258fa25892d6bc06f24316b5685f9766a99f01aca6753fb92ce4fec4ae547380e201dca395511aa2226d2d25c9b501e2692ad69c61d0d524852d68c0771fed6b3e03b9310b59b435438a982ab59701dc7fb546fb04e46caa39d41f1f59587e4b387d12c3d494692889bcaf9f3f648795251a89e4942d62c6b90d9648fac0ac9b5137601ec0ef998d2c213dbea3b8f6f1f65629e35489b6a9fb6264a7e5605888a581285cd0b9259f2a24479587f937e1cf48ff4ffb9fca1274b1c4ed99db21ecc7fd520386fa480a8eac92d11f1613eb8c984ea0df510cbb8892d13894c76aee96faac972704b25931caa33307caec8c3b2a313e7e7ec85832431466e7428e7f00e2426c1825a03938a24dcd015ac990b21d4438e878aae273ad4756931cb15f3f8cc574f95ae6a56440cb9336a7ff3ebcaaf9444a6d30c4403880f126d1673610582daaee746acbb95391a0924ed45f4999d18424e44ce689b8a0ab271c3e292ba9d9b26dc2ce900ab4df186c9564f4f9e9e3d54ae65991936a5094cc884ab25496a5e273935ca09b4e548265957936a03c4cab55e5985a57929d0d3a11bd16a764da8b5f2ad64e9ad28cce134a150fe4e087c7287d5b761a289b2a86b1c5ca1a540f938e42fc95d521b93721394b4c56b3a51e26dad4acfd30a7e4ada762cecf1d8a4ba2cc6c9bb024649d2b06c9c70c525832d60c9bf067658027d4c98933f226ec7cdc07b237546f64e387d123794a561519294afdb271c4c397eca9cb5d4418691c0b263426c8e05639ac7226fab46d01f1072694e3a69658ab8b127cae2524fa49e08e44df89b934a6510cd53837335662712d29c9b9138a473492782391372093c4df89b30eb62104d299373351226ec41886a927be2714b46960f0c1e64c437a94e50b563e6cd4489bb0c1e26d402291f533a23f4c2c186c3285a495c7d48ed8a39b271c3e297eeac2b25a4d2252d18b8216fc9685ab3b566270ad29d24f049e08e44df89b913661aa412682530f921f143e187c72896694c92787c70f86512c4dc86a90c1e64c4cf55a5393766a24a06851f08c64a8cd3d8f0d34a564c628f99310a3e26d402285232c1e512cb2c99d11f725852c98c36513693b66a6987b51ff55c164df89192e09585603b9296a49f493c4e389b9138a1f14bf755a38e7a568a763d4c1235624ac47e524f9366493c76389b90c1e6a244dd4ec79d8e493cac8961506e63b641f299310f92147c15a89b90d52183c30c861b137661444df9abf079e16ac92683c72e320a24146828708b6118c22a84051d3a4a8c018923120be04948e65851908246049b95931a49e5644b0a83731db226e4354860f0c32186cc9a89bb0a3e51c4230846308aa64c48c098510b526b02c98c9bf357e0f3c2d5924d32624a8c144828d050e48c422291cd0246416c039998d25d53b1e09c814120be493c7639a95137e3b64b0a83cf249a0a1c1468fe3027204f40a0924f2b220dcc28f89b90d52183c95192312d6604f49278fe31372186c90d9615249e26e41b9846128e1486e3549930ad675acc90d4ec79372183cd4489bab26b183c4dd845b08866902d4ac1390282417c7f1813d249e5854d4a9ac11372183cd4489bab5830dcc28f92a31372186430d9a5308c251c2d4ac6a91371493e4d9924f136a26e43549a952c1e0264c7b5a958b566a54d6089b90d52493cc9a961506e63b641f28ec71372493ca074ec7937e0f3c92683c7050e0a3423183f5258a48c47635a95b582050409c905eaab30e741d095feb58326e4354961506e60f94d6089bf079e16acaac960f2bc26a52aacdac1137e3b64b0a83cf249a0a3414383e506e616acd5f89b90d52493cc9a9559358226fc76c9615079e49341b985ab357e26e4354924f326a5b749189a9d027a0a241468287136a0dcc1b58275265e69d4d4b97c1085210b4d3780752fb626eaaacc3c708b6118c96292311d8e0a244da80452eea556482d8ecd02aa415497d5559af6a)) (q (ReplayFast.packedGroup 6 0x26cc4dd938320ee500c7d6966903be26f428f960f13860f3c10092fd265e5f04773906d247a5cd44dc936f29fa3ec401c8fdcabd357a48ac8fd924e96b5e4dd81df080e1044a0f812535ad42ae23199cd138226dc1fc90ab35c9485e317862d0c52596480a9217346626ead72c9b708c626f4d728463137a67344e089b71d520fe47ef89c5136669142078eaf2cc226e2757c463339a27044db8eaf28d63aa42038411137a26e4a9286a9204a6264961856535b26b6c9bb94531fa65efa7efcfdf2cd258c64dc86a92c613abea358463137a26dc4d994031d526914207941f1f5a3edc4e28eaf136659844dc4eaf93721aa481292c30aca6b62d22c463137a26dc4d9940307f269148578eaf283e6b4cd2290af08c667344e089b707f242aad69cea91f5a3edc4dc9ad30d5242b481296690aca3f7ca359ad9138942ae7dd89bd1372461430e86a92cb21594b185a45936e118cd2289bd13721aa49d857bf8c9651928c2cfbb137a26e430e86a9204a25a48c28faf09ca5f4490997b7acd257a64e182011fbd3aa623189bd0c3a26e2d22c463137a691430e89b8b48b67344e09a4512d226e2d22c411081e6b8451689b708c626f4b0796671366500c2039a452c1e26cc0788eb51d5248f4a3297352d716916a0f8fad20ee148c28f960f0a4a69147dd9659040257a44e197b724e9691699782df05ce2714d229814abd33eec1009659138615f44409156b39b6734a0f95e9137e26cc1a5919707f228b4bdf8fb720ee42ac4e1887313895efeaf489bf232e5efcaf489bf232e253c4db8463204a26e2bdfd08b138967364d980632bd226fc1a59197081e0fe418899cd138621cc4e250ab937e0f3cb228873138957a6d7089b7080e104423189bd08c257a4ac596511366253c85589bd2d725efaaf4c46108c626dcd7089bd13661cf4af4840f07f2101c20891af1376077c93a998d00f60544c8c91f533164a4cbbc960f34915efe4dd927503be01ec4e281513232222c44691f52f7d59468cb89bf35d659a4d7089b7081e0fe4203841108c626f423090af2b1626cc02f89eb00c626e4d69941f0c3a159481290ab0e7a5944a6c91f525265d8cb2c8fbb1f5a270c4db96b9293226eaa6cc46108c626dcd709197137e26f485789b3137218748559aeb0aca018ca0f9ad300be562cb34840f07f2101c2088a2d0b3a5ae484b963729b257844dd92312cb2438c74d807b05925844c3792f6a93326f430e90972462515c879807b2e863b0c7d8906d006e3f72871c73d10b2438c38a9499269d433e42c90ceaca30b34cc990212ca153664de861d13665ae484b9637137648c4b2c8fbb1f5a0104ca35ae79ace5b328cbdaeb2cd226dc1fc987d0ae226e2760d88d2bd16bae4db8463137a16ac23189bd136e6bac4da9a6d13716baed759ae1136e103c1fc84070822118c4de8461145a26cc76089bf232e42bcac5806300be507c4dc9ad30c3a40948559ae726b21674b5c90972c6e57844dd92310a4653647d69785359a062403d9742af0f210480f50ab937a147c949854528a5465e7608463232e26e44df89b7123226f42ce861d0d52425cb1b8967204a42ac96b85230bba5e1c37b964111563e2c7b75197a32e3b044df89b335c226dc20783f9080e104423189bd08c227148c189bd1d6a593c8778f151e263c3c3a1998b23365894c94946b2e2543be87785250e9220c28c1d1831fee4e0cb17518388c2118c1fc840f136e6b84d7589b31d8226fc4e189c5230626f47dd820321de1494ad087492131460e8cb8a2d283e3eb48c18fb51d9e43bc97b8f151e2651acd6c5183a83e27148cb8463137a26dc76089bf13666bacd70840f07f2101c20884612cca3eb47da90ef2306252c4c489bb2a2e1d0c0b6816f35a25de4cc590e32375545e87990971371460ea0f8fad13665994d70840f07f2101c516874323061d0c4e289c31d065de4104998b25ee62a4cb195171d49460e7d8906d23064c1caba930ca9b3270c4db859d1f76080ca6c93230bba553c96b51afafb626e284cd77d26a143be4de859d21de4264b2c9a7b13716b464d98fb120da00dc8c19ad101dd465e23189b7080e10444dc97432fb601ec4dd530dabce4c32d68d5e7260d3b064db84070822118c4de8ec1127e252c8949ad11372465c4dd807b2e8558ee4dd807b28c944a6857958b25856b4620889b31d826b444a5893f069626dc20783f908c626f422d8a2d13721aa48f698990cf2507c4dd90770312063c0c291292fa258ec16d91af1f764cbca258ee52c864cda8d7c9b3069659947d691af1d665be2b1dc9b303fe0814b328fb120da58ea8d7d07713660d2cb328fad2df200c407b906d235e08141395197937a465cb5c4ec187f26bacc3e9ae108c626f44dc94138c3a504a894c9b306964d440ff9128ac87590c7d85aeb93666bac76083f9081e26dc97789b908c626f430e95ef2f0a3ec48369ae3283e599481190fb03865f3c354845535da0d2c019963b261242b49128fad1da26b32d76c9bf2bde6b8cd75941f2cca118c1fc840f136e4bbcbe78ec1137a26e4354861d2d72425c4dd923135da118c4de89b713721aa4b5c89bb2bde6b8cd758ec12f9e103c4f5938308c23dfca0f966535c257d487191f51d360c349865aeda25242bc8569ad31f5a270ca2b9accaf0b5e1418691c0b59b) (q (ReplayFast.packedGroup 6 0x56aab71c9bb329a26e2977cf0d1e1e557c4da8525137a26cc7948f272c1e55444df87530e3a21643e88fb525de5e84120834108ce220c4959ac911fa1e5cb71828f2a9e4b84926923d1db6270c10589c1304243ec4dd807b2b56031cb7050fbb29a26e2aa8c7532aa226daafbd5f72ce5408e2319716b5c75b348a48d64abdf0a8cab352ef8ea6220c495883b1e5223c2b7cd23103ae4a82a22c5a9288948164e3887924095e9e8da84312f4d47562d091d4afbf67e4bef4eb38dfa1deab21c9b728964b52986d24f136d4c1e25b95690f156b064df824135813a962229429217e271ad3fc43b34fd6b468da8431281d4ab627084eb2559663e824998eab5356a44db532da65a51ac982539186e627144db9ab31371621e4df8239310d52ae25b84b529564adabb9d3d3179e412a76ec9c1136626fc1a5884eb55708e4d555ab7b56e2702770cee11db96216b629884a7ff46049ff50ab8e7e42aa826d04d1371690e12b9a429fd33fa4bb952c3a58626f281cd03927214c7673b931caf4b3c34bd25787a0725e1a7b8cf71136d6006c0089c6b43368644dc58c79e16631aadbc373288656dcc405ad7b5ae270a7d4c9871f51445688a89c4a86b21d4a1a587b926661eab28c8752ca1610630a860f308152267b59488b4db69b44de5abf84726afaad1c7bb2b455db673a976cb21724d4c8559298f7a64a2c96c7bf325944be4e3912f26c95a96b5289baa5434a844de5a078562681aa67c095299d4da60319368aa2f0af40b5809f2a8956163ec9584b44b26ecd129360a4070aec9015a95a4626a52b62d6c5137969a6d3489bcb4d71f2cd3554018f825002b45c7d72d1569e6d3c89b6ae2f5c5c4e34ecf8b42479284cd2310d8a4862a0ed797259d65a6cb489b4b3ff67fc4da58df9256637ab0dc1df2c36507293bd9f9088a6272c21d84313815ebebd789bca26f44dc12b832f065a09541de940d24ee220c4e25277a26e09044df89332c5626dab17d18b212144de3ad832d226e26fcb1789bd2882090c197823d126616d48c8940d11062712b17c933065e0cb43ad962f226e26fc93b8883138958beb04947f232149dea3f9276a26f44dc4db4ff79212168447a571390f262c2b12d591236a250c95a51fdb3f247f2cfed9fd137d43be1e78fd69d7b249c7e450ada15a270275fcebf1d79593e4de86a928e24cda8c1d59133f2252c9b25a7b937a16acd3d4f8bb4f626f2d66cf2d1f654af695e89c6af0b26f4a259a7aa69f07ecc0950e3926658caa4ccdef1c46639abb1d1751f655366a359350aef318744b392cab3174e3497050ad83fe4d42d69d4ff25354fc607893f0af7f270419e805f26a14b0e0e894ff218d626625989332199631e49598c6b3c71eeccf14fc5839a03ec7e24eaf925621c4bb84fdf80664c0276ec2031dba46c28c2c88323093aa628f9a3390c23fc2d72c92b2d5267b2950d2a314c24a82967d2cf11e95e26a2183732f125632a7ec311263548f648289b69dcf017cb3755e9938615c44b3943aa05f26f430e902534f567d6cfa902f0381485e4de922f2dbe532abdbc9b90c3a26e42b886a92e815c26b848facb40f017c9c1566793820d2c019981eb5af15c44b392dcb0db26fc1e7986cb363271c15a99b0a8e726eca69860f2859541e2d59506b5776aec4dc5a4593820a940ff9314a30b24ac772c7512ee139f673e8e7720be111417f554d923a5532d1dc9b501660d7c15a89bb03a25e54d1d807b1d2a3b94caed7c51f6162cecce928f136d672e39e99cab31f2f844db8bcf251e663a862c8111026274a8eac87123a9594637b930eab0b18acac251afaafe44847d75197938e18544c4908cb5c326d407b8359251167364db8463137a67344da851f13721aa49d85073925a220cb1559cd88c626dcce6963713716bae4e289372fbd673623189bd339a18744dc59cd88c626f44e299cd136e1674d7590730a466234d7091970a4a422cb2c9903126e101c20893e1235e118c4de89b7080e10447ec90f3340a26e28d7d6ef13721aa4ba195d726dd41ce3169072b5d7118c4de83f9136e27148cb966935d615944dc5aebacb24084d6d519788c626f423085250a46271484589b30a3e583cd7089b7081e0fe4203845508b628b44e0919735d626fc8d789bb2ca21cf4b348f7f068e579c8628e9b058a4f84187982b21aa62cc4e1932307926574a9a565188c60fe44db89bd0a4a148c4e2908b13825944d75840f26a251acd6d856513716576aff995cb167159cb1e5a05937a187484b5787a72265ca855cff512125d6ace6c46108c61044203840f136e6b84ce689c1215626f44df97872c1e6814c5989b32fba47d4c0a85230a4a2714d3596592116441c4dc50abb39a27044db846321560fe48c299cd138211848559a451366500c207840728e6507c3a88ff0a83f47d442c8304a15742ac857846108c626f4ce689c1136e583c4d9941f35ae148c28f852528066b8420783f90822655cb3391f51f725a343f49ad91389507e2319ad7215667344e089b7081e0fe4208941f137a26cc85794032ccf18a4291960f0a4a599c7d68fbb2cb2512c4e29a072f6e5e92d6bc46108c626f485590af348a67344e08a2d136e26cca019ae1081e0fe4203841113764e0cd6b8fad1f76485cb2c95e9137a26dcb2c8fb91dce45647ec92749dcf) (ReplayFast.packedGroup 6 0x43be87789beb6e71a444175347938a4d1c544934ab6e324cc3a888f4b6df24cccd75b6d8bf64caadb5c6d109fa5652db4cc39189d3ad636086db13a55ea62bb97a8b34b33dc92d99a49d4f3a9c75a8304ae0324ccb805b67b672270c4e296d1136d6d9635b86a2a81f1d64a07509993761114bdd52a9a84a698a872c90521c9442e482910aa54b26d495292a91fa64262db0c9892f755f66b0493651376160cbef55e9936e553c4dc95e92f6d5b264e189b912ce26dc48296e30d525b22897c9c72c12288c8975afd84365042c58d9f9088a4b2ac60c73f346d6d36897936513821f24bee5aefa0ce271a76dc4ab1db56d6e4dc89b3014e02644da885d2c1e6d6c41787590eae6ce44e189c501466bbc4dd9b4d034e068cc22961f318226cc0539b391386271404c89b510ba583cdad882f0eae1d64c22961f10e262c4d7789bb369a069c0d18445225d63064e090631f724182daddaef13766d340d381a30fa24deab8bd717138d6bbed77809913656bbed7789c10f766d6cc60960f136a1b1427e885d1e5a41ec4e28993100a1c4cd7e97d8b5df6ce44e189c510e2271449681a3034e6d34d779b61138a160c99f5b61938a6d840d181a7369a6bbcdad98c13672270cb0788d336ca02644d95b65936a1b1427e935735fb26d427e86c535f96d8e7988794b6c36d6cd9c89c336c22714b0f89b8b6c3068c0d39b4d138e11148975b5f9f6652bc27a866eb5fb6bf442e8f5d35996d764969aa4b6b7183c4dc58c1b672270c4e2887131816d668579358b6af26e430e91ecb18363044e255f59f5e4604afa5b558dfe3ecada9c3e7253d6d3e3a89440b69b26e4a219b4d0c32186cda789c52e326d22969d2d3149a4b7ada8c833150620c2da7db4d0c3a271c1bf837d235226cada6c9b3013226d4364960f286626da826cc15209943168628d5cb18324b4c6055f9925667b2bbfd9f92efd6ce6d9c80a713656ce6d9c89b5013226ca91ec75124796ce6d9c95f9138e0de41bd91a9136557e64e29b391366028c04f928d0ea257e2da5c9c5343615e4d7592fcb69316d449688f0abf357e491e589f896a627aac9c88b0e2e564acf2d9e5138d6d1e35489b8b6172424d855b39b67226d404c89b2a83b26fc10592e530da5072be3d797079e23e2d9cdb391382069c0d197c7138e10c4b5757c7ac1e26dcbe389b8b157048cc555b4388620a9cda15b45879e0f941e35b43888a109ada0c9c1086a0c8c98f5b3f906620d43ec9718b67b422cb8b50dd8e7a4372d9cdb391365643e30c8887321d6cee0fe9812b673029c04c89b5366f1d447545321822e4c82d9ac7591fd56cce4dc86a935756cc67e9807b136a1b2428f94e09ed33c2c786988d10b21e2a7b2cf651ed148e6a359669113648e44e15b2f938210c4ab954fd9382018ca7e4f699ed247b279dd1a5254a3cec7d95b2da94e63fab21c5712c856cae0eb813d013206e40da502f8fae1f644de944b205d6ca64dd812530b1580e4e091b512ce580caf55b27b62661dabf6d7ed13896c961938f7f26e55f9667f99992fca3432d89d91136256c8e2969090b643118c4de851f28a5459e04d960f105d3d6e7ad916710323ecad8fc6c924621b0c80c89bab63b5b9c7d6905f36370804cb25b199fc2664a92bd3611ea6495a7afc9b5096a3d7a9aad12d23064d52d8bcfb32a623cc42f75705893a5c12d8ac9c710e662c2d89d26b2cda26ec7de98611f616c464e188712d356c3e7859181288962864db98a1297d686e4729a1a9d7b1ee43038ebca62715ac9895a0fa95e41ecd078fb2b61b139c99a5929910a64a2d85c74736016c2691881d729d96c1e27a880d1009632e06480c12bd545aea17946122d6632ad82c9c513261c749a558f98d525aa4c7c531d814600c498e5b018b564b3ad81db0324666c043ac92ceb60722143ab88fab60348cc8b988f8a2770f3c496913aa64b183c9925aff937a5644c9d9a68b5fb26d427e885d0d8a147c9575afba15e57aad7cc7570eb265aa940c5a1125a23e2d31da6313894c2e98592812809536ea6d95fead2b05844dc8c152d293bd677d8ef4a67b06e499e513baf2e44ec4db5419a3725062d7bc9332f9952fe4db85a12a6252fad54c9b7138615c448296e324666aa2d7ac1d1328d6bce42c87bb33b9432691886c3219145f64dd99f922fa5652d78d49321116bbecfc898b225d57d6b4296509da3422cbf65225938e48bc8955aed80723f72be7c2412b3d5b861b3928aa1f70f741f189d09db71e7c848595d83ae0a9c231835f3486559a7d4d9f913123ea48cd995ca04717fc80856e3938615c4482943ab27b26d40e8993ca2671d44899572f920a5cbacc5c92d25096766bcb92cf11fa0f3ccec55518932129c7f557b7936e16744dc86a9079e553c4e197b70ae254c496b56c9af6e15c4b649ad69e531f4442c87531e5220ec4418f292aa226fc3a985b7247a4df47bf871d10b224ac47e954f0966662a91ec88325df24ac478598b937e1e2c3cb8feb051e662a794d5510ea63ed47878f0d2c1e1494aaf8f271e524bbc7bf923cae2f261cb8b8a63258d5f96ccc97e50f4e342ac10d23103ae514291ec9bd136626fc38e88590fa2220c4959ac911e223f43cb8239051e553c970924d247a270c105820113826084b7189b5137a1f4403d81d12da626e406389692046)))) (q (q (ReplayFast.packedGroup 6 0x6702af4d40b28d626fcaf4930aa153148c292908b2cb2513c2bf90a8a827148c292908b220a584ca095b7f867a6dfae03c03922895a364419b4eb80370044d95995936a0114cca5c01b8025964b469c07380a147cb079a5335b6700c91c89be9dd708647758300aa7f17c42f784b7363d700e4c489bb12922a2ca1a9c02a47326e44c38989137626d403d99f9247250544e183cf06e62524ce68989137626d4dda946b1372252ccfc953f1efe20e4ba1840120425f0497e9669136e58c4857991b1d6e518ac8dc2bd136a01ec83b924d32363b8c0ca965cae8726244dd8987137226d403d99f9359e5d0c4db553f931226ec4c389b500f667e4a9f89c3079e51accfc8401204259f475b9463136d54fed679743136d48e64e082a7359e5d0c4db565da4626812ba1c9b5340a5d0c91890f31d865842d67c9bb136a01ec0e8996f2c21518e8799b61340959f615e967d20bd5a36e029c010a3e26d44a4894b23ea0d7cb2c9adb2d1a518c1538401138240843f496692c6226daa31c51f136a0d7ce00836535b651ac4a49a5323ea5a34b2c8717380e7014ce689b9131226eccfc960f28c61c5c4dc8989137601ec4a5893f151667e449b90f936c61d747c689bf2bd26b3c7c689b9137601ecb2e923103a2425c4db565d86fe26e47cf91192cba48e47b75acf93821fa4b2e935d2bae6fecba189b6a8c7518cd039acf13822104a0a89c306e654fc213842d136a2524af3836506ce47d44c489bb00f624dc87c878b096e6ffc91881d128fe26f430e91ad25896ffe8a198f30182478497154638a3e26d41af8949380259647dd9c052f6e3eb2e03c98913761064e0299cd3802147c4da89491516583cb2c9c0706be518cdda956737fe26fae03dc012c1e261c4c489bb0a3e26d4e0296591f76502c5458949082e100c20c816502ce6b6c49b9a5333f25edce03954f37496ffea8289c0abd30f3caf45c07a8d626d403d91bb380e51ac4da807b05fe43548dd830520ee6ffca1a875f2f8260a4a885bff806226d403d930b249a4c144e08f7f06a6505441c97c125fa3b8cdff8efb039656eae03c9bf286a541476589c123366ffaaddc1e12b755edeb2c91f506ca694cd6d87172d1a579c87c946b0eba3e344df97b72cfb41dcb3e5c05b802148c2929b82b80754144e19beb138170064db912113716ffe4da8fb120da00dc89e5bfd936a0d7cc0a5bfb937607449f092eab7f36734bf7537b8f8a4deadfbc9b501320744bda5bf591da6be2df9c9b50132591a896c5ab34d93dd67b58f75225964c64e082a732616fc67f292d4b6ef270c4ba9b76b1d763ac4e35b658c1e1a94db25b63b6c61e2adf7c4e70cea203499a5b6bb6d626eab4cc9b909ce5a62df6c9bb0c1e1b14a1756bdad7a6662df5d9cd2ced523ea479a38b7d3271c15a846126c56f9e39e87d728695ad6b5a9751138d3d4e4da809920da4532b78c9c7056a5bc2860c93713764304ad889890b0653ac7a99515224e2332d96cfaf0aca6cb2d75c58335d54e6ec229b32b1ab6664c6a989b27356f961a09a30a1d7271449690eab7c726249fd5409a812270adf0c9b50a3213dca705bdf90e247927e4c8cf1f9150f68449091126e12b4a1e5bdda7a641249da5bdb848211841e35bd98e2e2712debc583138958563e29614b7ab271cd538a8b31396f4e8da8431232e422c4e35bd188ce581ade7d7cd149e5bbade6d7350d524acade5d3b3244e4e9487a5bc9936a0d7c9445bc79e425f9ade2cd5b102e3572b88c9c70f7e5c42c07c751301d6f0e04c89bb03a20584b02807b088a0d9410c97c5374e6efc7d85bc183c24a7addfc0f3007603bac33d0bf21d963fec7f8faeb753257c4e9556d8b6e1d64ab657f7afee1f14dd49866aa971d44aa55b8d8ea26e32ddecbe1251e6e2adddd519333d6ee660a9518a2e3240c37b9170b76f67e420392c69ee73dcc7b585eea5534aa44e25bb5a26e6402dd9d1bf145a42caa2fd4d31dd2517add8c8612bbd483e4c48615110655749075bafa3ea2184c8c52ad8fb24ab2dd6d1b512ce5abacc7d98f273d6eaecfc91beb15762ac4dd5ba9861a2702d3ec3e734f96e9e4dd80731d4e4baadd2c5b5125a23f2db0d9f936c1470e3ad97970762470ac8bc5b1322d6e8e73e940ab74316d4bbb585b8e36616abf0c71d126e5f82862d0c51ab53da67918f68b73f21cca0953c38b5626da773c2a71f5a48bc77353c1a7824f0cc4d8d02b73b3054a8c5b9baeee270a928c4b5126e16bcdcc944eafeb5fd425a893724a26e664308717311a1e2adcbc4f722e55d7e49b975e9cfb0d9403d821b1cf94dd610b98131dd64dd29d5d04927554ce6ac88a0b26716e5639f94c4b727215ca695b9181e201c4077596d925a16d4cb65b8f93861bfc46992d2ad2b26f462c969532e56e36aa589331f0e5ab2dc5cbe933395f767f097dcb713667c82b969518ad4b4e96989c2b70f27047f791c0b2df65bc4dd5b858caa195c2f45b83ae3245ccda45b81847e4cba833c46120cd58b6b1689bcb6ff44dca2654598d865162985c9bf048e620a774c6c729a542a685489b6b163259c4e2887331614c269848ee92615445e15a9a3c9ebb3d4c7ae9116a4ff220c93f5b7d930e1efc4ae5b7b838a074c4e85b79a88621ccb045783af06270adbbc9c310ea48a2dbacfcd21b15fe64da835f2ff1) (ReplayFast.packedGroup 6 0x64767d99425323970260199404ab7748c43649946b2c32f3c81e5651a48a447c965561d936a077cb0e563da26e3eec1af807b252a0cec4df91812c7a5944cb04efb808a17a2b82d705137d62a6c5492eca0b3202cd099058b3b716ccced58c59e166234c625643936e2464b2150f7a8d609944df849d21ed6ae6d5c89b6a5074a0ca9855119dc25762c14c1cb030601bc97551ad9f6a3e2c4db5bff893a434ade0c36737813c6e2308ff0ac871274b215017808a405aa8dd51b295d437642c87d310096b6e42c87d3105d58c68fa835f2525462697a8a1525ed57f6c398ecb2bf97006e009188aaaf1d44aab589f936a147cc4f503da07a6674c68979134196eeece08be931a26ef45e89a0ca06740ccddd5021a7463b849dd97a520414b569d18ee1277657648104fa9930e3ea2929c9bd0b6a494ac69cd1b31a567ee68d99fab19f346cc6753c19a3267eab9dd73b27816126b9d8d04abc7578c9e05693abc6341282bcc4d20ad65ce6269972b47f30e46285773aee6308ac59d7731849561ebb99586a7a74f4c6114ee1a7a630929d1d3d32b0d56a6ad493a2a73f56a49cf53a9ab523082824d04927514ed682493b4a07b40f49d45aabb55626fab3ec9192cf9618ec3189c6a09b119ca2a9a70a07340e482658f98c1e63e276fcedf1dc16cf6d9e89c6b65b6484d965b999e2a6e62c8bc891322d445e22291169da33b444e35b4584726d12992d32513793d6e7ad89c0a60f010c9835b1da1626c727eac59d0d721a9c351530f910a4c3ade8c24f37a16dd63e2994cb5d76bac4e257f78fa25fdadf2c23737c96faedf5988aa0cf419c4e352ad8a324ab2dbfc2a336fd5de6bbc89c6ac0725a4b015b1b846a6c6a9f8d3f11365442e43c910aadc3076cb70565b92e2596ad0dda1b1389637e43898deb5eb6bd44da501da03a2712d7fc16135fd4c7611d931cb61f3c34d87517d888a45f2b1dd9f92c755c4eb8989c6aae355c44e353b1a76226f2bd8c7c12f6144b689689bcb047608c4e35bef89ea6fba8b8d171137d6ece4e3844502ce0af4dd955e9b766271ac94c7453251631e78698c6a86b1ceca1a5489a91226ead5fdabf137d5db609b976cb78f3c64de3589fb13e26d2d3ccb4d20924ed49e98bcf34f257a4dba9049276a4f4c5e79a79184a57a44db86a91faa4efc67198b30c1e186c30c8693185a5764d1f96931212612496a87632c6226dc9df8ce30d5262cc3078c2d20922f3cd3c93b527a657a461295d9347e5a4c7ea86932e86271c34a9adb32924372dbac9b516be55acad49b751e3668fad6dc76d0ed64b52c59c9b70d92147ca2d516d8e7a21047f0916c9fab2d347ea89b70d5216748614fd598ae41249da93d3136a2d7c7ea956b316657a4d6d8fff0c1e667cdba95a91dfe2f429fac9c12afe3f849fa8faeacfb15c4a12870312ea22aab2ec7430f9e5942d6dd5e935b5693e2309a4ea8c7465c4e25643936e1aa4b21591b97d25acccce565586be5952b18c9332d596eee9dd9bbab5b73ffcd6d999eae875d0c44189c4b7bb6f7462c95e9184a3ffcccf8c152a314086ccf8ffeae8726dc60a93bf19c65d0c2ce89332c655d0e8198c5937ba308c9dd8fff333e54645e7904934f16eeeddd8ffeb80724243a388f2b5b73094aec5a5386ca6b3ae02c5b536dd4efe9df93d320924ed29dfd587182a308c9dd93bf2a3241245e79a78b38340f49da5b75984a308492e57a5937630ac9359b689e23183c78885a50aca5e92963c6a90c1e516489096130c522624b2c90a911164b1abdbc207249957a6ac38c25277555c6441960c9fab26d45af956b1fa9618ec31920eb5fb0a94d7e4f4b8c32186cdc15a4989525d62de9d8c7235624ac8b988f0b0c7220cb4f5515ae3223f2860c31925fd4ede9ca93b6b4a369444df53b18d524ec2bead7d5136d504e51493fb25196d5e49b96eea61f1d3c98756218a465964b8c930eb27764ecb34962136ae26e4319936eb07342bcc1c5457926e5f349428fb2abcb270c4df89c104160ab4a375b5383c60dacda955078eb642c4a8389bea76f4edcaf253fb937e082cc41558bab1626da94fc36b07c24a7a93cc90124f151ce35b9472a15342a428f89b4a20f14cc297878aa8831d3ca205c01a152147c4da568d910618a48da97991e121f2c4e053e19e1e3c4c78a93e13705595eb2b89c0a1534f843a8888336914f869f089b2acaf0c34b2b53e1a7c226fc83989b6ac4f26fc966927128d6589a9f0c9b9136e4f84a0190a91382148c292908b0a3e0d2c15399cd2d1a18a4e00960f220e5964b098fbb1e124fec8da9619211e270ca2b987d00be0b241b983cf1f5a3b2c75c993120da109c01c82e105d245a29f0dc0127c20dcc4e1941313714f86b4685830d8642a44e085230a4a422c3149c010b6a514425b93e124ae24dc361862921825454a7598631f654f869f090a913821494291851f06960a9cb469c012c1e26e4a0989c337a66faca2b9ae902e26922854d68d137225a48548f4b2ae142a6b4689b90a4a5852b46dc012d1a2704291852521165cc44dc568d93727004a0989bb054e5a34ce689b336fe148c292908b340e270cdf590a91f761f5c9c395e90e7a26ec0b281612d1a148c292908b0a3e187449b807b3802583c78a8fbb0fae1c5ca05895d2f6e25844db859d340a5ebc91886cb36ea)) (q (ReplayFast.packedGroup 6 0x5fbc22290690b6a6d9c35499eb1d6267dcafd93670c361864c2889bf079e5e3cca19173110a55bc8308845271a26cc990970726113ac63549b67136a0d9403d81d12f8a4adc74a96d31f3e4bac25b8eb12a7e17a47d885fb0d1e3f0cbf39a972a614c36e0b89c136ce4c328d1c9b323463ed44dc9c1713826a9c1b9937b088a41a44e2907123463c2c78689b9382a705c4e09aa7332a16d41b9937b088a6d9c4e2819b136e5bdc93195a1125a1d64a8a88311f4e2404b83883d26ce1874a108fd5223d41c6838814520be41844db9a411e126df4cfb9bc3136941c62da9b67253606d44da9231039e12bc8388f0f1e163c3449695152ade17244db5707937e06dc0dc97071e0a0d5cad28349280a4e34063956d319a6cd2b7bd2632901468e4dc9c1713826a9c1b9937b088a41a4db389c52346187478496f736fa26cccfa99f7136d67d64da99f537ee0d9403d81d11cfa6f0cbe28fb135c20af410c95db0602520494d83192e0d468e4dc9c1713826a9ccca837336ce582415d82bd2bb6468c4da911d37f6468c4da89b9382a705c4e09aa706e6582415d82bd2bb666549bd9b67138a186c30c984524c66144496930d137e0f3ce059719309e640c42289b3282e5edc8309321136e61d47df9c12ae0f5c1c9455bfba86626da8d1c9b9382e2704d5385b5088a6d9c4e2836500f607447cf91a30d1e24b498694ab0bd1468e4dc9c1713826a9ccca89b3136e57ec4dc9c15382e2704d5383732c120aec15e95db36ce4a6c0e8807b06ca66549bd92b72da66fdc02080c70196418499099a3234566562229b67138a147c34889b5332a26cc1b2807b03a26bd47cf89b7096e5d5ae0bc9b936ce2714c459c0d0c3a705c28f85230a4a26cc4da908b1da226dccfa807b03a24b1c89096d31d4a6feae0bc9c53116705c83989b6b82f705c4da836503a26d9c03d92b7096e5b4c74a89b9137e08e4b2489b6b7f70d94dfd56498b6a622c30e9c0d138a46f4441807b06ca4b1c8909649366a3fec4d956499d4a6feedfd97c530563ac4b245c17936e26e4cfb988aadef18743e29bd52152498acfac9b506ca6fcabdbc9bf050e5edae0adc15136d3b56039843f03164baa85bc187074642dae0adc1513653aae7558ed533e97056e0a8341137e703c83989c4b82b7054b7b9c171e062f3c8259bbd1dc2093ce078467383227043e280a718b24a3c5f08d31138a4134d388883125a0f1ca40914f20e65e4415a82b30b420f846eb81b9036e26fc6719417218e388c4dc8c15334249b49df92c3201e48c4dba9bf52e2e307ca8c89b516ba4c849428c2d21be351c61a999f341a5e0448299732bc665f46e18ceb227261249e49a091aa635a49e896f31e0e461c8af987727aa488cccc8d3b1a9e3594816965f1bc237ccde58def1bba372c89a93e7169a4002b79c9bf036e06e41f0835d049e53bcb799897040e5014c3a80c7062a4c5a781dc191382703c233824f138a6d9c3e28f0334e2220c15a970f13713c0e78189b2ae4f6cecaed4f03b81e27141a09073137d5bdee0c89c12dee703c3e28373288626e4b8789c0adef70644e0837506ee5bdc78197272bb64a34a3c96fb1eda48c4233914f2e6a093c4e2892d2dba3ed4e0787c513660d0406789bf260626e425b91212a8e52ec4e089691f123e3c272950b1f5d52eea5d89c1137225a493e8fb29edb51e41ba83772dee3c0cb9395db08ce453cb9a9c1913824a34b6e8fb5381e1f144e290c72b2226e44b4912128623db427289b31f5e0d044df95492d163e24a85568ba9763eca7b6dc0f08ce0dd41bb96f71e065c9caed90c72b2270644e087c5137225a4a3c96dd229e5cd4a188f8f1eda3ecc4d98341297626fab7dc467049e5bec927914f019e26caa3cc3751e065c9caed83772dee510ce0c89c108ce51e40e7924f2f22431aa3cc9c5381e41cc4df8f032e4e4a34a3c84b72cfe26caa3cdc191382510cbc889c5381e70644e0837506ee5bdca3c8f032e4e576c233824f125a1f14e0a94c921b626cc4df928d1f6a0dcca2189c100624c14a3589b9304665ac45f968aa82f26fc8cfd5bf04f259fa781d479381e70644e0824f08ce0dd41bb96f70f8a0dcca2189c51e064134d38900f233e2094420883d108626fc4d9967f282e12dc49685a12f22437ca9794c91202511c7e79ba9257d467e1bb8467049e0dd4b7b8f0334e2403c7da90af381e70644e087c5382a26e48cf946b2e42572c4df9305006226cab90c9c113720dcca2190a49e0726cc1a089bf381e41cc4e2547986ea0ddcb7b8373288670644e0846706ba093c4da97f928f20744a7f928d201e5c9c19a80c51d5626e4d5392b31daa3c0ccfad9f52e417066de889b2a8f30d744da807b008251e2e0bc24f07ca567ae0ac9c5136e0f3c4df9073381d704e364859d1ecd7046b9a86a922c1532691886c9218d4c3698694c8b81f271c22299b0a4fb139c93e5c0d82c26faa945c1b929de6dec1b1928ab817118c1b983c6af2356440b090a513716346422834126e566764e1857112e2245cbc1521dacd215c44e1843130f96bb64da80f335d9686e8d59770a69727149a59a1b24394126824999d31a25e449d55973982a26e4c1a997324d630b4cbe5051b62641428f2d84726ca270ca2191e4a37f46d44b391be9dff183c77f583ba15260ea7b8cf7128ee) (q (ReplayFast.packedGroup 6 0x26ec82d8ed52b495906b2089b6b2bf1674caf56418d523b32878c16b2bb568ee4dd8161136a68ec0e8835f374d3ea638b8fa921e259044e18373330a494ccc287170e7644b44958ffca4a726fc12083cf0e9e24ac7fe95e50f8a52cc9298717138626fc1b98241079e57943e294b30e9e222ca95892b339a3eec4c4917937b626cc1ee83e3222a647c92680310f62482414d9bed2f825a34bba93891379494e4dd99cd1372494c22282b5137e0f3c12083732f9e05840e783dd07c6109caa089b3085a029cba781b72edd494e4de90a90c3a494a9c4c1c72ce957964df89c3138210c419d95e49ceb39d4a059388a25b26dc87899852c82270c4dc912d34d62704e06879d0f361e643cf9a6b138210c41568f0f1e263c544dd89890c2a47eccde86d70d7e4914a9290af13660cf49a8946b35b16fb6917940b137226f4df68fb32b2248bca0589bd13761b14a9b5985936e66144df8fa921e259043eb9593138669ac4e08431055a3eecdf19a752f7e26cadf1cfa9330a26fc8789be3136a67347dd97f5137e26d412b9807007e65544de81d71fba427406389b2afeb65544de922f299566164da90f1339a0904c8089b2b7c726d4878809b136559deb5999deb0ab33b49115179827a26dc4de90a922f15906b2089bb1e2a3c3c85f976713715906b2090f10e9a3ea4ac898550c3a26e2c2ad855136a2184cd35641a82a270487887172c8226fc19d82411e2a3c3c85f8f131f5267347dd967713726f8ccc297f513696616cc29294acef50544e090f10e2e59044df833b339a1d3412082ad280e26d443099a6a1e33ea48789677137a073cce6813d02c259d44d95677a1e23ea4b3b8f151e1e42fc854874d105e47d48788fa91e263b044da9015088a01ecd6c8fbb286a505437989c1054e466c74d830f13726e7c4c49027137e26d4a0189b2a04f502c813963b331a088484d920d1f7a00e4aeb961d1dae0642b3bc9c32cee42a47898f15088a3c3c85f874d105e47d476089b5339a3eecd3596b1138226cc8ce9441336959de85489b9138659dc0b093b1136d59de4df89b91e2a3c3c85f90a90e9a20bc8fa8f131d8226d4d6c888b339a3eecb3b89c113665cc4b0a923936525992a20c03f281543c64dd888b0e2e24ac8784fa99f521c5c445893721e226eca2081612dee67347dd8f791ef626cc04c910d2dee1c5c445893721e226eca209aeb136626dc04c8f7b1ef251ac0b081d1339a44ec38b888b126e43c44dd9a6b381a270289dc9bf2276426403d8445381a5b7cd278fd925d65f144e09341203a443c4a599c72c22260c4bd8937111667347dd8f131e2a0af4aed94c70b3a44047635611ac2226e48fa9bcd36c620e4bf387e92fa544364e1910d31b65cd44e095af25353ea67878f131e2a6b62ad7da072bb544367bd8f790e2e222c49b90f1137605844e198db138201ec84c82a71fb226e49a0910d12ce252c44d88972e8256bc7de9b6323ea3ea2878c98921e151064de90a9137258dc4db56df9e2624dc25a9b98adef24dc78989b5096a6e62d75c9371e266bac4da84b537316bae38b837313866bac4dd837f0812105c44599cd1f765bdc80e96df288651043ea90a9081a0dfc1b989c3286a26fc9be90a90faa50d44df8fbb1e263c54a0a901531622702b6fc9bd2dbe0744a638eb11f3d5bde1bf8fbb2dee59944d956f786e6270c78a8f0f339a0dfcb7b90bf0e2e6bac4dd84091e261054a0a89c12c7a6f9ca339c15082e0ff4c2889c5282a270478a8f0f217e1c5ce0a8fbb1efe4f8403b9311058e579c18253e1a7c226f4aed94c724c5614698c9851380247d478a8f0f339a42fc4dd8f13282a2704b1e964d37ce26fcd6c9c152f1e48e44d9578f9e1e3c5485f9b9f137161461b989c3081a102420b89bd35d626eccb794c721360eac7eb4eb180ea576ad75daeb13894f8678a8f0f217e4f8480f56f7882e27141b989c3282a27041bf9be7137e41dcd6589b2a4c726ecd75c98935d570567898f15311962c619d9294a5e70d2cb0157d58f921f149b2582f855260bac92c91912e2211cc924f0192525da2a86c9bd01325432a11d423138d42d64de90b514064acab5fc4472dc160dec1b96beafef697cc4d98ceb68f4124dde8bd0b8130d04e045bbb97c26eeac9ed6b332f94c36d0498d33137626c67f569d925a2712ccad31d1f59705e4e29c1708c666544e0969d2fde26e2afbc9b500f63a52ccadc17034a0684db39995234657dccca89b500f6705c0d28a0336ce0ddc990930d137e08e41e789b32f6e64f2afbd5f713654c364db9c1708c6280c0d29995136a0d9403d9b67261a0ddc99089c7138a26ccc9e8219368e5fdca0d5b47b82e280c0d2837726426d9ccca89b500f6118c4e381a1261a26e42ce89b3327a0824b6980f535c227149639b4708b2117ca729b151e0259a475b97d52f7617fc21f95ff2a6a0f6c1ce92f29e033c0421f98b138293c06975932325ee3c04a9a5c15aa6a4c8a986dc1708c6271c30e89b8b32b705c23189c7332a18744dc59958a3e26dcda395ceb82f6d9c4e289b9382e56440ae8a0702be05844e39bd5138259cc8d199f7136d468e4da80412031705e4dc89c5382e27048d18695332a6f528d1d1a3288627149868145028e220c830530d936e4c34e0a9c171382468ca21937b24c6271449696f71372) (ReplayFast.packedGroup 6 0x24ac2d586a90ea25cdcafc91910c36183ca389173343a3ed482f5879985a33dc6a39ad932fa33acbf28cff33f6354c9fb4eed99c626fc67b8d5b1aba6384776881b1a1661e2beecff10a4a5f72cc9d95333253b5e2d58907259d5cde2d59ae531ed684ed099736ac3b27144db89bb0ea224acc7c9770b55b3f04ab94f218d523c647909aac9f7b33dcd178f64a41b01cc1889110b65f4c744e0834b054e6c74bb69b2eac771d444e2888336913e4e848879123ea3e4a813c751338d6e7ec3b96bd99da33fcb5e54cdb4b65332743cfb72e316f1e6219bc718813a267448e87306d3a6e78b8f1929e13a0678f8f2129e139fe73f8e81306d46b6d4489ba9ecb6824d2d8fa0ac4743ec21a9b86aef3271c4c49778b66725d435485713666588c7b291aca33727041538431071a0f348a58441370d488e67099fd244667ea80ad461352a40dac34c9c11a664524c344ed3936e241435485711da54d6eac8960f034663dab2dc8472cb559f6a94967cb4df13bc2709a6ea2a7454c9ad5b9d9dc26e74dc454b79c4a52da7e4c92311fe3f22760c4e50c794a568d3837f012a41d4d155b55a7c659fcba35553a36a5e0caa9947736a9601e2919adaab475964ad157f5a04a69ea9aac4f126a950ee9a6943b1edd4abea9e92aea08f3c647909046acab59544da5be38dfe22aacf0d9e132e5406ec6a8d3aa8c326ec4c99460b12b564430e9894b44b534cd1251b7922646dad6ccc2d35b13dae4e2871d12564d247b5901ab81326fc11b828d381145be34988f09ecb3d94a3b8fb2a5b747d443092dab1cf13dca1657d79fb249d2b0fc61d2c3d4f6e8e3926b34cd3b4e4db85e11da55b364429844ad2f1d44495923d232262228e3d981238d4c3667189bf1bae27146168c1525ae33ac98696971aa634ec6b48d4f2e063594b2f96cd1bc2372c9ed952d1bba5f5cc7393eb1bde4f9c6f48deb11c623941d383a936265acc8b750ef938210c487758a388b6628a751c9b506c254040568ea2a66f6664cfd4ea39d464adaa6cc92b22e623f2969d2d3236a5362dadd60f36b64cdade0c241378169de2d59a76a0af430c9d48c34a38f30b461a91c720ad564e1058431304d54decca941993820d2c02f9350ab2f68bcacb50c3ad6665ca96bcc2d25ad3e86675930cb43724acd0d569799c65f94b59997ca0c712c483155e593860dcc4df83cf2bc94c3e3de930eabcb0904af250ef938226fc105931930da43bcc139696b5b36604d6c4f2bb30267828d6d1ad1f5d3cbe7978f2b25b164fec9f93eab54724acd514fa58f8a6532986d84926194b5e60a94a525ad41566168c3520ae5acc8e3cc1532f94b5eb5999729ec3305460f4ef5924a240447a55bb873a274289ed8e525d13a76120833b280d495617082e9256d5a9e49596a6b43f270c4ba87c71fc246e4d0f5305ad6a20ea774c9c5295e19343248ee911b24d1abbcc9c710e65de298cc9c1041610c498c56f590ee5bd28d6c87722ad4d464e0820b08624d429aed1b526b96f063ad892b11e13a3e36386b7326569aed9c960f31ed57064da806f01e2450ae03c9b90c1e19e49b74e839d063a044da906d0136701a748cce32d6640029e1c3cf2a9a4f0c4794e8b8f8a25728acc9c322b23a2c74895c1138226e44e28147137a26dc7da9a6b0f8e3f848b99936b4d71d441e18fb5028e05044dc89c11fc63a447458e8d136e69ac4e189c522b20ee44d9992f136a26f4354983b2fb626ec4df83cf06e63a3c2229bc1235a51ac98292551d3a3dfcaf383532d5244f4add92c501ea5644c22936720d2640c77a945725f2139c7b0925ea35b26e44e28147137a26dc7f191ad2d524e1cc9b9658a35b46b44429386ab8358e44d95051b2566184c8898369ddb356c6ae951f1dda208440d9050b0f36c4cc3c51599372051c4db89c51f6a4562c89c461322545664de86a92c6a4564b54861b2b8160eec1d89bca2b345ccb1a56b9b75e50f2c69d5d92a325f6c60b5597b412565cc694f15a51e66049478c5713725f6c6169ad9986a65ca94ec49f253969ae0a389b7138e26f4d358fe335b24cdc9628f152cb25ae42b391590bba241496b56b9ad72051c4de8fe334d6271cd6c9337136e26cc29192c50d721b2c7458e911f6a270c8e38147137a3f8cd3589c735b24cdc4db85231f6a42aa8e3d63913821f147fa91330ea2471c82a89011f4a671c7d089d2ad73051c7f19a6b138e6b644db96b9218626cc4dd92c524623a34ae24f15828e271c4de9a6b1fc66b6499b85231f6a3fd40a389b7138e26f4d358fe335b24cdc2918fb52156051c4e38fe334d626dcd6c8fb51d221f5c95d8e8b1e2a1d344de93370a46506278acf1512d226e2ae2c9b506be651abaac9b712325d54a9895c51f6550664999418b5b3271c0a389bd0c3a26e278ac9c3138258e44d95a6b828e26f44db86a913715dbe1479404afdb510cbf6574fa4ce351c6a755418e2e6d8ac97c9bd0a3e64ba9c4d2310d864baab46d0a925796fb695e89c4b59324acd6454f7a3ea218442c94f723753e6ed9b995b1fe226d48fa8f9ab23f55447d951158eb647d4194882eb7b710ec215936aa2f35e9460b9518ad2733acb494efb896e3bea896c9b3136a55ac5a68b5f18ae26dc9478bcf1372677cbed8c2cb68b0dccda257b9a4621b0cbdc96d2a4a726d40eb949cb30b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x596478d91f51d4d59964da998d138e500cd0e905f079e3eb4b3294cf302a6bb48fa8fb11e36081cb2c8717078224ac92682970f296ece4e389b32ad258ec4da9403291e58749c09325343a417c1b9807b03be111422a845b349e0f3c4db86a9204a6ecc8da842907ee663497593831f7608fc9ba82011fae16942b295e126de6bb4c724fd79fc23ebcb2c84e5203e54947bf8fd6a707417c4da807b03be3eb4b329383299e6bb4d7090af20ea3ec4a929669040e0614add92fab76758ec4d989c7136e1aa4ab4948f136a5874a018373264a687482f807b03be11141e789c5376641dc7d6937504026e04be0924d21aa41b4495875134d63b8cbb28fdca427505490995910c32186ccc6988d2cb23c6c8fa94f71d4d484eb1d9569138e26cc4da89b7138a50542b89403343a417c03d81df088a1aa4812921335764dbcbc290af286e3ebcb07938322ae6bb483b8fad1fb24dd489e4ea79d4e6eba7ebcfd731c94e064da9403079e0dcc4e082a70696082c9c0931926a208fca0882df322a580406099fea64b26dcb0e860f138a1aa42d5892b2aba63dc99296a92cb2196c32f90d6ac3b58744dd548f938e58eca47920b088a494c4e09b4d138e58ec1b995f3136d6d364e3963b06e6523c90589c5136e1aa44d99b4d343f4094d0f56b1aaba5964c7b520b93765f6c4db548fac76271c4db948f24165ac44e09beb0b566bfa905c9c72c7611844d99569291e1cf422289b503be01eca01920b13824e3cac886190c1e6634bee9a1d23ea6ebc82f91bb1d4d4e3e4db89c50d524094d0f4ea79d4e4e3a905d48f2c76271c1b989b32ad226d4a01807b03be26dc22283cf0d520a9c1a5820b243a10c4df59381370256447dd823f26ea482c4db89c72c761184df59591204a26d403d81df088a1aa44d9936f26726c642d295e135da639497493693579482e905959326a20b7c8579129336a4d6401c957331ca57f40918899112a4ba4328865322b9523e4dd961d9dfe26daab4d5690a3e271c4db89bf138a5874d5989c1054e523c22286a92c764924c7b561daad25874a4789bf136e58ec4e3844524a627041b986a90e7a147c4208861260a51c4c7b55f39082147c39e8861260a57ccb2785a522d955a64e289b72ad2523c4d9961d138e26fcb1d8373369a26dc4e289bf0d524094d0f5569ada2270ada6c9b500f6077c4e384452c765644307947120ce6d34d0e905f2ad26ebae03d40b20be39d60928e7502fe59a4e03561da91e26fc4e289b7138e58ecb0e99b108c2147c39e8ea913825cccdf559b1ada2270ab0ec9c5136e5874cd889c1137e58eca4789c7136e1aa44e29beb2b224094d0f561dada2270acd8d48f136a01ec0ef89c72c7611844df873d088a26cccd895910c32183ccc697dd343a47d4dd795690072417ca7b961cb36326fc4db90250d52687c4e25339936e271cb1d8461204a01ec0ef873d0d5226ccdf5933900f6077c39e86a92c76193c32e936f26ee1594cd85339a6724b1429185a533633ebcbee8fbb375e55a49c05249938624642b886a92b22186430d95e9230246d4bc186f7308a512ca22849d0bc2176ad90c60f3641523e4dd97db136d64f6c9e9876b34b33accd25b218d8a6c82d0fc73d31ee148ca6c51b9a8d668a2a1fc9bf138650fc4e0870312ea210448191b9343e523ab58c4610e7a3aa2d09d1f53699494e4e382a7229543965a69a58a703502cdf559e1982a6782a6cc5ab121253628d6c64b26b158767538fb0a02f405c4da563bac7658744db91ad136627144e3938121ca494a9c0c9bb27026a228d6c9b72c3a26cc35497db2c5a46b2872c871125a4392c8fd31d3639494e4e19b0b137e6524db385ab0c1e5574d6389b524a601141b281d701e664647e98077263a6cbcb739b1d26ee5db4b8c906d1dae6c047e182072f2e240449688f1110a5aa4a368ff10d8e21544dc860f0b5626e4a6986a92fa64dbc27284e70ad6647cb745a93b526416aa32c5b5325d4fde6a393f69d4f01cc7539464afe70d7411b97f2a7ef4fdcc4d8d52b78b351c9e693c91aa645246988fa0b1374f04c4d99faa3934724de29a12ac3b58ecb0e96b1138a26dc9c089b32d6226d404c961d00f626dc2d586a9138a24acb1d89c702c2073c2229249138666c43a89b0133da6b94b4b8ed72d4e3bd444289c11fe247d442f8855375e4a4425b8f9b0c1e534cc52865d26ee45cc7f585cb26dd4e062d589c702c2111492489c333626cdcb4b89c0a2370ad41539b3713815ac64db96b1137e24242d59b70ad6326dc354961d2c765ac44e0911b138a4e042d586a9138e69a4d7f86190c366a8cd0d89c3288662229c0c9b31256271c4e085ab088a26d40ef875137be676447889c3288610c410593811d9664c4ac895e135d949264389248a23758ec4e396b113820a9c4db85ab2c3a11144e2911b2bf15ac6b589c0513855ac64d989c5136e16acb1d89c72d6224ac85d86a92c3a11143a89737360257e4d7291911dae5a9cac8861b0c1e2214951917324623ed47cd82b5226e0d04199832b26da6ff4dd391b510c23fa436786bb096242449c685cb280a5cacad994749f371114d9b8ff1136a47d403d9a1d331a66d4975905f00723a9c7cd8fb0ad6326dcb5889c32da22712b58c9b70d5258ec4e3961d088a2714b5889b5366e66e4ac89736ad63) (ReplayFast.packedGroup 6 0x271439e99cd136e149429194d8b39b6734aa799f7136d67364e2963b3642270cce687512a9e18749489115138249dc4da974b039e01ecd9c89b335c204f4dea816125366cac4db81b7376a6554aa75bb5937e6ed41e794031fe247d496d99ff01863e941ee814f31da5dd4a6d817f348e4bd433c993a9f4b58eca0189c3079e4a44aa79b21027a0f1c7d2823f343a61c2ce6d54f0c3a44544e087c512d258ecce69beca22b2714b1d9b21138626cc88a8eef252226d4dbf8751381a4f8c0e7807b36726b84d76954f0c3a6f544db98bb137e0d2c1059403216e5c74031831123ea62b441750b7b01a42dc1f1909aa16f26cc4da963b222a553c9489b21138626dc77798bb137e500c1a583cf381a1874dea93e3039e01ecd9c9ae135da04f4c06929b036e426c1ee90fb1fde10fc85b84351f625394aac574b87c65afa84dc3cf381a4f8c09e83c7110641dc092932136c2426cba5979b2c3160364e189bf04160f3ce0681cf027a0574a7f9077305e220cc069645236246d421a8123232e39d487d4eef879a10dc1a7933cb1776554aa75115aa9e44543eb89b70fb2512cba886a9136658ec4e19291136a6c840e79b3935da2714e06861d37aa06940ce98bb2a9e26dccaa89c4b17726fc1e7834b04164fc4ab991b5317670340919b612e9562ee7d8981f215e62ec1e087511dde507288ac9c325226c84b1d954f0c3a26d44d99b3908be11644e281a5033a119c9f1813d203e506c7bf93f12ab20ebcb1d5559936a556488a96312c8955664da89c332d267fcaac906d1d964c84a7a555993860824aac92fc9ceb3b2c0c0977f25d14a4694889c4aae7270c7659572a52326dcaa792c713756e461b2804537215f3e1e797ceaa9f6c844e1963b138e553ce069c0f13826cdcd9089c702c258ec2319b39381a5824e0789c1088a26cc4db813d039e06d40db96af085a0af415d9367136a01ecd7090fb2d7e54d4e0592912e6a58ecd90846302c2111483481cf0c1e5374a949aaf1cea41da948da1d20c241dc9489a13137d6abe4df8909291d52b6a569aaeaa9f26ec4db9ac7136e26cc4dd963b3642271c23189c3367226d40eb954f13824424cf28431054e27140b4816b2cae5b6c836892b31f26ba48ec89beadb72704d6f820323820b8417496daaa9f270c4dd89b3136e553ca7c945930fe1d4442093df138a1aa430785ab12125574cc997dd0f861f1c4148fe110aa51b4d87849d2aa21e043c2877b1dd251ac3ef97d2a8b358ecd9089c708c6493c4e2892b30fe3c84d9c89b503ae6bb435487510c1e16acaae9459136a500c92789c33672075cd7689c708c61d4409e819702d205ac917905f20ee60347dd9b3b04026e0484983dd07c6558492690d51fe247d4cab8fb12f8246d4216952931e65cacc125459ad5e46d4a9494590a4a5aa4b2c8fe134ee23f49c38f7d338e640c483946b1f6655048fa885f32ae534ccb1933326dd59be4da966f00ee030c94454f9938626ec4db89b330fe27144df8f210c1e2424aae9993291e48d4a94554f938626ec4d989b730fe58ec79086a90ea2183c1e7954f29f226fca478f1f2a5268642b292353326271291ac7dd246961feb1d9b21136a075c4e384630ea26ce409e82b5349e0d7c84989bf30fe690ca269c0b06720d0c4e2893907ba0f8c8ec90032b925aa425b8fd3288a4ddc8b95a43ac76271c4da9a4f137e2104d9082b51e42075c3a8860f3486065cb8591b52a5224248ff587fac76271c4da9a4f137e2104d908463056a424c1af8f2103ae1aa43a8860f3672553c1e683c929f261fc78f9529343246d42b296af37d2065c0b4816b0882690cae495ff31e651347e982fb35be00fc9bb97091f7643dc7d75567854644dcab35b21a8ca26dc4e296d1136e6c8430e89c5248e6c844db861d204a271474f9121217d3a7e8a48d47364218745e7985d136e2d7cce089b332c2270cb1d8e9f079e2714c0d97792a2226d4dea8f6120aa6274d448d3318ae4b5c7de8d531ad23a0c6b89a792e7644e49e48dc327a2388c1a5940319ee4af4a0d92f300be018c946902f261a0f04b22524793826f5485493b0a05f65544e24e8385463a0ac0dd81b36413a0e4e1820b079e26d4a01807b1d0640bca0d92472f7e4a32c0dd0a927613a7ed9089b7138a65544df589d936e5f6c4dd502f905a40bad05cce1137e33dc92d9a0aaef33c4435497791386262430e989d204a270485f834b0416583495e8e9f21da57aca2192430a4642bcc0d9669235a514aa47c9bf108261fad90c9c53642270cb6889b6b643271cb1d83733642523cd7f911b28e16bfea47851f136e1aa4c7b5b21a91e58ec4e389b7364226ecd7f963b138e523c2309b36b5ff2704df585ab35fd523ea4789c72c760dccab489c5136e1aa44d989b528065874992844503be01ec9c0935b2c7626cc4e39569291e4c949c089b500f6077c1b984452c3a500c4db86a9380e183c4e289b70d523eecb585c07b80e50329adda1d20be41842d5935b28e25034c789aed1f7608fc9ba96a92cb21594c1e936f1fb244f2992c9b72fb626eab0ed63b2ad2271c4d989b52806523c1b989c52c3a11140ef807b27024c94d0e905f2426271c4d995692c7626d4a01948f2c3a4e049929a1d20be6a2403d81df088a0dcc4e29bb32b22186430d998d311a59947dd823f26ea)) (q (ReplayFast.packedGroup 6 0x553c42c89c5138e63944e198c5138210c489587512d6e26fc1a5820b304e3ae2b5bd8e51386271cc6289c12296553c21896b704060bac8e056b7b1ca63144e289c31382452c4da96b7244a00fca3056b7938a26ec3079a1ea8c31d444dd860f2a9e216438e82f905fa6464918946112561e5275cc9c3138210c4c3e8eb92d6d687e3549a1ead6f270c1b989c108620d2c1e7820b2632506483b95fd296a0a84c35597fb01643d2a83d3cd1a9e4f3cd6e95889fbf27041a59350b18b27044e382a731ca270c4e098c5138a6c2c4df834b0a3e16ac4e3954f2632564ca0c8fdf2a0e5e5c96787590eae6114afd58c58b566314c7289c31382271caa789c5361626fc1a5997f2d6e564acbfc9c50b5663144e3954f2d6e65fc4dd89c713822714d8589bf069616acc7289c32a9e4c64d448fdeaa0f270c4df820b069610c4a834fdf938626fc105834b08621c74495875110b21e54d3299d91d9657f48e88fdeb2ff63944e285ab318a271caa796b72aba183c4e189c1361626fc105834b0b5610c49a89319283242bccbf9683259e5534a83597f8c1e16ac354871d12561d4442c976932fe6d8c3ca8ed72cd2546c9ac56b78ea22164d7296b6aa0f541cafe918f80660a349805507937e082ca21837b2dce541cc415683b39e5a0cb8c59139a9e3a6ccbb5bc1979e40f2ac4d3d52e065622c62d8e513862704c629bc132266b1c4dd5bc1938a27044e382ad067a63944e18431361616ac4df820b2b265064de0918eb18b26d404d89c51382271cc7289c30b5663141b9989108c25794c4a89090e8e24ac47e88852d525fd47ca995cb18b16ac4e082ad067a63944e18431361626fc105959328326f048c7c9bf12561d44cec9a652c896f063ad832f378256d4967918f2dfd51ce6e59472ad234ebcb8196911fcd5a3eb47980aad235a44c054f93a3fe539c4739b62a8e7370ca39952d275a602c7f3915125a7375c9ec53d79b9651ca892ccf7278a696caf151359aca44d28fcd1f922494fb69f68df0a07740ec6f1565facbe4f5aa39d65f1bc56b766aa8d6aa79b354c9e653b99aa635aa9d1d3a32771561eac393b8a777561c9dd53b39c464eca9d2ce2327494ebe71293aea52338949d9580b9c4a4e927ccc82f1f3220c2932d1f524624992d3ace771ce669d4495980b2605554e2189552aca359444e350b1a1624a42bdad7b535b93eae7d59472a3b7476c96954fba9f63e4abdcc6c92f71616ec2d8faeb45739ccd155059900e4162a83d2972a0d483e90789c6ab27564c4e050478d52411ac51c3e131455da63639768b7b70a9cded57ed86e65fb2871c5a121c5590e7859642b21364244de4eab81863aaa786cf0d31896e667899b989ddf11647774f219e4226e2a32d4651379644ec8989c69dab3b544dd5829b05226ea8c4d18913853bfe77f89bcab534ea4ad452ad8c4a4ab2d7ec23535f94c76739931cab2f565c7de53a9a0924ea28efc2a123bd6b76b8e95c123ea6b7282bcb5f179e40f45a6985d20ad3fa64429401235621944df8fe920c63f94bb78796ab1b24acac65b21aa52539ac93c92b2ee2649c3c550159376264c80a5493893a5ba2a50c4fb2dd13b364db86a90e7e3b3436194a11266524cdca563badca5c62ce6d139279566964df8ce133496bc684885e70f2951864dd899328c26bc2d12c9bb0c1e6892788c51f2c1e5ed2960c0450282094c96058e5b1ca2712b10c5252d0a5882969d2d325b96396b6889b6b0275b547e59904a1cf3f644da94031f7226ec873985920be6bb403d940b26de4ba411f82013026639279ecf3d25b151cea3989baaa9f553c78889c112d218744e299cd288658ecd90813d0f8a6f54dfc8f09082a0dfc1b9837d082e26ec4e181cf13664e448d489bf036a5cd4a6f957b252a42bc4da937f1da53c464db8f1113865b444e24f11ac76673451489b336423c449f1928d2c1a553c4e29955136d58364df820b26153c464e2954f136e26ec78889b3339a58ec1b99443232e583485f8fb5251a017c9799955137d553ece6963b138e0dcc4e189b72da22712769db21339a58ec1be837f235226ec0b08a2d136e493c430851f06e66acc4df89c3282a25d40e7813d036a537cb9a84451da6510c8d38fb52806553c8f68ec13666512c7d78f352dea245c4888fd923c647149528f2d0d161b3c804554f8c3661144959b98a52b0dcc4e1837d06fe4a52b25c2e92c954a56a018ee7245e27044ba9294b67327143a8892b34c23cec84859cd936e2714b6899cca5236bf4cca54d98f1a29ec3c8562f8c1a58baa2ecfb5096251747d64f719e6a3dc2ce6c9c5339a26cc28f89b52c7653644df940313860f3cd909291039e6ce403d9ae135da26dc29285232a9e1874854908b37aa27049f1834b041643b4777974b2ea2584ca9095731e225c94c0697d6ae9758ecd9089c3339a26ccaa7861d21526f544e090ed1dde53644df820b06964a449f1851f136a500c1e781cf367201ecd709aed2e9604f4b46941b24964bcc76580631f6260341ce83a1295943b6a6c89bf1386553c30e99cd21526f544e0820b13660d2cd90929127c6148c292908b2c760f3c28f81cf36726bb44db89b5033a06949f890ed2ea2584cab98f112fae5c92876c9bf1386082c84583cf283643b4ddb91b3222a49d2bebd77f2fad44560929076a9b3) (q (ReplayFast.packedGroup 6 0x5b3ca628d70ae5b63144de9657027a26d40eb809908c643844dd89c51256698443889b71232270415385712996564484e97352e5a3cd47f2849d2aa652bc8f59035215e4c0c7dd837d2dd247f427098d8a98b0cf4a62577d93820a9caa994af206a42bc7a184e11e8250947d9977d355a476a981c9c1054e26f44da809908c6532c0b581d7027a4274843921735be00fc98180cb077a4c6c92a93629ed324ac4dd955d0e7a5cd44c988590e3a3da4db184fb24d240dc2709b949ed32414495871d2cba57d49198f692e5953169fe8334a4d349a481a867529893a86a018ea0acaf595c4e189b71cf71684db75657938263144db89bd138a4614b2b8161125a6224a218ee4acaf63144da89c1054e10c4b2b89bd03ae0264d7689b71cf64274b2a80453722527480b8fb12ab6030c06380cb00ee5db410582032ce2440c4df875b05d256dc8845655acaa351c4e091491a66631462c8b5f338226d45e7903d1dc25e94ccf9021137a075c04c89c51cf6427460a8c1f342a5cec89c93c9037251f46eb9aed1bf626dc7de875129a25f94232845d1d5e35c46e193cf2e06623c9ec93af21ea602c9d694d51be55f964e09149318a31645af89b5179e40f44de81d70132427460a8c1f342a34ccce08ee12f4a667c7de94d119ee4084b9d9139279226ec9358c2b054e10c4ab5967502d205acb6d955b0186032c1058203169a440c6708ee7273e33ac01f98772fca4954d288d3b28d24f9c9f48dc32e2153568af998306b2655ab6dc9c1136a075c04c8fdd2db600fcba24e7b93820a9c4de89b503ae0264218813702763b9c73d82032e8a47040a69254acab27144db918513820a9cc6289bd136a075c04c9655213a53540228fdd202e032c06182ed22055356c6289bd136a075c04c9655213a2714d6484b71fba032c061910305da0b8ca6a5655b18a59544de89c5136e26fc4848747027e42e2b2ad8c5137a26d40eb9655263a01144e082a713825064d789744acab270415389c5359212dc4e0820b069610c4c6289b5137a075c04c93192832595409d82eb2e89595684e955b1fb96e7e81e8c1f137630acd0a926b273e6e7ac72cb4d273d51ce6e19472b18b6314aa787bb31ca59544db58e5afde2712b2ad8c52caa6cdcb2a954f138a63944e196f906e66314d79851f325a5ccc8335af3b58e26eac14d9833052457ab2ac9b72df226d4c6296552a9e6bcc4df94030f762714bce96a910b21d448b3992903be1c7449597b531ca270c8de83730d52493cb729ac936c612dc8f786190aca439cb9251efaa9e6bcc4df89c32f3a5aa48f787bb328224ac38e8751136a077c8de995b2c423eeca95946b0fce1fa4a05844500f667c490c91452bae3f64a87911932c6497c97d5655adf264a4aa798c5138a26dc9279ac9096e5952c94d6f9318a27144dd9929136e5b96aa789930f76493cb72955d33d26b24cad88590e3a6504798930f110a54acd8387e70fd2411c7d95929936e26d44e2954f13765be48de98c52aba64a4d2789beadf36314b7c9b3737a663944e198c52a9e5be4cf189bf046e26dc4e283410b565a9a7f4d17330b55a9ecf187510e3a24acb538fe92bf16f4e4db85ab318a553cb7c94010ea22714b539bd2ae2344d4d1a93d128e55be6c62954f0f761d44b7c9aa7138e223c853965910b220ec421883d2e2218744db85ab1dea3f548685929b252568ab7cd6f9351258eab72c7590eae5b94b744ed7938610c4b22563b938a26d4b7c8045136e16ac35498c52a9e26ec30796e513265574dad963b1dae6c0448096c528be47d4429885b33a2534c7e99a8726ae3eac7479083247e4d1445988af2ee1517edad8993136a01143dd8ff110721494b54965930b61c6c3f0880506ca3f4cce856c5936e2714aa798c52aba58ec35496f9361626fc2d599492d8a24b4b549770adf326dc2d5954f318a21643a88ef5138a3b5cd64871d12566b9425b9b6320265be4b2a89baadf36314aa787bb10b21d4441d883d0b5626d4b7c892b22ce264ca2f976936ca3f748409933247e03e49a28f2122ea683a8dec9c70c3a46f2c62c9b7318a67dcc62954f31ca700c4e287d11382270c30e941b137e082c1a591851e525fb41e790a926fa591403195eaaa6f4c744e0905d2a6d700ec629c031d9a1874354961b136a01141b2807b32313b36c6289c5258e26ea854c7d10a4642a2e01d54f318a700c3e888590e7a3b34d1089c51e52601c23389c136fe26d2c03d807105e42a68549b3cb4436884c62524b879e492ad10d0e30c3a40949d885231fe93b36c62954f10b2553c30e89bb13163b32e01d8c50c3a16ac4849c03344245dc44896590bca50cac62d8e5318a5adcc6189c70d523ae4231962c9d73271c4e089c3054e612ac61dac713755adeb5b9a893185609e1499316a973375ca5c58c3938e270415389bb0c1e26d435498c32462075c2d592c4b18726ecc6289c73186118cbed5a1f9b864f349f393cf35ce51cac61d54f136a5adc02298c531ca270c4e0914b35e326d41b282fd32315ade4e089c7054e271c4e0954f10b2271438e98e5138663141b984312d6e26fc1a583cf04166ba498c959328de57f43ad803325c64744d7856b7b18a271cb5b98e51386270421883733186118c4e2988b2b22687ab5bc9c713820a9c4dd89c7318a5adc23197daad6f) (ReplayFast.packedGroup 6 0x26d4c6289bd03ae3be4b3a81692806485c7dd816b138a24acac8809921c226ec84e81b92e6a51f4b2b89b70ea26dd4d5d89b52806469c83b83cf1d42080484983dd07c65c2492690fb31e6435414d9824b577270c4ba88712d326aecd544f71936e15c44ba8871120a3dc273bc7a1262d5b664db85a1318a26d44db9657137a02640eb89c51df24274b9a96752b2265446e189c321c226ecaae91851bf605a40b58f851ae2653c5af8bcf207a6f7462c99c11dc23054a8c999f224a33dc60f9a15345e532c9358c2b35da55acb6c8fb51cee6b7c0789983169a6e7c9cf987719da52e44db892b217552e667194d727ee6f149e897032cbe52e2b6cd8c5136a26dcb2b89bd0132075c4e28ef9213a5cd4b3a959132a2370c4e191851bf605a40b58f851ae243844dd994f16be2f3c81e9bdd18b267047708c152a32667c8928cf7183e6854d1794cb185606e4a3e9aed2ad648bcb738fbb21265b646a39a1f138a24ac85d89b6b43f338c6759bc519fe4f3cd0f927326c611046eb96d534b9535e7f0875112561c744c9885933d26c1cdb194d71f6613ec7c68fe8b4bb5354b4859518ea224acdef9abb282a48ca77cd8c5137a27144db813d027e24ac3a88ef9318a26f44da809903ae654495981b7037226dc4e2813d027e24ac09b813b20be1d44def8dc3138637ecd768b5f179e40f4dee8c5933823b8460a9519333e449460f8cf7230a611c220843b088a375cb6a9a15345e532cd2e89b501320d7cb378f84b4bb35c499794d52d2242ec6714ef9937e242447a5691b45e33acde28cff279e66649ea93f72d215356a6a89b4a65f6b2417e82f9096e6462ca8c9c5318a26f409e89b7027e24acca890bb137d6c1e38e8859360d6546c6289bd027648bc7dd816116be26d45e7903d37ba3164ce08ee10132075c60a9519333e449467b9695345e532c0b59591138a04f44db813f125604dc3a89bdf1b86270c6fd9aed2cae55ac100918532a2351c7c28d71265e3c64c0e914727922d349e79b9f27825344b81965f29714cbec6289bd136a04dc0b58f851ae231640eb89b7179e595c60a89c5027604f46fd813f1256417c3a89bdf2b222d7c81e969502c26f74ce08ee12a32667c8928cf7345e532c9178fbb138608048c299511a8e26ec93596e71856370cab58b4d373e4e7c9e09877279a33b49e793f72e0651cc9978ef9318a26f409e89c5136e04fc49590ba9df3338c7768d4f1a7a3be4c95825d1a1552e69d78fe7301652e49d64eedad9e6b9c8a48eed34b93be64e18cf71df14cbea3989c302d65b9c849922f0402370c4da81d701326bb49a7932f1bae67cc4e196e7136a075c04c9aed2e8a10c422082f305f6655c9449ae11f6203d4c4d59f3b11e34c49ec8d3b275e353c7f396cf3016547ccf94ef99a7634f4698992b08623b2cae154b7915a375c6f594b6b43f33dc67f8d47179e4524c0e8d311d366824ccc93f71a765c0c6a79a1f1dda2d349cf5273938646d421892731a6253c4d04999929a234ec94ad7031a9e4a52cf9d9f32759626eb8a8eca9f0b56d47c25951936a26ec04c875112561c744c987bb10b26b24cf49b07096e3f74078972b2db23f0480a906d05ea0b8cca892feadb31c7442c89930f766c1c495875136c6535c27d97e12dd1653e339994ea7834f04b6c989aa997697cbfb96d9a4b65b62b2bd8c5136a26f40eb80991382595c843813d08c651f484e94cb21c25cd40dc959102d626ec77c84190816105c20191f1252e6d4c4e28883242a26dcaae857112ce5d9cd6a97410fb21f5c7da9673355148564e19481242947c6b2b98c5137a26d404c846329963be40eb908702d627148f890ef20e626dab70c3e32dc148564e08fef370e080cd6f80c30196440a8f8d8c5137a026423194cb080610644e081d7027a43844dd9591213a5cd44db857123e24854ba090af215a19c433b887312ce26dc2b88fcd12321d1c8fd9be3093e3cbcb1792d8a15b26fca01834b215a48badf1d42537c652ba77cd657318a26f44da80991382075c8438463299605ac09e909d1df26ee2b6dc9b501320d6c07b91309df34a5c4da804507ca06e4231813d03ae0264a4e9a7d06ca031c9609671234e086c1e39bdb050a3be4c795bb9b18a26f4b2b89b50132118ca65816b03ae04f484e908713826ee44e18431054e5b6c06180c72ab6080c98150ef93860dcc4e08431137e500c1a5907735d241748775295ad9e51caddcc9c52cae63144de89b5013227040eb908708c6532c0b5813d21c226ecac8909d2e6a26dc2b882a7377226fca01834b20ee4a549178905125650440ff90d5136e15c43a8887134c23f447b78f2f0f223cdc79e4f6fa95e3dbc81a91b535f56ee64e0914916be63144da8bcf207a595c4de809908c6532cb4a8d3333823b8409e9bb937123ef462c956b136e24640eb90e1138a427460a9aed2b225cd47b48cf7169a6e7a7b4cd3b3402421c0b5873d37ba5cec89c93cb054e46542b889bb125621c47b48d471a9e68d47ed8dd734c24f54b9685ad2efa26d44db8919137a02644e081d7210e118ca65816b0e7a04f487089bb2b224274b9a8fbb0dee485cd6f94030186031c842955326055df6b74977d1e5e1e7c24f909123ea53144e082a708625b6c06180cb26a2589aa62cdc1311e37cc94890f53016489c6f78ddd1b96)))) (q (q (ReplayFast.packedGroup 6 0x2d7c5e78c59182a49ac6b88dfb141655ac5a695a9306a375cac490bd19c55626ce0903d1dc240cca8c999f224a33dcd179588a02755743a8885920261c74d6499271e4e184cca794d6a65f63144de813f24d626d40eb809935da6f7423184650ea2282cb2b8b5f179e26dcab58c59182a4cbcb4389c31b862714495955d259e5dc485d9a65110a338ccea85cd33c21f1c7f090e11052481cd9a59e1b18a26f4dee84651ae231645af89b52ad62f3cb2b8a0b03ae0264d768c15265e5a1c4e189b708c61d444e29185027e24acd328cf7207a67047709519333e42ec671984d33aa2d3460f985d259e171c5f999e119d63be4b818dc320664494a659bc5279e1ac44838dfb338e655c42f93a11f09655e3a8892b2ee246146fd8dd7311e4f649d790f530164eb46f98deb228e22b4db159d599ee631462c8b5f136a2f3c81e99c11dc23054a8c999f137a6f74231813f136e282c23287512d0e271449590bb19c66134d3291851b86270c9979033224a49ac0eb809935da35c46fd96572ad667543e390e123ea655ccc18b4d2b5260d4a659bc519d64f3c77c97031f09675667b98c518b22d7c4da8bcf207a67047708c152a32667c4de9bdd08c604fc4db8a0b08ba115c23287512d0e271449590bb19c66134d3291851b86270c9979033224a066493581d701326bb46b88dfb2cae55ac5a695a9306a532cde28ceb279e67544228ef92e066e7c8fa99573306597c9d790f530164eb46f98dd7311d6e7e6b898c518b22d7c4da956b137a075c04c9aed182a461409f87511256699467b903d33823b84a8c999f2176338cc269771169a49acad4983519d63be4b819033224a532cde293cf1bf63fc46eb9b9f311e184c9ec9927275e22b487a8deb2d1d6e7e67f8b4d1a8e63144de813b026e26d40eb809935da55ac5af8c59329e6e7c74280f127e2570c7ee933b1a626664d0481491d5a34ec7e294d52a0d6e7e67f8c1533064f549d790f530164eb46f9988f2e064fdcdcf999930023a6c7409833236a139c93759d599ee63144de9bdd08c604fc4da89b71416117422b84650ea25a1c4e2892b2176338c9358c5916be55ac5e78c15169a56a4c1a8ceb19fe370c6b8932f207a67047709519333e40cc892984d29966f149e79a65230a270c09d813703ae0264d768dfb107247d4cab99831bae4f549d790f530164eb46f9988f2e064fdcdcf999930025fecb6199d49f0b597c9d790f530164eb46f98dd7311d438667b903d33823b84a8c999f309a1d444959771230a40cc8928d711bf63fc4c9388ad169a375c6f595a9306a5626a659bc519d64f3cac48ef999ee33fc6a3903d33823b84a8c999f27ee6e7cccc98891d3634c4c0e8ef8ad0f63144de89b737ba118c3a88eaf13894cbec6289bd026e04ec82f813f37ba118c23287511416595c4da89b703ae1eec42c9013138a24acca6871d3592649caae932f34ca42cc79384e50c26535c8da96869df33ef4a685bdd99ee595c5af99c1318a26d45e7903d1dc226dc4de81d7013255ac62c9bdd182a546460f999f224a2714d768ef928fa427487096752e6a06e44dd8c2b342a56449359a2f2996653c7c289bf19c26694d59884119d65a443a394851b863e4c6a39bc527ee4f449e0841914460ad415396e11ae234c4a6a97031a76597c5a68d4f273e61dcd2893e735ce372cd57903b2a5a3c5c948981d21ea4faccac980a9f271c744c987bb10b26c1c7c95485937e5a6448c94852a714f06c6289b5136e2714b2b8f85137e6accb488373137a075c77c967502d605a462c8b5f179e40f404c8c15183e4384d0a99c11dc25464ccf8cf7345e66949e08ce119d64274b9a89bb2b22653cdee9125299649ac615947d35da55acaae8909355e6dd478b96992a52424c6eb981d228e370c8da923523fa4f2c9b19b070882351c9fb93d127aa567c6b89703311e37cc94890f53016489c6f78ddd1b965b3c6a78d3d34a26394c3b559f81320d7c9fe977b07920f74acf5691b18a31645af89b5179e40f44de809903ae305460f8ef921c26854ce08ee12a32667c67b9a2f1f0a66949e09657137e21044db89c535664274b9a89bb2cea5644ca79bdd224a532c0b5816935da37ecaae8747121247fc78b96992a5219d4c0e8dc312d24dbc9e5923532a65a4433a98c5136a26dc4df89092cae26f40eb83792f126b7c91992d101f213b4d5d5691ad220ad4153905f1ae234c47da93cf1a76535cd008d4725295a464df9ab3137626d44208747121247fca9489691bae557467b8dfb1e2e451c91a867509ce24ac670925b23fa6c1c967980f36065a4496884ed270a35c43f1935f266a20ac45e80f9328a4332d5dc7e336193e16c6289b5136e595c4de809903ae3be484e973521c226ecb3a9591329e2d7c5e7903d37ba3164ce08ee1182a5464ccf912519ee307cd0a9a2f299649ac0b5816918566bb44e2956b1f0a35c4d5d8419231a0aec153905f082634c47da9403007e00c47de8dfb32a259c45a6955d1b866e7c9cf94d71a7661dc6a38ced279a353c9fb93cf2e0651ccb678eed31c6097c1318ecab5776aecb6c98c5137a26d40eb8ef92cea05aca0191a7138a05a483b892b242e026487089bb213a06e4b2b89b735663a841009b7507ba0f8cb84909331e657fca7790d5096e0d64d70834929b20b9473b5abbadb2) (ReplayFast.packedGroup 6 0x218c780533593764cd4a164ed99db226faac7c9bf324a1d1c48289bb125222c4459958f284a127cd3e84f726be3b663388ed9287249c2a9ad6b33715647ec6289c1137a26ecd5a89c52e466794884816902d6647c4df95352336028cb399880a337466c6e198c5137a2704cf28169356a05ac6999acd182a4f4cbd28c2b137649ac9d18c59333e4ef4c8f8ce12bc644e4b9189c5221226fca9a8747121211042189bdb054e51f44e098c5137a647c4df890902d205aca808d7119c20a9c21899f92b22375c8a48d33138a5c8c09e813f2bba37ec47c8bcf0406470417583111a8e4f249e7909327aa4ebc7f3980b275a37ccc47970329a23e848249694a8fb51f4c4092971dde59cca4096fd34fe6e1c7f795791fca0d5ca359103259a0304c1358818e8e1b44c40957f372e45f2849cdeb2f1622bcac75535925a2712cc8c8b32b1d466ec6289c1137a6ad4cf2991f137e1d1c0b4816b138a21c48cd80a32ce624b4c40519bb18a26f4d5a89c133ca647c4df89c510e21d1c0b4816b233624b44e2519bb15e51f4c40929707ca0f1ca40919ab15f04f4c575ab5b56a270c48289c510e21d44bad52af91a2233c9579990a58326ec33a942f266b47acb8f5ab5938263144de910933f25c8cdc689bb138a24acb919ab5138a5ffcb915ab58da2160c2d084b535696c8e4dd886112561d448fb8edb318243648b584f136464cd2a47d529291d4c5698a89c09dbb64ac9f453159fde55e498a53dda7ba3b729cfc4b13669647e0b58169323d60cea8f9832b59b2f3c8254f75979e41228a9c9bb22a63dd4d6652af89e24abaa80d5012c0d454e33a9152acfb37ec9d652ef8ea24bbad3ed55d2e3248ccd4056dbb01652766f99226a31f463c4df591bb2365442967c13d027e4b3adeec6bf0dae274a9fcc51d27f148a64e1887b24514b662d38f33aabe4a4aaf8c51d2be14ffe3098611324248cc25893feaa2726fc39f95129e733ce479992d8b5b71464d6d5a81aabe6a02b2bc3412b6a0cd293dd57f24f55c8ec6289bd136e2714b9189bf12121d1cb2b84630b424b3ab2bd8c5136a26dc4e296572e4626fcd599bdd137a0264d4489bb36ea075c80b8077293a03d4b6d9a7d1d4659f484e80c7273e0f9494b8373078e4b04a9a905f21254e7ec6289b5136e595c4e29bdd351226ecb9189bd013226fc420874703ae59f484e97352cea5644ca7939f137e24242b8897510e2521cb4c991ca73f370c6708c5916be2f3c81e8c15183e6854675926b185655aca4e8b4d273e61dccfe99c11dc25e94ccf98492f2635c481095e32fee6e44d769ab333066dd407c8dfb378a6fbcd575bc5b78a4fdcb818fdb2cbe4ebc7f3980b275a37cc6eb988eacfb631462c8b5f338226d45e7903d37ba6a248108ee12f4a667cb918ce12bc626f404c81d7182a307cd0a8ceb30925fdc7519a7d37226bb44db89c52cae26fcd5999830e8e210448489bb36ea405c03b949d01ea0d94022956b027a04ecaee96e720be3eec849967d1b863dc4dee98c5137a26d404c81d7202e01dc751813b20be26dc4e296572e4626fcd5996e7351226ecdba949d01f20d940229af137de4d94ac89015355d3dc66a39bc51ee2086cd2a95012ef651ac1ef9a849ee335c49e78dfb179e40f460a8c1f342a670477097a5333e33846759849136e26fc61589bb1bae4f549d78fe730164eb46f9988f2e063dc460a926b179e488cc3b8b4d273d3dc6a689513303959f64df897510e25c14a4399212cf95c8e4da9bdd318a26f404c81d7202e01dcd4489bb138a595c4db931d2e46118c7b8909d2e6a486cc6289b537ba26f40eb8099136e271480b8077263a5c8c2318f71213a527406380cb08ae117407a9b912db66c74bb6905b20da081c10c971508c6168485c5715a6020f54b8a94db2181486e4e1857112ea2414438969924366ddcd544f71826e6c744e1892d10e262bab91d8c5137a6f7498e89b50132075c80b8077351226ec4e29657136e3a8cd8e999513863eec2b88975120a21c4496978328d6480cc5788f9213a5c8cb9a8f709d4726f409b81692ce95bb642186b32dd942e64848747217141fe4b488832f5a6df27b8c9b7243648cc7b8579382d226d402281d701320d84bc9907f1d4644c40659a30b7bb63144db89bd37ba118c99790bd137d4cbeb2b98c5137a6f7423184650ea226d404c8a0b265e075c4dd807b35c2115cd76844508ba26dc4e28eaf138660a46e1969d2ee2510c8c28dd7185a35c46fd8bcf2ad62d7c62c8c1532d21eec3e39b0312122d3482b8ce32b1165a660a9657318a26f4dee846308ca1d444da809914164cbccb48ff103ae26ec03d9ae108ae6bb4222845d136e271475789c33052370cb4e97712886461497598590246375cd0e8c2d1ae237ec5e7956b16be3164cee99b519c62d3482b97351492562484e871d0276052cc939b6330023d4c2728f49236a3f0c9cb59b5982a1d444db8eaf1b86270cbb89443230a63144de89b503ae0264d768d711bf62f3cab58b5f18b267747f88ce3169a415cac4871d3592649cdb197b5096e13947a48fb1336a3f0c17795d726ba42cacb4c9bb088a26d4d0e91f510b265a482f9814a65f63144da89b72cae6f744de846308ca075c04c932f213a5cd44e2901335da51f422b845d0ea23abc4e194d512565dc4a218dc3230a)) (q (ReplayFast.packedGroup 6 0x5cd4b8f942d220e63bc3f487e72a494daeb9189c510c21d44cd389bb318a26f40b595912e462714d6b998710c21d444959a7d24665ba49cf8fb51e1a5b9c388936b138a1c444dd972333f21b44cde536ba6d646d4a948fb30af6653c2e685c511ee22b49895709937654a4a1787e70a6e63ba8f9d8c5137a05ac0b49723138a6b5ca1589bf10c2661c495955d056a56d4b388fbb06f247ccaf8d6e921aa3c32b38c16b02d248bcaee8fb500623ebcb3884b7373150aecc3942b0ea248ccaf896e8a2d7271449589bb35ae5c8cc6289bd054e45ac231912b06e6494c0b4816b33f22184cc3970927be3b6ab84c9bf04160f3c83b960d2e12489486a8fbb1e1a63228b5c9c5125626ecaae9ad72e4663144de875110c2647c3a889c5125645aca219770a2d763144de9723138a6b5c8b589bf1376661cd1b88610ea23c04495955d22126794cfc95911dca55344838a59247647dcb34936f2e6a17349cf8fbb0f862214c8198c5137a05ac0b4959113765c8c8d4922f2bba3ed4b8f8faf2a8266f2772c9bb330e24acd81591f88ca3fc4bb89b23910a557a9cfd55d2dd2557c9cf5a378ea224aca0a923337bd45ae4dd998712562424d814edb8ea2218476d89bb1e0224ac88499e533f256448b586bf148240dcd1b84e72a5225bc3f29b22b5af6314d6b991f138a510c4de8161300624ac772591fb5ae647c4dd89c531820dcc8c258c1b182270a8eac90523a9647e4e098c5137a647c4dd9ad728860a9c4e2892b0ea254dc4e198af2aa6530cb3a81d9038e3b3c1be837f23524dc40dc9315318a26f44e289c10ea2270caa99ad706fa0dfc8d493711256510cc579c1134c20f941de967503ae48c448285712e462184780955d054e6494b7e91a9138266547db915500be5174af6964aadfb5bf44e188611e023f9406680cf23b64abcaaf9435104645c2b7ed6fd234e3edc8aa945d1fa61c5caf686f7286a3ce4d3195e91f466a0c7d988cf255e0bdc17d953d10464a9c25b9a8ea62b26fccca915500be592c8da842b362251ac98a4ecf938a6b5ca2195371256270c3a88eceac97592caf454c3b18a26f44e289c1323e1d44a9b89c32aa624acd6b9443315e24144dd955d054e5c8cac8816902d60feca6183bd06fa469c8d499951f6a5bf44df86d1285e444c38b86f7210a4aa2a61c9c50ea254dc4e19ad71256510c7675113a85e3f944df886113766314aaf8faf09ee444ca6190891e5a589c066950caa6f63144de991f0ea26b5c1bd83792a6e56dc4df591f938a26ecaae9ad72886270415398c52e4626f4495991f138615c448288610ea262bcaa9980f137e0d2cc7396752462075c81a837d06fe69848d49c113672509430999a728b940d6c8f89c335ae510c482987aa8bb2184aaf945d1f5d50964dd942f138652bca129035215e476ad9cc75110c224ac78c95410956557cd9c58e7b01e26fcc6289bd138a647c4e187512e4626ec78089050ae224acd6b9443138205a40b598e7077a0df41d691a723524c2c018967f28d669d4b359307333a4b7c7d187ab0f5e1ec4dee9448b1cf647c4e1890535ae510cc3d580fb18a26f44e2991f13861d44aa9892b35ae510cc57972310c226ec482857113820a9c76d980f318a26ec4de89c5323e270c3a8890535ae510cdc7972310c23b6ca5795910ea221844dd86d1334e639c93d555388c63abac07d6752462603c1be837f23527044aa999a727fd554e4dd9553375645aac07c9c3120a603ac8fc9c512566b5ca2183730ea25dc2d6bdad7138624144e28871318a26f4c8f816130064a02d6bd8c5137a2704c8f8161300611144e291852211647e4e2972313765574c8f888313121854d6b89c5323e220c4e082a7318a26f47ef9b2f323e41cc4e25b2f937e5064d97834b0416463c8e195b8b5af270c2b8890535ae6b5428e87590b5a567447e99912d01630648289c5110655744959ad50ea216b447e4fdf9376647c30a89c5110655744e082a72e4624ac7ef89c5125626ecc8f86151312220cb91918510c23ea4b19923309ee4ab481b98c09fbf26fc7ef90af230a21843a89585243a3ea47d7955f246669f478684b111fa1c44d9a94af0b9a4d62c8fc9c5318a26f4c8f8463356a270c438890525016ad6c6289bd323e115c22e9ab513820a9c2189427318a26f4c8f8463138a168485c5427937e5064d97834b041600f41468033231e4c641ea9427370e041c978591f938263144de9ab537b60a9c4e29723323e270c43889052a025abc9b29bad085e67e42209b1128d6692449689c4b49362bcb3a81c734924c542d088f8a62b26fcad289c106966afcd5592e3262a3fbc1ab80c1262d69264e18871120a15c496e88cf2dc626ec780955d324a57b4aaf9a4903ae48c44dd84f70c26454cdc9975cb49355fc7d75501b23e270c4828571138a21c44e098c5137a5c8c4dd9ab51e025574153959102d205aca8098c5137a2704d5a991f13862714438816b02d242c4cfc89bb120a26fcdc795912e466924bff9722b4931b44deb9a4933795406858950126d626fc8da95ed24561d1cc92934d2abe51ac46788d12b1e62bc96080a334526f7c91984f726be509424f8ed9285a549435f9bdd1e8650e442b8836a6bf19d499ac4e12a494b064df99250e8e24144dd8f012582509424f9a7d1db213dc99a4f018dae) (q (ReplayFast.packedGroup 6 0x4b3e96789b72be2271cc6289bd1d462714441986f214a6dd4ac889bb039e59d4ccb963308b2117c1e083af2be2271c3e29b7513766a24bd989bf11064294ac898c5137a073cb3a9af9364a608c85396c7305a6f64acd9415296606dc97298ab3309665e4db92cf1d462714c3795f1138e220c8529591318a26f4dba89bb039e59d43e29823214e665cd7c892b230a5b1ca82845f07820ebcacd89bf36c26c94c169bd9282a52cc7fe98ab25ca0a6c8e891e11daa53badb0d5f1138e63144de89bb039e67e44da807b36c25f14b3d81511fb958ce4e3888335f226dc4969770aa0b24aca8292332c6561beaf889c7138a220c4db986f21624c74b1a89bea16357c44e289c7110626dc8589635137d4c76af889c70fb21f5c9199751138263144de931d06966a6cc018239079e61acbcc89bb35124f8cbf88ffb095e1474d9a586b851a61aabccc9c1138e220c30a8989240a5e64ab950b1b18a26f44e089c52be2271c7518883304626244dd93e330de6a240e799f9259e26dc98e9afd069642c4a7f812526424b9c82d8883230a08e496c986cb0df2704af889c7138a220c96789b7318a26f44958751230a61bcba887d90fae48cc47e9633120a55344df960d06966a6ca909aed10c2602443089c7110624ac9199633137e1d4447e89070c2a465c9cf8f012c0617342e591f736b160264dd93e3301226ec0e798ab02ba53fc83b97fd28216026c049915137e0574a7f90771dbe5042c8ad5ad078258e4c8a9666b01326f44e093e3039e26fc1a595212c1a6024b1c91b12cce53fc06690b4b5db27044df834b2a425834af889c7110663144de89b50132075cd769573236a465c4dd93e300f66024b1c981f1376048cc5595912efe3b149748ec925f1607ec0f91b1019a5662c37c9c51d4626dcaf889c7230a1d4449589c111064b3cc6289bd304667e44c489bb039e4f8cc3788612aea6f647fe878b096e4e1c4df967f2e3a01cc03183112a426914c1794ff20615c7649587512be2271c441982337b23ff443093f92aea26244dd98c5137a5b1c8c29a9b079e4b64c04971d2be2271c4419423334e5eb2a11d41b28463b2ab8ed1d130d961bec6289bd138a57c44e38883304626244dd81cf2d8e1d444e089b530de5c74ae080630622579c01f9103305e04940ae9b60b0df57c44e289c7110626dcc3798c5137a3a8caf889c72d8e27144419823131226ec0e79aed33065c5c6a389c1229234cc5e7904b182a4f4c62c8b5f207a40cca88999f224a44e49e48c2d183e30d44da807b130667e44db91850ea224ac67b8d7123ce608ccfc89c71d8a65bc9259aa0a3cf3ec47e18dd70b4260dc47e9633120a241c6718dc3309a4f3cd0493d529a25c0cc478df3276643d49d292271bde37746e596cf1a9e34ecccc8cff19d660d48f394fb2cd961beb1a89beab3353fcacc58abb15661bc97c53878ea24dcc430892b2c661d749c35bd990c24fe44419bd9117e6b5cc165809a0ee0f04c0452d98ea24dcc430892b2c661d949c3d38725b153ee25694fa9d4757c44e38ea311062712751cea3137e438c4db573da41e55744958f0b0b5a5452751d5f1138e3a8c44189c49d4763144db95f1138e3a8c4b487c5214a5cf4ac889bb30be6c8a751c341318a26f405392cf136e57c44e389c135360a8c7519137138a461423397cf1dde3bccabb83dd07c6588a751c3411d462704c8f89b72be2271c4dd89c5230a465c12083cf236a259cb225b23b32e429cd91591fa1c626da751c9c105465482c9edb1332793bce77989bcb64746ac49997709de706dc7795809937a0574c0452cf936e63144de813d138a600eaf89185138d6b5ebd6909eb53751ac10589c30ae2259cd4d5717938e1f444419716ae47557cba45b078f766c1aaf8d5f1136d4cf6216933cabe31d44af850058a324012af8d8c52be25c8c4e29ad7137a0584c0192cf08ca24ac43097711fe2221cd9152cfb18a57c44de81613006073c4e2967502764b3c48289c3230a11144de8161039e3a8c82f9846abe36b5c4e289bb2be26dd4c8f55f1938a26ecd6b9723138621c42b88975120a48a4cc392332aba5c6449588fcb23f63144dd89c535ae5c8c4de991f2be204f42319b45285626faaf8c9c50ea224acaf888852ee16c1e4c99b06abe35c8c4e29ad7137650ac4df98c5137a647caae99873292557cd4c591f938a5c8c3a88861334e63144de991f2e462714d6b89bb285626fc231813d2aba24accc395f12ce259d40eb923110c2557cd3e96e909623c348d287111f6615ecbac567182d205ac83b9670abe321841b9892b1f760aec10095f13701647e4e2892b13765574d6b9723318a26f43a88861323e2714b9188610ea2669c8f99ad713765c8ccc389c52aba557cd4c51f3a3e65c8c4e29ad7137650ac67193bf0ea245ac698892b19ee6314d668c59137a029ccdc9371182a110421d81b9036e4f4c5e796d52f4a4f14ccf9139309a68dc4429770b46f682460a89bb2856338ccc39a371b8621846fd892b19ee69f4b7498c71e1a351c9e69049183e68546758cff333234ec9fb8d4f27a24dac45694b7346a5ea48c9536b8ea224acbb851f3ae4621843a89ad71376661c4e2892b2aba63144de959102d205ac8f9936b0f920aec82f91a92bba3ed48b98faf0e2e5504dcc938732065c24a578fb3329e) (ReplayFast.packedGroup 6 0x3ebaa1dc9c30ae2434c48c849f28756a66aaf9a98a9bb5374a475b359376074403d92189ff72354bd45803abc65acc8e35833a7de4a4487a9019b0164064913520fa41e168449697bcb0cf16c42db9866a81f24b42d089c72242259c482903f2a2a1894a0753b3a7ae375c9d9525d99ee68bc92e53a5ad66400297fc29525fd64f6a7f9320a0a341446a74e89ad7a65dc7448e8132793a966718ea4a0a330b44dd967720a266629d9d3cd27b24ecc9d290f4ad8f667cb634fcf93063f3ac70d3eb1ab63574c709832b49b34c4b5e8d4f349960ce410881b30656c4e60a9b1313714e969d292271bde5b5c9f6549da7ae67ec87a980b293a37bc6eb951ca697160c9a55a098b4224b4b718f66ad8f3ef4b639a08a4a3661c928975eb6275accd8956d7adae370a9ddd8b327753dd67ba98b2b2c36584c594fc98b42160c4968d5b1aba4724d92882110366c5c7e44ebf9e5665cad2fcd47229249749369a5eb30b5c0ccc25a4d9a626932c85c85b321545bec9b9b829d0f699474396e6ac670d840589632ad9b5b348b759859fb66612d2dc8592fc1468e0e891a2a69719d4a5787112695497667b925d34be696c74c4ffd99ee65e47fe57bb8eb66762c15d3d52e0660aa749ce931f2e3eca757c75112565dc475798ceb057623c9d793c9301643d2a59cc2d29663ff2752d6b320a1633ec6789c2b5a30d944dd807b03a21d5c4e198cf22425eb4b8c9ad11d4a3edcc15821b29fe3eb4bdd8eb71d7e4c8aa93cdc32292351ca939802b6870584b739b42b19f510c44189c702c262227a6c92d10e23d32cc2d985319d4c764419830aa9f615480d58cf9b866f02d8dc37905766c6ac49c9c72f22624abf4d3cb2fd2633ad16da2d311e553c9ec931d226940666eb93ecb42321c44419c0f13856c4e6a396cf35ce356c6ae98e127ce206cd899220a02f26d403d901734224062c01cd4f30055e660b4816b3639600eb679bc0b2f734c4b5e8d4f27725c0cde09a4db49a3c74cbd5bc1a7ae4b4c9d79bc121e94c766ad8d5d2a3e4ebc4108fe72c875e2cb2156bd99ee5af2858cdc32a9d52c642f94b0b5636ac44e157c59f3e17bad26cd3113825b3cd26997b99ee65ea76ac9c71106260c95f51e191f223d43ac9172ab2b2604aca59bb93761b44a1797ff2b2266eaaa7d3d725a64ebc7f39bc1b01659f46eb951ca50b480451c9284b0676c4cc195b279d123a04d935041a0826f04d6c903918b2553c5f051d18d926114a194ffda66e696cc6a5999b332696cc3a5b61a2924f2aa82cdef244d65fe9e7970332fd6616cd693d9275e43d4c0596d7279165fec47965f33f64f24cbf56db9bde5b6ab21d3c930154ece6fa93b2a52337d4948567d9bea59f2913cdf5244d67ee6f99290a2a337cc8a853c99be659f29e6cdcd1bb94fbe6e593eeb09333b4c2453af9bf64ebac67d8cf279944e689c93ccb4bf697c9e4525db19e4f229e5d8cf27954ea69d4925cb303660492e58d5b1aa67eac3ad8d51a796666ccc8d3ca4434884a6651b7a36e26dadafc60f36bd46ae8b991aaa65b57349965621ad525882972d2e530e940ae81589c6b45739e4d1556ed920e5bb2deddbdb138d3c3e7879642b157667c8199124a59324c496457258f0e17a29e1c5b52f8e4f0c2f197252e3152ceb5999dea0a333dccef905129994cb69969330ab3765bc7d852838bf217f49415bd9896e4b6ab63d861306946becd391aea347468c4da5b25a392496435e85f0af67351c8a494d0b51314c47b358699a8e61a2b19c04135295a864da81d12d41665e46d97a8b0cf619c4e3586fa75230d29c5c5b127153a8e4e2892d34ad66e68be99b8a13f26ec27a86752d493dae4e288831ed56d7e4c985830d866d7a9a1cc152a31549e6a391492a4d6196215843d2bd16b8e9f49ae29f234524d004ebd921e3af291fc9bb0da243aa8d5cfaf2356640aac6c9092b19428e851923ea467353c73f9976a3d337a46f591e933060e9407f9232a34702bc8d152e5937e0f3c11c8207050e4b9285cc5a12171550e4dd86d1138a160c86d84a92a853e5e7cb8f9130c94ade13f827d256d46de87e91b713a561964e2871330ca4d0a815c95f205548ce08089d0b78f48c477d500da3264724806593f9cfe64fad04ccf7333e61347b29a09306a6f1cae156bdad7a34eab9ec9330b426f3a965c9370b06436ac19cd4719ee4facc19939caa8f24dcaa34eb3a1123acc7d95a9183924acaad6c2af0562576aa4ccdf329313a7615184671d39423649988790ea2481648290de9e9b24142d088f8a99b33dca669000b17362e44da4f499e923d3480f597bad9e6b9ca8f997b27cd6d1e2c18937096a1b4486d56a180f6457c1ac96a12bee03f4cc153b5a76a6d1a967d8b32bb1585e33c9616a933597ca4c55f1abe263144de89b7259e510c4e29205211a6be4bc895ad125a5dc2846d5f1138e48144b489c5259e510c8cb89baab5b0eecad64e8b92d218544c48e8aa40b1d444e089c5259e510c4db95f1138e63144de892b2ee20eec1de9205137656b4ac8815f211a26dc96794432c6a2712846d413138615c44b3890525ba4234d485205877a510c4e386151312481496589c32e7a24244df941306963dee02f9602a59f26dc96795f1138e270c43c89050ea25d6a846c9c7257a42347bd87d9116222dc919909f2a29))))) (q (q (q (ReplayFast.packedGroup 6 0x5ddabe6c8e72f99561e8748d311d02351c6708c592be22f844dd926b1856561c82789b7179e412cdde98b322f2667caf189c1137e271460a94a5306a3e8489c928f108235c4496912b2c6a1684484955d2b06370c94e89b516be4f3cab59a0d32fa61dcaa78d4f35ba5c0ccee8fe1246e1f6c6ae96cf27ae4b4cc1993eb27ce2d3480059dda0966ef460a94a5306a4a3c5f09a0d32fa61dcaa78d4f013255ac8958dc30b4224b46b899dd23ea2d3480093e735ce4f5c969983327d660748c980f33316480425b91409d0326fc874914b13815c164df8747138221044e19705287d48869db922132563a04b3650e9938a43a44df9073136d43a64e290e9373626fcce29580acbb4facc195581938a5604dcd89bf1386597488296592cb626dc787859d0d522464b42984534de6ae4a27929328b65d54be585dd20f9513e4db8f0f35721aa4c2285df0d4543a64e389bf2b026e6c4e290e9136e6c2c2319164b42f63e4b1a50e99376264c30792110b06642c87486c3342e270cb2e965b220a513c8c095f52cb267acda8948d0c6e18d441f9b5f344a1bfc4879782b7376e6c4e2947f2b0226fc4db8747138e058421894a92b6e58d4231970b110a221cb5a82af05623cccaed89b503a259d2dcdc9c52b0251fc4df89b70e8e271ca54846322c93cce42e8f32b0df4ed45f093a730dd43964db928f136a2d7cab590e4a8ff27144e189bf136e44ae4389634a297216439e88410f7620e2ce2c9c702c27034ce29888ab0356044e289bf2296270c89589bf20e626da895c9c7381a42f44db5853b0a6271ab14d7ad2c51452e4df89c52eee16844db5581937e560485e89b6ab0356044df8747137657c44e285832296564430a89c7054e118c895947f3735452e8a585b50d866e84a5e90eb138612dc4e3843106e60a9c884970b33f245f40cf948b24ae3f4cb5c514b937e27148a59073136d452e4df958124b633dc67095f1137649ac615958718b2413c9e28747138a50bcab58dd72292351c6b889c7054e118c8a589bf138a51fcbbb514b9386370c8a5912b2ec22d7cce09bbb1e3e6e74b49925d1d324f3c99b97b32e06623c9ec8c15137e496c67b926b1a8e33846b88be1136e2f3c9479a0d32fa61dcd2898751a9e5b3cc198b4d273950be4dd89b5285e5d7c43086131fe550be49989bb136a1b44a1784b537326f84aaa557d8a4614947fa5581937e56044e29073136d5606ac089c32afa26fc3a389c537b652a44db57618da227142c1892d33f245f427b85350a761504bb08f8325256f6e4e289c7054e02644dd8eef2e520dcc23192e737b64424d138253136e5204a9192b8ab0326fc4818747138a24b443890df136d458eabf8747376242aaad8c9bb0c2a24b444189892b62458cac0982330ce18e43eb97bd31fd55f64df89c5125a55f4438962b136d55f64e289bf2afa41cc4db557d938626d44e289bf136e548e4e38431054e26ec2c1892d0e8e55fc2d0890921be56dc47a9173221260fccfc9522b0df61bcabe9970ac2f26ec9b496172c1550f649b873d2cb626ec2c1860f0d8667e4bef921124ae522c38886770ce23ecca1e918b119e3af29aad35513753c7e62c8f1eb0f7271c153891930f626ecadb8431221260fc4e298dd33f2160c7d994af2d4a4cfc87f8f551ea2233c468912321b2462ca1c9328a1cb30ac4dd8be1179e4392dffc9190ae26ffc80398a0b56f26fc48c89c112ea21043819ab6ad37168448c969b2dc651ac37b920325ce4ac4d969921253a4cd67d994af26694ac648c8fb5093a48bc9585543938e56dccf295432e5243c2d37d68534de57d2a91c9bb0da2548adffc9bb09ea675c2c1965d132626d4b8d909f01325644c909bcd37fd3c7eab998349e2f675c4da89bb1326160c78b8f1f213e13d4daf959130825c6cad69674a2cb675c4da80991376160c4e383731dde679488482a737b656440b5816908824594d139297028e5204db55a2393761b442b8942f3446648443a95eca0171b44a9d4fe3ac8202647f152858b4224b49424fe383a20584a639bcd1fc6402ac7dc859137e1cf44209b070e3a24dcc7d94e6a55b25a427392ad27e968e64df88410e861bd4d1c54838c2a25a4a944e7d936a468c04c81d12e7e39f484395d3018661c2ce4d1c93392464ade3da4b378e582ad8bc583137e2424aae9b16b4475ffca1799f93445560ecc397bd22e54d563689354b62f26fc3a38841362e1bf4ac18fe129056c5e7d99b17293d520e4df94833085665eccb9b24b067370cc1954efa9de6a42d13d7292449550e4e38373137657c4777843124a60a9cded9729244a67e4c1f80a304a6550ca4092b8a53b4a744db50ff8d7a43fa95cc441136a0d9402095ff22824ae47e9917ca0f740dc83d59759a8e4524cba5b27b2ee6c9caa75497936a02648d192c2a2bf4e847e3915ea2cb271449b89bb0b0667e439e916510b20bf417c909f292e6c14d1384b7323248c4a445b6bb3f20bf417c9b6b136a0104b1f52e7828e05147735573b7762f844db8bcf251e6834cb85a338132583cd1989b4ae9f6804ba79adca8c7510ca315243b7623ebca5398e8a35f1cf443091aeb3131f14cc455b193761b44ad85a9f938e1f14d4f5839ac0660e49215535979e412c7de98352a6a5292a6ec61512d25372a47c73d10c2669c39e9bb12afe) (ReplayFast.packedGroup 6 0x5d369f2974d2cfd5dce4db97731e821d44499983f138627144389204b07f57c44998751138e118c1539609137643a41a583cf08624424cf2960d138a60fccfc816902d648bcda38583285e41dca08809921aa0bccbef96171dad5dce4db9773138a270c3a8890510e25d6abb9c9b72be227044e384632ee60584222960926f641a415d82bd2bb659d491881d1136a218425a87510b4224ccaa59701300a139c7af8f5723ae3d8c7bb982caee727144e096ed0ea23d046718cf7137649ac62c8c152be22f3c8259bbd18565294c1a8e991a8e34c45f097732a3262acccf953522724a3c4e3846321d235c4da3942f29622d7cab59a0d32fa3a24c3b8d4f349a6b74b818fdb1bae49ac9478c1517c26d1c5af9a0d32fa61dc49985a10b0643fcb9e8d31138233dc6a38ce3335a4f649139b4716be49ac60a8d311382351c5f0951d279a370c7fd8fc9169a4fac74893e6a44f4a447f3980b2a0a489cb6b99ef228e4fb492c993e9e831d1c4db8f41138245e48749b8f1386271c0b0921d08c644bc9f1913f28860df41bf95db245646a4e08876921a56e3ee0689c6a2f33d044e09179371e45e47a089c1138e118c4e2892d253a21c4aa1529d86e643a411c83cf1382082cc35843135d264c2dc7c9c5138624644dd89c708c643a47fd8871371e4a74153837d06fe0efcc508ee7136a55fcd11529d938624644389b8f13763fec2c1846335fa0a9c94e98a1295e4d544da92e72d364f949179bac9dcf4f947735179938a57c44dd91791386370492d8cf724d630ac4e38f41138234cc2318c591ae26d1c7fd919510e22d7c8a49bff1bae6704ddd99611e3e4d0c6a39021333e4f147de9ac329a24f3cb8193d5311e67ec7f3980b2a0a5474cba90e52d7945e67a08d3318b257c45f085a113822d347ba8bcf20966ef48bc999f137649ac9478c2b275665c4c1a8fbd19ee68bc92d9021278a24ccb9e8d71138a375cda3942f29622d7cab59a59182a65e4b5e94cd36c23e44d719703335a3f6c9ec9925138a271c2319164b24b61a4c198ffb324a21c4c3d4f41936e3d04d5989c49e83271c1b9884108c63d040b0937b26e6558c4da94c7028e05148304f41a1d23d049ef87c70f8626ecaf89a33136e529c8e789b537b627144e39b1b136a529c1b984632dd23ed49438f272f326084b579675210e574c85a842d1d554f7eaf88f41136e4f7c4dd87c70f86438c41489bb0f8e1f0c94396e91389438e7f890e3138a24cca53858329625ba487f8f27313242442f788ad1f0e22ec3cd879d23a6436494199332689473ed4c8933239d3d067a08841107247d4ab19373136e271c1b9846333ca564488499f9136a26ecaf88431138a160cb0b816b21d205a483b8937054e082c1e785a1243a6d5cc6f98731d964d2cb52936126de3f4c91897351d2a42747d8934f25cd3d06af888412ac626ec9b9883921d23d044db85a11eb656444e38463136a0dccdeb9b1b2d5e5c942169231210e574cb3a8eab21693d6e7a089bb21d2210441c95f1338e1e1c42f878937ae26dc9ef85a1379e17bc87e85f712de3d6cc9187670ed23aca755d5db1d5668aa7a0cd3110824dcc5af9563136a55ac41c8831338e3d044e295f11856271c4dd926b1e3e31648a58c1517c22f3cd0689b7251e65f4c3b96bd32c26eec8bc999f1f7a351c6a79add33824084b9d91391ae25c0c7ed8cf727be18444208f4910be160c49b90e32256654c2d0890922e6370ccdf90ff1e4a48c45a693a129465334d8991c89e833d044e251c9acbe47249f393d72cb93d064db884126e620e442f99c71062375c9ef95f1251e452c60a8d31185626ec9358b5f1e3e31645f09961377645e4ccf8fbd33824084b9d8d47227233dc4da956b1ae23d0435e93a1179e6834cbe98772d7a353cd6e97031fb64f548958dc3311e67ec87a980b2a0a3a04a8e4f41a7be26ecaf885831e8225bc87e85a120213d06af889bb259612cc256884132a65ba42d0998b1e823e3c99a4e81969a6c4a874d0e91d0250fc4db89c10f8a26fc420901f0a461494855543fa87e26fc85e89b6a87f26fc3a3943f138e685c0b084631d0226fc87489c1108257c41b9937b10621a3434886970d2a26dcb2089c1138e118c0b0837326f626fc420844520d250c48ff97cd29cd50fe87489c1137e26dcd5989c4ae4b1e24b925a17938a26fc4dd8e81342e26da740c9c5137e3a044e39073136d3a0674090e9287e2712d29c9b50132694c4da4e81937e3a0485e89b6ab0f52a44e24e81936e26fc87489c11d02561cc23844502c20dcc23197d535ce26fc87489c12b0e611c222816106e6118c83497d50c2a118cac38161137e43a44e088410e7a68cccc48839136a47d40e8807b2b563f8ca55981729ba648c8449b6d36416b9e231844502c2210439e9a33331220e44da91f503a2531cd679087028e417adb6ca3736d9611e1b98161088a118cbea8841308e0aec15e95db2cea07444da874726e5561e87489c11376561c4e38615353e2712de3dbc7136965fe6988fa1322644e4cbf59139a623e8474c8d31138253449dc99132325663e5f0998f30ee553c6a79add2e066f04d7393a527cd561e4df90e91382561cbd18747137618543e28969108224cc4db89092c56544ca748947295e5a94a848f45297e1274855543f937e1d1c4e1943f0b6e)) (q (ReplayFast.packedGroup 6 0x694cb69907b20da0dec75d8eb71de246348c4507b936a26ec22281612346417cd29599bb33626daba9c9c513265d4cd2d9ac9317a1c748b99921095a13ec83d90dca1f343e4dec8790b33757c4ccd89c1136a4d1cac189c4b05735c4ce69a013055560e2d0955d2b05666e9a3999b2041561e3a39586b0af35c4b9d9856a0432714af8892d20424efc4e092c92fd65bb42d09753330e57c42c190ff132607443dd809906ca69cc03d90171df6605c2fd85f720b21974d07871320fa5f2c4025987925a1684cc397bd2dd140864e28c592be22f3c8259bbd20422f84c598c2b251e4efc9a389c1275665c4d1f93db24d660d4b9d8dc324ce55ac6988d7133ae42e45af8ce3169a3e84d2c99cd2a9e4f3cd00970337825b3c9f48c152001615ed6193cf27aa4ebc87a980b2792623cb8194d11f4242f46715583925a661cac19856b5bb353c69889c11ae244e4d6e93cf2e066614c4796cf27b2356c6ae951f275e2084b2190f4a77f43a49a395f1217a338c9df8e7b1b86270c2d0875112663bd4b9e97eb06ca351c04c956b13825bb49478d3118b235c45f089c51bae160cbaf94b125e26c945af9147377665845a69a9d3302667caf19ac3279e4f549d790f530164f24c47970329a23e845e79786b33724cc3a885a133354bc6019828d007603cc978914120455fae9a395f10b421d4449997eb2be24d1c2d087511382565c77a97e0ab2f57c49a385a1276a24cc3a8926b138231644789597306a65e47955597938a4d1caf89597217a338c9df85a1138e115c22e8be1276a62cc9478c592ebe2d34d4e9981333e4494c0957eb936a1b44bf5954b371a218425a900b2d563cecaaf8f812ee15f863dd8859259224ccb7685a1138a5d4c2c189932fc21c74b7490ff09f6679a795d5f1251e2f8460a8f2b169a6a72cbcc9332fd6661caa58f813531565eaf893b5251e31645f08bcf182a565c9d58ebeab2f57c462c8c15179e55acacb85a117c24a3c4e2975f16be2d349db55979a8e34c4af89347276a62cc62c8c152a3262acccf8cf72b2e44e4b9e89c11ae265e4b5e93b91a9e5c0c7ed89c512661d44b7685a11ae26f7c2c194b12162665cb67582ba79e60aa9dccd471a622704a6893b924666072c09d5f10b4224cc2c190ff29625d7c67b89c12dda351cccb87512be224cc2d09bdf1b8635c46989ac3279e3bd4db8809913825bb4acb8e9929a25c0cde096cf1a9e65dcb6199ab320a604cc998fcb039263cc25b92010bde53c42e185c72b6546a64dd844502c20df41bf91a908c626d4a4b973f03a265bc1d5967b2ba54d1e4e39347136e510c1b989c30b4224148995347936e4d1c4e38463282226ec0b0912ea82350447a09a0313853d069a39411138e118c7a0983f21d20f3cb0699e5041608e40b4922f20ba6592c1fd83f3406270a9a3c9b7138a4d1c4e1890510e216848995347a68e26ec874906528223d044e3816108c64d9c1e7823936365abcb0482bd05de0b7421695db2902702cb3a83e1038a6decb3195a5262e4b8406380bb22c1529661694a4a0a726d45af956b20a54d1ea089347282241944e0949113894d1ed0189c2a92357c4b9e89330ea25bb496485a1292221643dd8f4113266c1c38e9b470b0626d487f8365268e6f1c41c99c71efe45d490f92e4a94b3054a525065936e4194af889bb138e118c0b0960905760af4aed967503a226d425a9231088a2704834941110b216843a889332e024774c5c90cf1eae3d8caaf5065936e2714a08885913821eec7a089c708c643a4af89b0734b66d1c49b8583136a026483285a125925bb43a8949b359252d425b951b2cfe5c6c8438fdd20be03c4b04972b294259d485a83c50196031ca02571baaba1684da389b50b06264c918971b28ae13ec8d554a19326564491796a51f765282832d5f1368e26d404c8583126e6c1c4c989c30ae23fec4ba941510e264848329b2d1f6613ec2729bcf2e3655ec2dc909ca82327148748f412822271c153977335fa48944e195f1136e118cb0489bb10e26f5c0a392e721e263ac4da9bad33f21b44bff9a08b7af57c48748f412ee650444db89c708c60a9cb0489bb35fa48944e18871125a1684deb974d245e63acb3a97d9375a67e49189b111d465d5c7bb84b3324148964e38463079e58349125411936e27144e3977308c650440a3814520be58244dd85a1138224b4aae9a291e8243a462c9411179e271c2318147028a417cb0489bb18565dccdeb83b30472351cd8d9799363a375cc7591a92d5e11046988ce3277e57c45f0904b377a62cc9359b69333e578c60a94a5306a3e8489c89c7085a545c2d0892d21fe2704b76928f1ae25d7ca5889b516be55ac03b9a0d335a37a48af998323d20e140e48e97228566b6cbe98772a9e353cd6e97031fb64f54ccb96cf335a67ec7f3980b2a0a4f34ce993eab453270c482897510e26c44a359a291f6e5452ce9d9d327cd665eccb99c8a82327142d0941121d25dcc11c8f41138e118c1e7948138160f84c4b89c12dda271cbb995f137ae43a41e7823938160f8423194810b425d7ca588281050626d473e967f01325e64c8696af2cea5dd49188fc701ee40448b490fd1fa65652c4bc9bb02c24d9cb579675085a0714dbd98972cc60d5c92692e12b7e00cc830932125ca571c08195d0a823270c48288712265) (q (ReplayFast.packedGroup 6 0x4d2e4dd860f138a24dc4e389c330e64d2c9295211a86626da9a5d9f926964842d98c9c731f25eac15384632be2271449b8099268e43a40b081d1088a6cc4dbc91bf36aa26dc7cf9747096e1674dab8e8d2402436c94d95d50d1e55ec7ac91eaa453270c48289750ae248a435487592e3261149bb8f3f0c794b6e2f885ef0d2212dc96d8ff0a2df149429196a922dd474628f892d2bf647443ab96ccb1f326dc4e2892d268e16d44e398f902c2270487496ed366e6d9c8349443326e4684a1991d534ca65b4b4f927913861d6c3ab99cf2e3247447f0837b1d0e61149bb8f3f136a41ec018804128b63f54c859a95358a47d4996896f248141a69a386a92be2271449685b520d2573c4e389c520d24d1cd9b89c131f2676cddf55cf936a147cae786190c364784dc198192ad94686a2199370d5224b42da846306e60efc4e1897531ea6d74ce7861b26ee3cfcabd91a0b03312bc2e49818b3b74d1caf898f9138e05843549b3736ce2714a1981d113821eeca009bf70b6a676c348868f32165bb4496844506ca01eccb79a732bee3e7c97598171f6212dc80b8fc3240217ec2fe90a31f66575cd8697b10ffe200c40091e136e623a49a059db938a24b42da89c71df7111403d9a731f3e3beaddfc1d12be24754a1986a9125a16d40b0844500f63e7cddf851f2b9e676c7a55bbf83a26d9c1b2807b377e11140b092eb32de4264dfb907b34e6405c7d88eb71df617ec2fb8fc31dd63bc43478fb32bae4bdc27391b52a4941a6c7c89c1366e4d1c83489c4a803147cae7885d280218649fc96a2a0d3271c231892d02c2705c22289c320d221c488298f535621d649cd5b37938a4d1c4e398f9138243a4d3c95f119ee68ccd9b96d1136a270c0e89b0b06e627149a396d113862704d9b89c731f2118cb449ac92f3a12dcb5494eb31255a264e293472da2270cb4495f117c22704d9b8b5f136a63e44e38bcf341a4ed494799612bb2471c698956b185a0584231937b169a40e47de90e934f244948139367267a07446e19a332dda24b46eb85b51ae2351c222960936620aec15e996f227230547cf95db279e440494d975736626cdc4da81d10ea268cc25b94ab25b645347a983672bce6a3406395ff052a081c9715757aeae48042f786910d963bdc2fe99a32742472ca688ce327aa4e64b819a4d29396c2e5f089c1366e2d7ccb089b52ad62714b688dc313861d449da928f125a375c2da8d7128666c2cd728c2d2bb2338cbce8ff1169a351c8fa92db30de6a74d988e952c1612dc9ed980333064804cbf8bcf208153ae1779af4a45b3cfc31e539ba7363ebab44d5f1268e167436198f9138243a44969689245a53ac25b967f0c1e271c1b9846302c257c4e0b844520c24944834814526426cc4a9497c91ea54cf61a983d708ae4cf2a19c6c30c1e50cc29185252aba6e0ac7cd3472be226dc4dd89c1138a1b0c30794330a461494354859d0b0624b4a76955d31f25ba42f897191fc26e94c8185c334314fee4e184312c8a4fecb7357bbab725eec8c75347a68e612473d89c513763abc4db57ab82d66b2a73dce7b136d5cbe2d085f72d125cbcbd54e7ba68e39ec81953c78bf64f1a819d033136e57c4da389c4a06740ccac19849138643a41a589c7054e4c641759109288662f2819c9b71b8635c4c2491492b0634cc6a395f117c22d7ccb09bbb18b243a44e18c1520665464ccf834b138e0a9ca9096b3268e26d44e285830b422f3cd068ebf2e766b0c9e78dd701324ebc1b292f13306615a9d7c7511ae233dc7de97b32e06623c9ec93af21ea602c9e4967d3306547473f997532ee3a64a548ce2ab072714af889b7268e560c87498492dda271c4e1843104161684496858321fe264c3dd92c90ea26f3c813871d360e6c1483799d936965d8aac1c9b7268e57c44e295832be24d1cc24926b18b243a45f08bcf136e2d7c4da956b138627146b8925d2a6630ac5a68dc3136e4a3c5f08bcf20966e2cc599a0d3302667c9dd8fff20ae338caf1956b2f0e5a4cd2f93cf34b26154c6a97b32a4e61d460a9000a4bb4a3c8259b8b31666834cc0999f27763ffc4e2905719c6578c8a48d471b8635c467b8eaf309a30ac5a6978734b23a6492e8ffd279e5ecca939999182a3a42a99c9b5138e0a9c0b095332346614a82bc747295161269a389b71cf626dcc2490569d7759d475d9218a0af415c9a389c1333621743dd93f90b421d444999adb11e245cc4e2599b938e666c4dd8445136a07440b0807b32de026462c8bcf209657c4dde92d517c262ccaec928f20ae4d1c4e093ab185a65c49ed973b0b42370c4e18d3122965b4cac3906d36e24adcbcb97b6a29726d4ab58b5f24ce35c45f08cf71f7a1d44499914b339a338c5a693cf1d32414ccef9b2734022714b81871d37825ed4b6798371db96126af8928f333631645f08bcf20966ef49d59ad8b4671d44d195057a0ae21849a389330ea227047f8851d0a3226dcbb891731389430e6168be1179e55ccd0690c2a0af26d4ab5999b185a316482b8b4d136e2f3c60a8c59333657c45f08b5f32c26eecaec999f251e26d4ab58c2d1376677cc2493470b42670496a973b138e058484c8fd91a8e370c69890e91ae224cc7b290bd2dde44e467193cf32f6663c1b29bf324c1694e4dd844502c226d4cb7807b03a2426404c89c306ca) (ReplayFast.packedGroup 6 0x6a6c21882a728dd3e5e3a89939136e43a44e288831f2e26ec74589c135360d2cceb89b501321854b2991b5130e427ca179831138624b42d097c720e66dbcbb8823906e6492cb068e9328de6c24843905c9f2f2714c9c8987285e60c44e1892d21d2220c4db85a12f8e44848399b6f1f2e1d6c3ac87572e3241fcb148fb7138246d41a59a9b27f656e474299309f2f64e43e890e9285e57c44e289b720e624b4441912136de5dc411c8f9712d26534dbe86252346261c3e885a1125a220c42e979f2e925c8c9b9985b0e36640c3f0880509e66a228d1c9b5234646a27cbdb6f3062270cc9c89c5110626dcaf8892d2ee20dcc874942f0472261c2d097c720e627041a59a9b30e63b5ca0e98871f2e3efcdfb828f2a623d9c749974914724caaa17d831138657c44e2892d21d264e444189b70b425f1c8399b6f0ea248f41b9942f1f52351cdb7983113862714af889b70b4264e491e837308c61d4467b907319c624b487488832f8e2f845e7904b251e6e2c99e8dc318b25d0c6b88161088a70344e08d310f8a6534d1995df185a5294967947b169a61744da8b5f2d8e4f6ccb998032ad665bcb9f807b03a2531cb3b9139309a421c7cf8c15028e0f141dc9a4d279e6d5cc3c98e120be59ecb5f970327de635cd67914d2d425b54b2f93d72a0a37bc8fa84b722a248043c7955721ea3bdc7c3966d23f150be4dd942f0c2a3a2c4c480991382695c1a59a9b054e10c4bd592312a4246cc84390769f536dbcc1889c3138a26dc2d09939247a0dcc7d48463224224b444190e90fa2261cd649a5b1e525e8438e907f096e5eb4b148fb71efe2704b3f97a724960a9cda193491ed653f478b93f2b06326dcc9c89c5125a220c3a89204b6df26dcdb789c3211a64e2db7d939136e6dbcc1889c5110624b4d7c9770b0636dbcc1889b70b4243a478c89b51ef664e44e0820b138a220c496969f30c6503cbe397711376468cd685b6f936e60c44da8f1906ca64e48748239079e6dbc3e289c520e6220cca69a9f2f6e608c4dd959133f26fccdfb959ab6df43a478c8239306226dcc9c89c1069627148398883281e61b413d90e904160d2c4da9b6f079e0d9404c993935ea692c4dd92e5232e518c8da8eca9e3364e478c95f1136e16843a88933306226d404c993921d20f3cbd989690f8a671cb7689c520e6220cca69a9f20563b5495f89bb2b2243f4cfc81d100f665bc85a8f9f0bde12dc259967f1fba65acb3d8fbb07820f149614f19a63a2712c89d9131e324ee2bd9d9392e863164af88be130622d7c5e79a0d377665844db928f3302667c892908d1b8626d4ab58f7b1a8e35c44e08d3322923054d6193cf138a2d3475fccf717c22f3cd0689b7251e6eec75f907319c63a644418751207e241c48089c11a666584cc0999f1f7a5eccb81908d1b8616844999395276e6c9ccba93b330d264ac74d99ab244230b430a94b10b0643fcb285831b27260c444189c4b06360c4c9c95f1371a6fd43e29373107a210c4db954b0b426fd43e289c5125a3f3c815903f21fa530436098b4b71b26dc87489c104160d2c1e79b8d327257c42d0957f2b621d1c3ab88ed2f5a48fc87483cf2c1a0d2c11c993927c62714a0997f1281e3ceca0d9602ab6357c4c9c95b12be21684dc689c12e523bbc874820b06960f3c11c993927c62714aed920f20e6220c890941d357e5834c439413051259cca7f956d264242fc972982300c66d0403999f936f64bac75d818308be6aaaad8d5b11389552e44189c4aaff55b4abf9886b71b3decc9c90e9371a552c499875110c26ec4b5692ab32721d44dd88861291e1f148539a99334e2712a47d5f1096a1d444999939138226dc2d0948f302226ec44788910c2a1b44c169805128a5252c08d0e913820f3caf884b5327260443a88933371a16848b1975b2c1a523c4dd86150da25cf4a579463300a62d42e185c7307251da955d2ab263a60c43b0888f11226a64aaf902910661c8c7d38f9d27b9523e87483cf2be264e48b1960d041660443a893e3251a2714890948f294e0f1411f993d20ed3deeb8b89c4a8c70d2ca318f7b25196186c3099111fda66ca828d0512d9d523e1e7893722420d2c25a9b99291e557cb1c94131fca490c3a990bf2f5a4af4a0d89672c07580c0319644aa8f218425a99a72b7a1c44aa351af90c212d47d49547aabe551aa53dbb110c212d4a5391af2122669c78e92092abe490c7f292e29e77448485f92bcabbf2184aef9121334e6a62aa3d0912a8e3ceaa53c8613502669ca5357fd82c20dccb3a95db2ffa6e02995c52b26556e0615d820137016a0643084b5224224dc900988d37321e2cd409126a353118c4da973f037202640b0947b03a2421c1b2807b088a628c82f91a92ff66b8497584270196031c77e95a69e5344847d48f291f5d63866a38d311382338c75293e731c164e6c9c89c5268e4844c7c89b7358e47548e889bb13863ed49f19852b27327149a3921131f226dc49686c90a3e6b1cc9c990f2bf626ecc45861b354a270adc7c2390696270c1058431079e6ba4b22905b12126fc41395b6f808259fa908c9b5268e16d44e298f924226dbcc7c9b8f3662270adb7db6f319e6d3a908d347138a26ec90889c52be24d1c4dd86c30b6a514425b94ed138e63e4bd590e9126e1d44cec84632cfe469c9a596d1136d)))) (q (q (ReplayFast.packedGroup 6 0x2d348005137a26e581a83ed07d2f9568f6af889b70b4264e40538933138a1d44d1e939324d66bd4ac895f1368e26d42d089330b0643fcaae993927266f3c053875123ea429415a9a4f02d205ac4df93fd121252c4af7833513825c14d8b96dd36425bb41b98675246a47f44b796a532a6456c2769492b5eb6bd415a816902d6595c85e89bea4d757c45f089b7179e412cdde98b3251e27143a89a3d368e2d7cd06998124d64eecbfc8c2b2ae6699c9de9125335257c45f089b7179e412cdde98b3251e2714c9c8751347a6d1c5af9a0d33024eec93597f9185655ccd3393bd224a26d4ab585a112666f3c67b90a5056a693c4df8ce124b6682cc9c95f1136e6d1c4da9a4f137e0ad4bfc8583126616849c980a7359657bc74e940704aa095c1de99e52e8e5c34e0889c3287a5f7c8da887125621c5cc90943ab4172704698919335662104d05837329ce6734a4192b51bae30548da997d36425f8c3078e9918b265dcc3b9a0134a24fa4d1a8fdb182a34c44e089bf24b626dc670955d24d64a3c5e798fb356e351c6e193e7311e44d49ec8b4d2f1a60cacd4daf52be224ccc9c80a70ea2168415a9b47136a66a48f28dd7088210ecde7939337be270cb7f89c1232634c46e197f9185649ac94794332ea631646a3983535863ef4a6893d1182a65f4c3b90bd18b233dcc9c80a7137e338c99e8e991d12353cd1693e732565b04b6194ef2da966a649985a1110623c2b7fc2b5359657bc21891852dfe66a4ac68243137d6bd649985a10ea2271c44188f0a14b57c4da389b53272271c44186151d3a42944e04e9d9d3a41cc4df57f9abe26d1c4da8583126664e42d09393014e1d44d0897f935ea6dfc0e884b713826f349659b850bde1b0c327967525664dbc06585c311ee0f147cb5a3d938a64e44dd9a11126626dc2d09a3d23ea23c2d1ec9c5327226ec4db89330b4268f415a84452ace66dcc9c9a3d056a26ec2229a3b136e4f8c4e29beb10c226ec22289333272029cade911735de42344e195f1224264e449995bd222e1c44cd39a110b4246bcc8b989f246223f44df97fd2fa23edc2e5956eb5df703cd7796f113860efc8da8571382244748505567a63a47928fac16102ba057cac8993934224ff48fa89c732726844af889330b42029c19e9b7f2ace26d4a71908d20e63f3c84a84b52a5e270c47e941d120e51d28fad791138168f64e289c7263a2714cdb93e3327226ecd0880a7347a47d443089b5321246fcd675a3da7c62714c9c89bb342224ccade9a3d138a64e44dd93e33422608c4e295f1327224cc4dd95bd21aa26dc4e393e3336e68442d080a733f222fcb80917b24625324a2a97952fa2170c47e5a3d936a6424d1e91bfb3f2608ac84c2b928aa5c3cc845823938e1f14c1155bdab7a1e2c4da84b706be6bd29f1c9c5327226ec49989b70b42270415193e3088a6fac98e91e4a7c727044dd89b7138e4f8c4e39185136d6faeaf89939136e27140539b7f136a2184ade8445054668442d09beb138624142b891bf25ba22e49f1970135de0efc88e53e3b2726dfc4da80a710c257c489095bd21aa4f8ca649546a7c74f8c15183c5077e576c8469408b36f2714c9c89bb014e66dc4da835f00f652acd645917921227044999917255a672a8efc9bf0066477c9805407867a0ad4233940704aa4b9aa41d4831381627e2ce89b5313e147c3a9874d316d6196c3289c6a14357c44da84b521426e64aaf954729c262347a3922cafa325a4af89121136a24dc25a9b992abe64e40539bcd2fa26a047ae96789f2f119ca2a9406b27364e47cb89c5382e4b1c4db5c17936e3e5cc9c89c51106705cda496c9138226ecc96861d353e60c4cfb9121245226d483d837b377d705e7cb99392d9227044e289bb3062705c4e1938b136e270c496922931e95b264db8f973272271444196c936921d6ccb6969f24fe43a41a589bb306224b4cfb912122166a6c4da9bf73706620c7db9ad127f65c5ab64c9bb138a64e44418f970b6a5b24c189c171f2d60c6c1895f11f2e16d44e2892d0ea2627c04c9939110618744dd81d1381a25a43e294212f22671cb46807b203e67e44bd89831f3e210c4db90fd25b570364db89c1137627147cb85b5327248f43a8892d31ea270ce0695f11f2e16d4c9c89c5110644cc483892d0ea269dc4e090e9353641ccc7a923d33b250bcc4f861d212a4a34b0990bf28b63f5425986cb2316274cd9f8f9d0f1d4a364e189c12c1a26ec9f1928d069602644419429283657ac991806329fe591406683c1078a08fcd6954ff86960f3c4dd96012c1a08fc83b94ff1d6e6cd2c18c9c532723e5c96389b6a85f2714c9c9121136d3e5e3a88f97285e60c44e195f1138a24b48749939110626dc2d097c7224241ccdb7933d21be5dc4480890704720dccbdb8e8b12d21f14ca689bb34a605849b998d1107a6c6cc81955f105e3f9478590052c5214f429c94469fcb26ec11c85a12ade3ebc7f28f230b92501483c917b05160a3414492311fb2628ccb35b1b938626ece06844502c2694cd8d9c0b1ce639e404f82bd2a8a01e4c38911125ca42bcc6b946b2662208440f8eb51ecd635e4e183731376058423182bd31ae08e499e9abf249a4c9c1449b7b20d5702e0b083730472118cd8d95db2cea702c9188f671f7e4b94990919f36393a2e4e189c10696) (q (ReplayFast.packedGroup 6 0x5472ca5d8bf3296502ad39c9c53272270cdae89b6a71364e44de86c3136a0d9403d9939137a48c49c490f334e66e9c7619564b63f6c7c9625471888a64e44de859d28e24d94b27909702ca059cb2c9b1f29e5629e5af8be118ae430cc5353a798ae6584c69999f1f423c545a693a6b14f44b4c2a5be588c26f92c22d939137a1aa42ce885922ce6d6c3a9874d3089644e74c8d473225681ed039939137a271449698a7138e16d44db86a923aa45bcc8798f131ee270c30d971934ca6222c53d939137a40944e298a7353d681ec9c9a0728ca26d2d03d939137a40944e289b70d526a7c4e39a07137e64bc11c918528266d744e15185b27226f481289c5136e1aa4d4f89c7340e16744df992f04724614ac89865254258dc9fd9939138a6d744db53fb93864fec1e7963908623efcc39923b2bd25ce4cfc85df0bba63f4a985637938e01ec222963722216196c9c89bd204a27144db86a9353e4614ac89865138e64d4c979a07137e08e41a5986d32726d744e2586d93864fec105986d30963c44144845503966aaa8c2d939137a26dcc979025138a1aa4d4f89c7340e26fc11c9097253248c47889b5d27f726fc1a589c3079e4feac97d939137a26dc2ce86a9138a24dcc979b4f35ca4614cd7944331ee270cac89888b25f2714c9c89bd136e26fc354859d204a64bc4da9a9f138e4874d749939137a40944db86a9138a6a7c4e3859d325e26d48829415313e59647c598bf0ea63fc403d84452c6e507ad74c9c308620dccd7489bf079e58344e383730416681c1a5988902ca502c83b91b12b224da40c6936eac6f0b2caf45a9f937a1874c1d9a9eaafb26f4abe9636a04b40944e3962d327226f42da931d137e27041a589b70d5227144969b5d22de643c4e198f7041610c498c95930c365eec8f097192f2e6994afe5025b27226f4b16861d136e58dc81285231fea6d3ab16d62d263a27044db9121138e111490689bf243a64e44de86a90b3a2714d028a2d36ba6e3ad02c9c1136e4484c9c89c53096270cdaec9bd220a6d72890d939137a1aa44e289bf263a08e44e0834b0c3a4484d02963733ee60ec81290bf2462583c4da8f3b362a01ec8da908f2cc2270cb6982c931965802b16c9b7327226f44df86a92c5a27041a5931d04722714b0f89c7136a681c90e859d1e160f3cb0093512b264fecdf8889d22525644c454f0b938a64e44de89c3220a6d76dae8f0b1e26148cd3d5b1fb27226f40208097363d587e4e089bf0c3a587c3e889c304160f3cbf6941b28dd4c76c9c89bd263a16d44e289c125de48f4e029ae52886271c4e1988931e21aa44db531da63a2704b68930b2b22622a985c9bf2da20f3c4e0820b26160d2c98e89c72b2650641b989c5327226f4c458165281641dc7dd8ed72b164414b2c9298ada327144e189b732725b444de589f938e26dc4df9939137a631449b9a4f313d4c764db89c5263a41144e09ac12be226d4ab59939137a63145f08b4d353a2d7c6b88cf719c6315c7ba93b5182a5464ccf984d3156187469991212c6e409478a85232cb2584c74c8fbd1da24de4db08dc3279e3afa822d939137a562cc1d5ac1937e27041059939137a1874c628937358226dc2ce86a9340a58dcd36989f208a48c4416941b00f6632cde4531db27226f430e89c51386441498e89c5327226f4c1d86a9136d4c76d8a90bf204a26daaf8d939137a67dc4db5939b27257c423289c7138a119c98e55f1abe226dcd1e976b0b42540c48492852f523f04c9c80a71266402ca9d873f1ee648c486484b71ff626d44999939014e23d41df83c506be3f748bf94552e4e41b27fdda3d136e4a144e18ffb13895daebb589c7137e26dcd1e95f1250a5ea47e085a13272029c499900b2a763dcc4da9231096e657c4e1933d138a23941af9901056a3f748bf9919048608f407b906d01ea5b9cc75820734fe495417d92feb2bf68f494295f1136e657c2d0900b3272029cbb589c7136a24cc4df972f02d205acada9900aed75dac9428615327226dcd1e95f12f5216840538933201654ec7b989b5096e27144c4903727266a52bb5d285136e68f4af897a90bee1684c9c893320165dac7b984b72b894a164dd95f1136e68f42d09939138a24b4942998b240248c425b95c4b47b68f4c9c89b7138a44dcd089949137e415c4e29939347a26dc89b9a11329226fcaf8892d014e1d1cde889c1356641cc2d09b172dda56dc484858321fe5574e07882d250e3f82e07c9bf136e2704d599c0f337626d433a82b50b0654a48da91fd2c4a5abc92b96a502d205ac7aa96332372610aa94c9bf136e2704d599c0f337626d42738675056a54a4d1c8f4f2b9a564430991831f5e66e440e88151ff212743699bcd236d6f46ca489bf37a23fdad08c9c7342264e405397f336ea2702d08d073137d44de4e29a3d136e64e44dd913713826844ca489bf356641cce075a11b42227144db9073138d6846c9c9a3d137644dc4e089c712d234c44e29a112be226dc5e7904b377a2f849678c2d125a168494780a7137e338c1a082372e861f14d3897172dda6a9cd7c979111e2608c76a82b328aa351c9028c59207e6764c8494a5292e4eaca6489c31b86667ccb989012f6e61845ae93c7182a7024af18fa133864034cbe91471bae6b0ca68987727a2553c6a79a35311e5264a8e913527ce) (ReplayFast.packedGroup 6 0x6c7cc9c89bd318a51944da83652ad630b45af8ce317c2315c91890f3328e048401d98e33366410a950d2a12c1e591ccd993e733166bdc8c953e7a7ce30548005add9bae6b72821d04327cd61564db9939137a63144e298551e9a370c67189bf34f2315c5f08bcf20964a3cdc58eff259e667caf186a93076643c4969b1f24da16d481296b528ca45bcc858b5f25424a6486186b90c3644b4b499b032e324cdc4808907218a3e6415a90249f333e649d082a71a6265dc6eb982ab0ab61544db921d28020ad48125401888a64e44de89c5137e6d74d8f86a9204a1f24a0089b522b2652c1e7837304723bfcc8798f7327226f4c6289c5329626d4b7690250f92643c4969b1f0b6a3efc03780f136b6186cb8c94572c1e459c9509265246212dc7cf85ef20fa54c2a2bd939137a63144e2990f0b6a6c7c4da806f36b6186cb8c9456b1ef63dc30d97191efe5884a35924d20b65f0499383f5085210b49769a9303c24a7a7bfd0250f9264e44de9b1f0b6a20c47bf92e520be0484c4258f7b27226f435490250f9250044da89c536ba643cd8f89bf212e63dcb10946b249a416c99390f2b6b726f4354909736b65ee2a2bd465136a26f4c8785b51f7e01bcbdc92a128ae5aa4c839658a43b26fcc2a83cf06e66c7c11c89b7327226f477f86a9138a24b42da902513820d2c510820b243a58e4c35960d310e6fc4ca5905d28ca6d749a996eb11d626d4c3e8ed70bf63adc7df80631d264c7ccfc98a8b0ab64e44e289b736ba270a896d12d30a96c7ec9c9465327226f44db9025363e3e844e397512afa5c3a7d0cfa1363e33dc671993918ae26f4c628be1179e412c4db928f371662cc5af9a0d3302667cc2689bf34f2578c8128f151d3244b4c6a97e936c24ec46e190cb1ae24f3cbce8d47054e34c4d2699132a9e5c0c9eb92d3138a3bdccfd90f5301654146eb951c9def33dc6f48deb11ca0ea477b95c332564f9abced0cb363e64e44de85b52f3a6b948129b1f327226f4c628be1225a33dc6718c57179e412c4db928f371662cc5af9a0d3302667cc268f151d326354a6882a71a62553cba7926729665aecb6590cb2f3a26d43e498451f426d849d88dc3137e69e4af197e91ae24f3cbed89bb06e62714d64990f096e12b4b109947349645a4a3581e1039603cc07b91472cbe375cc4799fb21ea602ca82951d2d9e4fa4c9596c3306e5dd4be05ae5b5ca2712a68d939137a432cd8f9267136e26d4db093b11b8663145f0912d19ee338c62b8bcf20964a3cdc598b316be6834cc0999f309a3c5474c98d5137e69e4af197e91ae24f3c5a697db185a26ecab594d12e063a94c9c89bd0ea2432cd8f93a92f3a499c7d09b612762370cc628be1225a33dc6718c57179e412c4db928f371662cc5af9a0d3302667cc268f151d3263544df9a792bc65fa46b893cf169a5f6c4da956b0fd6658481282af056264e44de89bf079e58347d68fb92c422712752cd312a9e4f9c60a8ea4a1970ad481253b1b27226dcdae89c4b6c364e44de89b70d5260ec4e24fa1936e270cc9c9b5d13896c7e4e08cf719c664e462b89bd318a2f845e7904b136e4a3cdc598b316be6834cc0999f309a34ccd8f89c71dfe430c7d089bf34f2578c74c9b6113764ec4b0786a90c3a432c36592310b6a5ebc81296b52e26370c4e189330ea255f429188f127865d6cd3b92bb225a58344838961248a553cc82918b1f2264ac9e893e905464524c178d71107268d47dc9ae31f3a59649d990f90e2a61a2d8fc9c1054e4092ac8d9392b226c7ca0554b3ae060ad46b853a990b21eec41c5025b27240944dd97db136d65865f09961179e4ea4ccf8ce32d2626dc67b8e9929664a3c6e194d12e066f0460a9050a04b4094c9c89bd138a4734c9c89bd318a5c5ca3289b5138a24b42da9ae50ea26d3cdb88885136e4a8491889bd0d523e2cc5f84b331d2172403d84452f895c5e4e29025327226f48e689b72e2e64e44de9465136a693cb0290d5137e6a741e782392f6e0dcc22289c5125a16d481286a936ba643cd4f915928e26e8c22d8455271257a49508efb08525aa4d4581cb28d65f0ad27d717327226f4c629465136a26fcd279a9d16be6eecab589c5340e4094d3c8be119ee35c46a3946516be67044de8d3119c626fc62b89b7179e4a3c35497db36ba646cd069ad9353e30b46e1999f169a44b4c018fbd32263a6480d9a4d22725c0c9e88c1527ae638475292d327de4f9c9488d5b1aba547c87a88212f165b6ad4ed939138a270cdae89b6b2971aa4c87994aae2f64e44de9465204a26fc4e29717136a6a74df29a73325a26dc3549b5d321e4564ca593eb08b6115480c89bf079e5c5c2149abea0331114af453ebb27226f44e29717136e643ca3289b5353a4094d398373325a51c29f3cd4f2d9e4f5c96993e727d64fbc948901921e96afec9c89bd321e26fc11c87bb28ca26d4bce98452c4251acd5f924d00f657fc13b827b22d145668ac93e4b53b64e44de98c517c251948128b4d353a26d43dd8751138a67a4d6484ad19ee5c5cd3989bf079e499cc968b5f37766704ab59a071a6269e46718c57136e2f3c896928f2fb66d74c87991b1e2a600cc2a901b185a370cccf8fbd2d264f2cd0093d1349e35c4bce9941182a5c0cb108845244251ac9f491df2d9e451c9eb965f33f643d4c0595051bae))) (q (ReplayFast.packedGroup 3 0x27048da89bb0696082c4db86a9321e69b484b99cf34d626d49189b49374a01ecb69823931964662ce7c9bd0eb21d5cce78f8aa4db27144df9b1f24da64e44de98c5204a69e46718be118ae26dc5e7928f0d52412cdc598b330aa351c15382b5138234c4a329a9f2fb6634cdae98a7136a2d7cccf89c31b8665dcab593a72bc66b748129855054e34c46719939137a26fcd3c8c57318a2f845e7904b136e4a3cdc598b3056a634cccf95e31a8e6c7c93689c128ca26d4ab58b5f274e44e44e29b5d1b865f6cc5399772e9e4f446b897030b6a0aec354959106ca270c6168b4d353e288c15e823922b20f3c7d697b72542) (q (ReplayFast.packedGroup 1 0x149494351d9937a4764b54888534f54096c9c89bd137e40942da9b1f138a5d44c9c926d13765f6c4db5751938e1874ba88883362a5fbc95e95711386) (ReplayFast.packedGroup 0 0x137226cc4e29939204a24dc4de89b723b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008008000000080001000000000000040008000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008008000000080001000000000000040008000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008008000000080001000000000000040008000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 102, 156, 175, 207, 219, 235, 250] 0x400080008008000000080001000000000000040008000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
