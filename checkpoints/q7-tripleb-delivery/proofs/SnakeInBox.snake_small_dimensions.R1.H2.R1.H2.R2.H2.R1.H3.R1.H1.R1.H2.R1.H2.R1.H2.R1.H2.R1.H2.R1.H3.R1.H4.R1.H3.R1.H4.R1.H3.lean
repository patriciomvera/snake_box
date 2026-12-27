import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea35462895)) (.fork (leaf 0xbe15c2781f) (leaf 0x105603262))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3345686d)) (.fork (leaf 0xfa1d439855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd1d9c244)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21a432829) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e27c4788b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xeadce252)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f636c6985b)) (.fork (leaf 0x1ca1d436865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2f4568a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdedb624c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ce38c638a7)) (.fork (leaf 0xe21bc35867) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x14620c11803)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12e8ac)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a859)) (.fork (leaf 0xe619431843) (leaf 0x133836))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63cc718d3)) (.fork (leaf 0xfe1dc39867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd8daa248)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x125643274))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb9d6c236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x5602c)) (.fork (leaf 0x13625c49883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf25dd256)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1922a444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe45c1380)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021c436831) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc9d8c240)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xffdf825e)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be35c69897)) (.fork (leaf 0xd619c32863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de39c5786f)) (.fork (leaf 0xfa1d432835) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xde1ac3182b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5d64234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f478881)) (.fork (leaf 0x12223c46889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee5d53a8)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1bc34867) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14624c41803) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe25bd24e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc3582f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc658523e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfcdf23e2)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be3746d85b)) (.fork (leaf 0x101163) (leaf 0x10de14426))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdc5b124a)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1da1b435865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11d88a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2102202402803004)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe75c738c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xcdd94242)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x102dfe260)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c69857)) (.fork (leaf 0x1021842e851) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x123816)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e6394718a3)) (.fork (leaf 0xde1b43584b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11a804)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xecdd2254)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f636c5d89b)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x20220438841) (leaf 0x146685286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe05b924c)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de39c53867)) (.fork (leaf 0xde1ac3384f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc4581300)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x15222414809)) (.fork (leaf 0x1b22644a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfbdf025c)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f23646b899)) (.fork (leaf 0xd619c31823) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12589a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xe21b43582d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbcd722e2)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x6704e)) (.fork (leaf 0x16a2644a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe65c5250)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcbd9031e)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1308b0)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe61ac32863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xbe15c27847)) (.fork (leaf 0x1722c454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ea1d432835) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x124818)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3b472865)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12363f272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb7d68236)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x85)) (.fork (leaf 0x16224446889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf05d9256)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ce1dc34867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc7d8830e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfedf625e)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be36c6985b)) (.fork (leaf 0xea1a432825) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023e440879)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x102a03) (leaf 0x1438d6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdd5b324a)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1b43282d) (leaf 0x13c848))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc0d7a2f2)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xf85e925a)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6789f)) (.fork (leaf 0xe21a433849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728e3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2444788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1298a2)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1da394668ad)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x103e00260)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1be17c2b81f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23bc738af)) (.fork (leaf 0xea1cc32855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd259d338)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce39471863)) (.fork (leaf 0x1d21a432829) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023f47a8bd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12a824)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ca1b432845) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee35c5b897)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043e841) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdf5b736c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ce38c53867)) (.fork (leaf 0xe21bc3582f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc357f2fc)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12222408809)) (.fork (leaf 0x114197) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe61ac33863) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e638c59873)) (.fork (leaf 0xee1cc33857) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd9dac248)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xe21b435865) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xbbd702de)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x5b036)) (.fork (leaf 0x1a62cc49883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12c8a8)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ce19c31827) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ba354668c5)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13623445883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1288a0)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcad8e240)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c629c51883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1005f93f0)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xce19431843) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xba15426845)) (.fork (leaf 0x1722a453889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x114a27)) (.fork (leaf 0xea1942a835) (leaf 0x141852))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd5da4346)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xd618c2582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb6d66234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023c460881)) (.fork (leaf 0x16224447889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12b826)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17a2ec568ab)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe2dbe37a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc758723e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12f8ae)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f63746d85b)) (.fork (leaf 0xca18c22825) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2b4558a5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e43b859) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbfd782ee)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2402803004003004)) (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf75e725a)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be35c6789f)) (.fork (leaf 0xd219c32829) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44888d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe7dc838e)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xced96242)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x151872))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1035ff260)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3646b897)) (.fork (leaf 0x10218428821) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de39c678af)) (.fork (leaf 0xf21d432855) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd45a1246)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e639c718c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x139842))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb4d62234)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023fc78881)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xeddd4254)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13583a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17e2dc578a7)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe0dba24c)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ce31c53867)) (.fork (leaf 0x1de1bc35867) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11f80e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfc5f13e0)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b235464859)) (.fork (leaf 0xe61ac31823) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdbdb024a)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c718a7)) (.fork (leaf 0xda1ac3284d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbdd742e6)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x7506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf55e3258)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de39c678c7)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x112a23)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe6dc6250)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61cc31833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x121892)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1025fd260)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd619431823) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22e454889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xf21dc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd7da8248)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea39462865)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb8d6a236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x87)) (.fork (leaf 0x1a22c448889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf15db256)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ce1a433847) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15226444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea15429845) (leaf 0xe3dc037e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c43786d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x120810)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13e25c0f817)) (.fork (leaf 0x11219b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xff5f725e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xea1b432845) (leaf 0x110619268))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12681c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d239c63867)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x102145) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf95eb25a)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21a432849) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb0d5a2b2)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x19e27c4888f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe9dcc252)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1da3945686d)) (.fork (leaf 0xf21d439855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x131832)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea35462855)) (.fork (leaf 0xfe17c2b81f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfa1d439835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d21a432849) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19e27c4788b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xeb5cf252)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xda19422825) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043f841) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdf5b724c)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce38c63867)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x111197) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfadee25c)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23646b899)) (.fork (leaf 0xe619431823) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc69873)) (.fork (leaf 0xfe1dc39857) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643484))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba56d236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x5702e)) (.fork (leaf 0x1a625c49883) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12c828)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc5d8b3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x11e23445883) (leaf 0x1458da))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x128820)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c428831) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xca58d240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xba16c0e81b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xffdf83ee)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe619c32863) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20230440841)) (.fork (leaf 0x1622a453889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de33c5786f)) (.fork (leaf 0xfa1d42a835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4246)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xde1ac2582b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xb6565234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023e478881)) (.fork (leaf 0x14224447889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1a433847) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1622bc568ab)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe2dbe24e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc6d8623e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12f82e)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea19431845) (leaf 0x10e615266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5582b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdc5b1360)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de3a473867)) (.fork (leaf 0xfa1b43584d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2644b893) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12d8aa)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xd219c32849) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x19a2344580d) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe7dc8250)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xce595242)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xea1941a825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x102dfe3fa)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c63897)) (.fork (leaf 0x1021842c821) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ea1d439835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x123896)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e639471863)) (.fork (leaf 0xda1ac3184b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb4561234)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x148860))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da394568a5)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x12622c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe05b9370)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c63867)) (.fork (leaf 0xde1ac3382f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc4d82302)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x19222424809)) (.fork (leaf 0x17627c4d893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfbdf03de)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b235c4c859)) (.fork (leaf 0xe61ac31843) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762b45588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1dc33857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdb5af24a)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c718c7)) (.fork (leaf 0xfa1b435865) (leaf 0x13b846))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbd5732e4)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x72064)) (.fork (leaf 0x1aa2644a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf4de2258)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be35c678c7)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19623c45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe65c5388)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1e61cc31853) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x121812)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x101dfc260)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd619431843) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf21dc39857) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x124898)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea394628a5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13a844))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb8569236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7)) (.fork (leaf 0x1a224446889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf0dda256)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xd219c23827) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe3dc024e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc8589310)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbe15c0f817)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfedf63ea)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f637c6d85b)) (.fork (leaf 0xd219422825) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2c45688d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239c638a7)) (.fork (leaf 0xda1942682d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc157b2f4)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf8dea25a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21a433849) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc738e3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x19e2444788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe95cb252)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da3946686d)) (.fork (leaf 0xf21d439865) (leaf 0x13866927e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x122894)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x103e003fe)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c69897)) (.fork (leaf 0x1021842f821) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23bc678af)) (.fork (leaf 0xea1cc32835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1b435863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2ec4f89b)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x2022043c841) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdfdb824c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1bc35867) (leaf 0x13d84a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfb5ef3dc)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b235c64859)) (.fork (leaf 0xd619c31843) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xba16c2a853)) (.fork (leaf 0x15e2b45582b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e634c59873)) (.fork (leaf 0xee1cc33837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12581a)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xe21b43584d) (leaf 0x126645274))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbc5712e0)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x5d03a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1bc33827) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da394668c5)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13623c45883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe5dc4250)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61d439863) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xcb58f240)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x130830)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xce19431823) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ea1d432855) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd65a5348)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b806)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5)) (.fork (leaf 0x1a224447889) (leaf 0x149862))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12b8a6)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1a433827) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17e2ec578ab)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13224444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe35bf24e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xde19c2782f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc758730c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfe5f525e)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xda1a432845) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f4568ab) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021e43a869) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdcdb2362)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xda1ac2682d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc05792f0)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf7de825a)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21a433865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c728e3)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x19a2b44680d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x129822)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1035ff3fc)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c4b857)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de39c6786f)) (.fork (leaf 0xfa1d432855) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd4da2246)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e639c718a3)) (.fork (leaf 0xde1ac3184b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb5563234)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023fc60881)) (.fork (leaf 0x11318f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xee5d5254)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c578a7)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x18622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12789e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11f88e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfcdf225c)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23646a859)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x20238440861)) (.fork (leaf 0x1762bc558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee19c2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdbdb035e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c71867)) (.fork (leaf 0xda1ac3282d) (leaf 0x128649276))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11d80a)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x79072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ce19c23827) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1a233c668cb)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19a2444688b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe75c7250)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c54869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xcd593242)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xda19416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1025fd3f8)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1c61ac32863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xda1ac2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf21dc2b837) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd85a9248)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb956b236)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x4e01c)) (.fork (leaf 0x13625449883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf1ddc256)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ce1bc33863) (leaf 0x115623444))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x17e2ec5b8b3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe45c124e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021c437831) (leaf 0x133e604be))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x120890)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xee15c1b817)) (.fork (leaf 0x13e25c4781f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xff5f73ec)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0xea1b432825) (leaf 0x110619430))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2b45288d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12689c)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de39c71867)) (.fork (leaf 0x10216d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11e88c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12e82c)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21a432849) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb155b2b4)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea5cd252)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21d439835) (leaf 0x140850))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd159b244)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1318b2)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc2804ce331c853eee7dd8c98a00f3eec64b50059f763252801cfbb192540067dd8c909f673ecc5d74fff9f662eb27fecfb317553fee7d98ba89ff33ecc5d34fa19f422e827fbcfa1173d3fd67d08b9c9fe73e845cd4ff19f422e627c9cf9317053fbe7c98b809fdb3e4c5bf4feb9f262df27f4cf9316f53f9e7cf8b229fcb3e7c5904fe39f3e2c7a7f0cf9f16393f7e7d58b009f4b3e945784fdd9f4a2bba7d3cfa715c53e6e7d38ae09f5f2b4c7d78f9b15893f6e7d78ac09fb326742c64fd7933a162a7eac99705753f4e4b0875f119d3f46048840101fd3f3e3ef87e907ee0f127e6c9a30cc6290c3304fcb8ba6260c37e4fc9869a3db27e3c6030cc13f164d484c905960c327e1c9ab0e8e23844524fc19eee16b43f085a69f7f32ac6568fbd8ec20b344d44fbb991a3dec6474fb98d921b2c36686cf1ee61f343e889ba9f6f06cc4d14fb581fe39a40824f9780e601ba7c8caf900fe2bea7c9cb771ef22de27d0cb95172e3e7630789a302a218444d24f99970a27c45c34f9597622ecc7d1c17502fe268431389a29f672e8c7c08ba49f5303cc5a74fb19f622d7c5a78fa91f623eb47cf8b5f1f662c4c5918b351f622d8459f8b489f532c9c4f48b289f672d3c58489dd16153ec67d88fb31f3e2c947d68b171f522c1c7d28af71f463e547cc8f9d1f423e4c7c88e411c7e2a1a7c8cf9115293e4e7c98aa29f433e845564f9d9f3a2aea7cccf9915953e567ca8ada9f473e8c5744fb39f3e3eb47d58fa51f4e2ce459d8b2716522c8c5898b1516122c0c5788ae31f663e6c7cb8ac3158a2afc5598f1115613ece56980f715993ec659f8b4c9f5f3ebc5578f7515613ebe7cb8ab29f3f2c647bf8b1a9f5b3eac7d48b049f573eac7d68f9f1f363e5c56a8ad7159e2b0c5628abf15663c3c5584fad9f4e2b927d5cfa515e53ea67d48fa71f462b9a7d4cfa515e93e9e56e8f7d15bd3e965758f7715d93e8e7ca8f9f15b13e567cc8f9515913e667ce8f9915713e767d08f9d15553e867d08fa31c7e38f45424fa39f222a4a7d0cf9315413e7e7ca8f9b158d3e567cc8f95156d3e667ce8f9915513e767ce8f9f1c7a38ec5414f9f9f222a427cecf93153d3e6e7ca8f9715693e567cc8f95154d3e667cc8f9b1c7638e45404f9b9f222a3a7cccf9315393e5e7ca8aa51f2e3e6471b8e3514f93e667c88a8a9f2f3e4c54c4f959f2a3e5c71c8e3714fd3e5e7c88a8c9f2b2a6c7c9c99b152d3e464cb8a889f1f002451e800a9f1b002451d800a9f17002451c800a9f13002451b800a9f0f0024517800a9f0b0024509800a9f0700144e580069f0300144e480069eff00144e380069efb00144e280069ef700044e180029ef300044e080029eef00044df80029eeb00044de80029ee726744cc89b69ee3266c4cb89b49edf26644ce89b29edb265c4cd89b09ed7002c4ca80089ed3002c4c980089ecf002c4c880089ecb002c4c780089ec7002c4c680089ec326240054f5f930a002a7aec97300153d6e4b8800a9eb325bc0054f57922e002a7aac87b00153d4e3b580069ea31da40034f4f8ece001a7a6c765000d3d2e3b180069e931ccc0014f478e62000a7a2c72f00053d0e39680029e831cac0054f3f8c3a001a79ec61b000d3cee30c80069e73185c0034f378c2a001a79ac613000d3cce2f280029e6317240034f2f8b8e001a796c5a500053cae2d180029e5316840014f278b3e000a792c59d000d3c8e2cd80069e4316640034f1f8b2e001a78ec595000d3c6e2c980069e3316440034f178ad6000a78ac56900053c4e2b380029e2315940014f0f8ac6000a786c0070ac20012785c0070abe0012784c0070aba0012783c0070ab60012782c0070ab20012781c0070aae0012780c0030aaa000277fc0030aa6000277ec0030aa2000277dc0030a9e000277cc0030a9a000277bc0030a96000277ac0090a92002a779c0090a8e002a778c0090a8a002a777c0090a86002a776c53f00113bae29e80089dd314dc0044ee78a6a0022772c4e300113b8e27080089dc3137c0044edf89ba002276ec40d00113b6e20580089db310240044ed7880e002276ac2dd00093b4e16d80049da30b640024ecf85ae0012766c2d500093b2e16980049d930b440024ec7859e0012762c2a500013b0e15180009d830a840004ebf853e000275ec29d00013aee14d80009d730a640004eb7852a002275ac29300113ace14880089d630a3c0044eaf82c60012756c16100093aae0af80049d5305740024ea782b60012752c15900093a8e0ab80049d4305540024e9f82a6001274ec12300013a6e09080009d33047c0004e97823a000274ac11b00013a4e08c80009d23045c0004e8f814e0012746c0a500093a2e05180049d1302840024e87813e0012742c09d00093a0e04d80049d0302640024e7f812e001273ec095000939ee03680009cf301ac0004e7780ce001273ac065000939ce03180049ce301840024e6f80be0012736c05d000939ae02d80049cd301640024e6780ae0012732c02d0001398e01580009cc300a40004e5f804e000272ec0250001396e0028023000d39660028021000d395e002801f000d3956002801d000d394e002801b000d39460028019000d393e00080170005393600080150005392e00080130005392600080110005391e000800f00053916000800d0005) (ReplayFast.packedGroup 6 0x47367f18b2ca3973f8c7f28b329fc73f8c8e591cd1f4a3e9c8e48faea39b3e4457f51cba3622c3a8e4cacd228a2b3a8e3cc7f1f0a32028e2ccb91f0632ea8e1ccc72386331c1798cc8a38726a43ba8cc8a38336042028d7ea37f46fc4d58dd911f6375a8dfcdd7229e3762852d0a51c06461470050a5a14a26aa7efce231f1a38927cace2b1f1e38b27f3cfe5166e3f9c8d88fad16253f967f28f951f223f7a7cad1b1162146f65d891bd17623e544d3862d176546f64d08bb302f226b28ddc2211349414e4d5841120a546e64d2860d0e2e1b0a8dbc045207546d661b8247187146ce4d7908720ca24a28d8cb0901262c2a8d7ccf91a1a343c67f8d0119e6288c67451ad934a183438b9066a35701d403751a9935e24c449987f5210d469e4d181b31d4206da8d2c2c705da0a9a8d1c9af0fbe46028d0c7450f21467e36686cb205946763de87c31ee5466e4d588a514d2229a8ccc9a30e4a181c8a55197934a45748cac0891ee1464e4d7892914e624c27e4c3491f91464611589a4a31f46144d5518d89e626ba8c5c38f1d960e528c4c6471341461e4d48401009a0c327d1cfa30c5a269a8c2c9470a1626ba8c1c1dd03be3db28c0c94310fe24ca8bfc70b04d626828bec4a7096626e28bdc9d7041545e64d0816d134204c40e08198a2ef08c4098820ca2eb406c7b8803901dd45ce0ef806ea2e308c40ee8127041945168a28053134545be4d584af0836111a8b6c47308ea3dc28b5c42d08563db28b4c4a9096a26e28b3c7cb0faa3dca8b2c25304b6284437e51638a0a106427c5161914226aa8afc2310451457611082271d46456e1198f70a2b31c2c4cf83e522af01f4072515584c209bc37951539b7e23946e05151840e274c105514f896226b28a6c13320f1452e32c89a2a29326b424f8a210931451e430886d1375451602a85891351450e49483371e9e0dec4d589470a1224c284fc529213d405680a8498a2833e0c80d513fa02a43e289ec67d0cf626ea764c9a31352435c26990ab061a06cc7648ea11ee141963fb9064a277269c31486a10de544e634b8695226f1ddc7b751359c1214cc7055133934e1c6434c86f6a26320ac4138f72a25f1cf439f89ab225b14541bb512b93ea06e2894c6db137542f63aa90bd224f239c47489baa24b00c44cf5123862226a2867c871219d44865f68c02a23f30dc11b8c38a23b21bc425511b8b6a1b0288cc60b2209445e4d386230df5445648890faa2271d7c4869076a19b104c8665111935a1094887c4cb21f144364d287250b721a7c846510b84a6269a884c9a512c6181435d86c30b723cfc8825107934642044fb903aa20b258c817910391a629b446b510184fe042287fc62921fb17bc2f350cf8e52433a87dc9ad092e28c424d50f9892e26b287bcdeb1f1237b287aca0b04a543ce20c84f6a1e335341d28d4ea1df0cdc27950ed93b2040a875c92d14c624ca874c3c9144e0f12873cd231a6943966c58f871b19435670690d4a1c71d2c4d550e186960f1286fca2909e9437636289a4a1b7106427850d98eaa3dca86bc9a909a60c4284cd0991c2d435684c8e14a1a7237c46e89baa1a31884304904aa19f25f44c550cd8a0a13da865c4f7141213ba864c9a704aa281c83650c79346119422f81b8a17f0ae485f50c58d961b12861c7a10f361e2a860c97f12b61c8c4c550bf8e9a26aa7a8c7551ea242f64688a7b11a9423684689a4a177142485cc1e109e542de20c89aaa16b1a242f350b38a1213ca858d0ab13593d3e1bd8a1706f93cc67988f4ea15f3dcc816876f0e6e1e32856c6230e22199c33050ab9346134c81d50a98cce19ac4dd50a79b7e11dc6e050a59c02145c70150a38f5e290c3d650a18f2a1e7c3c5509f83c213e284ec78914de1e1a84dc829137542667088f8b1c25425e3bb87f50e6e1cd284ac60d119d424e392908ca1231a8c3508f6ea11f40bc494508d92c6183435d50838fe6420a845c6f514c61bea844c7b711e61e2a843c69f0d3a3dba842ca2b078d420e3f88f6ea10306f44d1507f8cb2294c32d507d8f6a1edc4dd505ba0b6269283dc95912ba26ea83cc44b142e11327a7cf4f1ee541de4d487a714de1e9282bc8f91202415c4d550759e7640b2839c333079941c63a58943114141be12a89a6a0db09444d3506b8c6e18f47e650698e3a1bd2833c9a50d32258c35d50658fea3dba831c9a920c2286c1885061862a26a282fc699135d417609d85fb1355416e34c904ca0b3106420f8fd3135d415e208849ca0ab0b9416f8f6ca0a726ac223844f1d5211cc7b850519346053c2658fb6a09f132c2668658a09b26944b286baa0973de434885ed0bcd41264a4892aa08f26940a1822aa08b19d433d9020a087269c13081e904ad41064d186090cb140fe1d1839f1ee140f6310901ea07706dc4d1503992ee250447f8986a06f3e3c4be890912b6262a81ac7a914da1eb2819c9af126229d44965031933e01f413080e8a05f22344478f6ea05b1ee43d98f72a05725844d750298aea1ee43c65027882613e2810c81b20414096429884d1375408e1aa83571ed9408640f8f72a03f182444785e6a03b268c3318a4f0cb9406e086810f1ee1406629484eea02f0d4c1a88f6ca02b107c44589aaa0271eac4d4501186820cf47b6500f80e60392806c347068a3db2805c31b0642)) (q (ReplayFast.packedGroup 6 0x3e6e8728d949fbb3f748e08d869fbb43946c94f919f2247046c14f91a1ca363a7f5cfeb1f223efc65b4f91a38a33127f5d1c319a53fce7f98feb1f7e32d27f5d1c519853fce8e18cd09feb3fd47f98fbf19653fce8e28cc09feb470c6674ffd9ffa3fd47df8cb09feb471465f4ffda38633327ddcfbb1ffa47e463e4ffda38e322a803d0071ffa47e463d4ffda38e3222802d0051ffa47e463c4ffda38e321a801d0031ffa47e463b4ffda38e32127fdcffb1ffa3fb45c68ff49ff746f45dc51b1a3623fec7f98feb171546c68de8bb69fc33f848d88f911fba3e6c7ed91c8a6373e944cf5319883e22144d553179bc23a446f15315911217c4348927ea2bb45744d251739eee022c8b953139ef205ec0a48124a6233dec3bd875b0e694c3e4d38173239d4c367bb85ab0b4d4c2e7bb807100dd4c264d3871d23d14c1e1ff8831079546967bd91a4a60b3ddc055808b00dd45ee118813122f645da879c9af0a0a43ca981c0c503e209f40c2825aa1fb3de487e53019eee023c03752ff9eee45ca8a6c9ab08ea45328c0d181135d457e4d2814322bd433e7bb8073067201ba7c7cf8f219d444e88989a8a12f3dec84b505988224162860cf8f21814bf64d78945110e24aa80fcf79203d40f67bc903ca3b347644d652fb872a28741cb51ab817a3ddc046833903ce46aa7e0c5d50d163f0297cc4cf1f1e0fe42a052f79ce639ac08452f58732276c1c952f3934e442c4fe8256a5e326840ca89ed032d43b68768106a0f341e44d550d1911e4342851d0a3135142b685689a2a117422c4d352ef9efe02a2976c65d13454bae33189a2a5d313d44d752e789de26ba972c4f7135d4b8e36189a4a5c31afc4d252df8d82269296ec6bd13494b6e32f89a2a5b319844d152d78c9a268296acf7b0e694b4e7c48918a5a3228c4d552cf9f1625d2966cf830ed94b2e3d289a8a5933e3429d52c781d2267a962c6f7134d4b0e37989a6a06f21b481b52c19ef60a9a95fc093133a17027c3cf8710f940d681a89a8a57b1ebc4d452bb8f5a26a295cc7a913514ade22389aaa56b3de409252b39f0e103a958cf810c3d4abe7bb806ea55b038c4cf52ab81da267a954c0e5133d4a9e073899ea54b03ac4cf52a39eea00ba950c1b913454a7e22789aaa53b112c4d5529b889226aa94cc44d13554a5e7c08164a52b06d44d1529383362682948c19513414a3e7be8068a51b06444d0528b832e2682944c19913414a1e24f89aca50b12644d65283893a26b2940c49b135949fe7bc85e6a4fb08944d2527b844e269293cc223134949de7c28296a4eb08a44d25273861e26a2938c4a1135949be45289aaa4db229c4d5526b8c922682934c6431341499e32589a0a4cb19144d05263915226aa930cf8d130d497e18b89a8a4bb0c344d4525b925a26ba92cc931135d495e7c7898aa4ab24a44d752538df2269a928c89f1355493e49989aea49b24bc4d7524b925626ba924c4f1135d491e12b89a6a48b09644d3524384aa269a920cf770b4d48fe37d89a6a47b1bd44d3523b8de2269a91ccf8f0a8148de23c847b137147364d588f9230a45827d2c03f0aee26827f6cfed1f4a2db45b28b63022a267a7d2cfa5133e2cfc5a191cd164e02cc594523583b648ce13e825aa26335348988d4ea463269c3798a570ded48be0c989a0a45b0bb417a8f6ca45726bc4b18699232548a606180bf1ed9489e1ef8851079148964d1817b02923eda911c98307894886142804b01fd487e5f3866d17d14876199903f070141c683889aaa43710747b652199f1e150290bcf750ee616142b64fc7934619947e35215893e26b28e4d1c915a142968528e06a42742947024fa59f4a2d627c8cf9115f946c68d88b0ca42305c40bb8fc8a41f269404882852375483632d89a2a417031c0f39204a41308244f9820ca40f33fc1918d00a40b3ddc1a091aaa40730dc3688c38a40326b42578e910822127a8ffcd4d1042353a8fec7910f1e23e44d0803f133d47ee33981d91ee63e0c7b851f998e6474463851f7988a311c61b8c391856283c61151f599fe1eec68051f38126023c8f8c6bb134947be1e289e3079d47b64cf80e513c2038a8f5c71d0de147a62e986f0a3cf1c0c3794e9189aa243c4d44e939d263a447db51e5899647628d0d02d23423dca8f1c0c504b547860dd89a2a3bf474438b89a309ae01447db51dd928224ec4dd51db86660f2a8ecc49f143e125a8ebc81d103226ea8eac4d302da128a8e9c5710f1147468e8828d0e42268a8e8c283134d473e4d3826322153ebe0fe81fb1ed9432e86589ae9f53268c306914a9f3f05cc8854fada0ba45427d5c9a120ba099c0c94fb1862626a27f2cf750ad9417609c905d13413b0e74e8ec31ed93f9e4d286050d961afa849d09313493e4e3f087dd1edd3e8608189db02113ece1d0839d13713e6667f83311a01472e8e58f991f663e847f78b931f263f9c7f28fb11f563eb47cf8b7316c62dd45938b3f1f522c9c5b18af90196267a7d4cb01162a3ea45938b6301e22c227d4cb2316222c8459b8b491f522d6a7f2cfe516622cfc5a34fe7967e3f9c5a48b5d1f622dd27ccd1bd1779472e5e88bcf23962efc7cc8bc0a3973fbc5c78ff71ffe3e9e8de8bba9fdf3fbc7d38fa516ba472c7f38b4a9f4f2dc47d28b57169e2dbc5b289eb16c53e968e58b3f168d) (ReplayFast.packedGroup 6 0x5cca22c9ad095e4522a21c9af03d251062849248a87f12bc8ea543d935a05f426990f8a31f14648c7543b818a09f407f53ed93564f449f653e1a7c22692a1cc703222d50de9738529134950d605a80b71ed950ce74884d3259550c63a19310a4f749f44fa927aa85f3dbca048fe4a85b07e40fb9380a85714942989254a8531814971538983ea4e22a13c703284b188c37e53bf8a0a4efaa11c9a1252227bc9495421856a0e7c1bf510f82da443aa0fc6a327fe4ff4848541d830a061c7e4541b935e14a4865537ba05a1b5c9bd54198c6605cc91d5417935e14a485d5415a4762954962541383de07b49c05411934624347d4540fa5fe460c7b68e95040950368bf825f2589502e4d2823102864f0aa04c6310c5e3dbaa03d3b9134618cc942540582e23db2a01c3f701620f42a00c27b04b54ffe31586291edd4ff62b88fe4a7f7105c20a8f6ca7f300cc8ab53f782964ad297fc34d016a4bfa9fac12b02ce4ad29f9c9a50466022493e538da4524e329f8c62921f943164d2860521894fbe7b9902d0eaa4af29f6c9ab24c649b43a385f71ee54fae427885521a54fa644088831edd4f9e39e92d4a7cb05f40b689a10e063e8c91f53e3895a4ee29f0c5b50d9a4f7e86e8a5125bd4eee44093baa30b4614282924ca7bb09b44dc538981724e229edce6f1ce64a929ecc5290a6649529ebc1cb03a240fa9eac2610172076c12d53d39eda460c98953d191c2238c7b953cf8b624c329e6d319082210944d5894524954f2e0f381e527014f2639e9310a78f139c9df53c59342071401d92f0a787269493a89df232144ae4d1912b20754f0628493bfa30a492a9dec2e7016e4e129ddc74126214ee694289ff24e1486e20d921aa2af267c1339156a76f4e7c9c980791e9d4ed6389870121154ece15692c0a76300cc05b816b25454ebe16492c0a19b43344d753ad82664a229d5c9af0a1207bc8c650bba17626ba9d4c71913494e9e0fc81f71ed94e964cf826700e24aa29d1c2b125814e8638986ff25894e7e0e081c5207d4e760b4816f24754e6e131827325894e660a492b4a72f268425d8137272b4a344fc922ea72707040e28f70a72301f41bb538f818a4e361fb83d0a717141427c538984f6098c0b4825aa5ff023c03892fea30b461428b89aaa70f2684133812b245d4e1601a818125454e0e2e59240a7030bdc17c8f6ca6ff267c7d2885700fa4aa29bec88711123dba9bdd07d0da640b29bcc88726ef1d6496a4f499e923d144675375a1e2356a9b9c9a70c461c0c9295371934e18c42eb923aa07309141014f8d90aa3e343869038a6df267c95589d5254d3e466cd8d771f214db66948d42a6d734a469e53699a0a346a9b3d1c319dd4d9666c8ceea38b336467a51c7a38e471298fcc3d18a14c9e61e8c56a0034c746134ffd9822309a801cc1118593fa67f48c02a37b46f45ef532b978a2f7a996d1bd17b14cc65e28bd8a65f4cbc9988d64a65f4ca49978d54a6534ca49968d3ea6534ca49958d2aa65347e49948d1ca3f33efc8fc8d069f7f470c7df8cf0a387470c8018ffd2002328a8e1d1c319b5400e9929003264e31a2992d323264a314a991d321264630fa990d31d264230a298ed31d263e304a98ecfe9263a30127f4cff11fd22fba7f8d1bd1fe22f6a7cbcf771c9640347cb51bd9ff246f45e351e782fa269c0b6818323ce268282ace471c8a3dd40269055005d415e82b89aca3f719bc0eb91faa6c7269c318871d0b9e1bc285ac62f11063de430485f12169446677e8ef9223143fe7bc88890d4243fa852c9150b1d3f7e4b685c2a37f14e425f51b18a720af27f6cfed16a646c48df8b6a9ff33fb47fc8fdf16a943de87b90a4a66b43dc99a51c1a3824cd29b0cdbd1b954d7e6dd8dcaa6bb36f46e4535b9b7637229accda11b614d5e6d08daea6ab35bc7cd53539a9635829a8cd491ac14d3e6a58d5ea69b35246af534b9a4634da9a4ccfb1a214d1e67e8d10a68b33f468953439fd633927ddcc5d1f754d0662f8fbaa67f30d4624533d9866312299dcc3518953fbe6058c1ca397472c5fd4fe3a3962fe27f6cfed1fc62cba7f6cb2b1689402670d90089fef38648044fff9c32387a99cd33917c53e9e99c8be0a3974ce48e58be49ff73fec5e45339a6723e9c7ff8ff71fda3fbc5c853399ff62f3299bcffb1795402670e9008a133383c84c50a59bfe429299acdfd2149484e6fd9212a66737e490950f79baa43da8e0cdd321ed47266e891c89fb7373c7ed4f9b9afa3e6a7eecd7b1fb943966bc90e523823612872d0e51b214cc66a8932f9a764cb6693932b9a324ca668191f999da3efe8e18cd69fd732a47f54ff3994e3fca7facca51fe947166508ffca38740048e191c5193e3efc65751c5a38a32f28e1d1c319953eee6378fbaa00f31b4803500598d640128e3cc67200540069939001238e31948fc8c74a38f471c6415327989e4c9661d9323984a4c86607931f98024c765f58fe997ae3fc68de8bc29ff32da48d851bda37e46f47fc8ff117122d9c7f451bda37a2ed28dfcb511fbf2cac5a04fe1957e3f827cacabd1fc140268048f951fbe38a27cacf951c61402680491bf1fbe389a8dfcf951c5d43de87b8de9237e377a87bd0f71be547268e48de7237e37728e4d0f71be13f6e7ed8de5237e376a7edd0f71bdd3e6e7cd91c11b11))) (q (q (ReplayFast.packedGroup 6 0x4eaa7fcd5071ff1547e2e7862b0b064ff2a2dd45b06e9555603e95550a2a516e5128376aa8f14241bb4eb1a1da0ed4a9b50698ba641a275bceb71d6240eaa6dd37d27cd4c5e85f952725a94d869b0931729b54d864d593171b724d84aa3945aa9134c5ca44951f1a1e348468494629ff754745ea89a313422f04a608ffb17ba2fc2ac1d31728b54d56a4493549f23547ca448f909fb74c5c7ed50e5a912439299bd51d266d471ea4591c6a3875474a458f95238633d27fad48b1fe94c8ea8e8f952646315a7f9d48b1fe54d0ea4593429f4f54747d35581aa3a3fea8decf952a3a46f299cd51d26713efea8e948b1f2a3efa9b3cf952a3a522c9b35001aa3a3e548005321aa3a3e5499053299f2a522ca8e9328a3f33e54a8e948b23f2346a996cf952a3a4cb2992d51d1f2a4c92abfcf952a3a4c8c6284fe9aa3a3e547f44ff1aa3a3e547f84ff9aa3a3e547fc4fedaa3a3e547f6531daa3a3e5498e8c2c9fdf3f8c7f751c1a62e470287bd31721ed4cd698b9334a3934c5c8e45359aa3e4d629abd51f26ad3f76a448fdc9f3752246b88f9aaafb547c6ce557baa3e367aabcc14d256939be9178e6f251147ae8f589a6aaef3e8c4d08173135955d60c281871ed955ce88f8c44aae31b8c3708f72aadf3dcc9e8875511a955b64d0826302e648baab5d2a5139a4b1aa4ec75b293955a63f287e71edd559e265814b1f6d55964b194e79286539aab1c0b1020955867678f70aabf268496b8a4b23114a5694a89ff21014e5e4d0803d04ce4e5aaaec333207e3d3aaadc9ad09a6060487c55599352161c48692caaaaf0e9c1d589b8aaab01f428a8374aaa726bc34c896524a9554634c89a4a3b70f648ed52f3934e098497950b9935e14a485c554f934a258c30692e2aa9b0f647a754cf9a4a43c4a67554b934e1a644d391330e322954378554990fe4f449365547a2a63712aa2c9a704fa02bc92355439f2a54747f891211fd2487c5ea5541a50a28d4940553f84ce4aa2a9ec31d063e26e2a9dc77d2a73219c4255537933e4a9c4e992a4aa6704dca995535933e00f41f29156a94f1454a535533807a12ec0ce5531934e48f492985cf212154be67589a91a1a343ca96d20719e6335466e507387b241caa95cd091a16481c66a9364a013426499990d5201154a696e8a5923e1532e38c86972995549e3b787731edd549605c826125e5472e173951b87b6421684283c8aa4701f44cf4fe3aa3a3f8ca918bd32a42546c8e555239f4e472aa90d4c1177d547e4d68d9726323662a8ecb8520ba2e1a98bd31713593e567ca899ea91352244cf50099c424022a8dcffb267154662e8858127f9545e90f8bc0aa2b268401984af2a2704dc91751258086449495150cd935e1494866551187c20f9c4dc53ad83824eb2a87c3eb07a15436a6194211ee1542e162839f25e9542639b875125a9541e5b2811516c53d367a688d6aa0b0f641e84f279e4e3c447b755038b9a17447b7544ba8962692a80c04d29ff00cc95154fda24a010495154fb934e05f4a7cc27f2191453e47d914f135541fe83f89a29e9b3d3446754f7934e098c0b9906ea9eb26b40b994f3895e4a12a78c2ef29df0fcc8f754ed8afe09fc4d15469a05a51a47b94ead9d5a3dc2a75c9a30cca18047e6547fa05a51faa31cd1f1a663514a3154e9a05a3dcc3a38790a9cb53944d254e790fe496aa72c963285151f6a3e8790a91f1ee4a4754e386523dc2a70c0732609537e25289b8a8e3269c13d9470a9bb19947b954db9b724d84a2d8dc51b8e429c6d98db4a9b31ce496a54a780fa529aa6bcbe703aa2fa2a6acc370db230e2a69d21f17aa4cc2a68c50f2591533e69694cd9a82355a88dc9a5205a467c88d54cb8b7247c27f6cb3f1fd93f867d292a89f2b3e547d28fe0a99340b4a2954c799ba33caa62cbe70cf22fa2736d2c71cda4aa2a61c07907463d3aa60cbe703922fa2a5fcd4d075a353aa5ec9a11ee24e4c01b9422a977268c30188d71e7a4b62a5cc9a10be619e493354b79b4e36d2a5ac6dd1ee552ce03b916ca963024c8f854af9ffe3fdaa41c9a31f521834a4154ad981a3052a55c9a3134a18049718f3b25b152a67978f72a94f04dc10254a58a0e13e2a51c1072316406aa50cc370dba30e2a4fc13725313cde96f8f3723e1527639d92d4a937136c4d1549983e207cc7b6549783ca079c7b65495810a4bbaa49d48f134212bc4d5874b11f63c8aa48c9a9257229ac809548f8aea2404a29548d8bda3dbaa45cc9b217e3272a44cd7307d235d2a43d01b254d52162f4927ea9073c7496c5463a6a64dd49aa8d6b26ae3f74a31548181260e3aa3bc6c928ed51fe7b991a10e8a51f651f878ea85326943659428a8f749fc7b7547984fe03faa3bc6cf137551d66a28d5a9e4b3c9478f92eaa87b26b4177943ca8e7269c13f947182fa41b2a37c04f276151b64d4902d1ee61d4c95e546b87b20f1aa34c7470f193c869328f2124cd519e94b8f70a8cb16f48f85463a6b6367ca2d8dab28c336dc6e2545f87f647baa2ec3b11ee1516e8e091c921324ccc7ff90d51fed51663668f72a8af18843128f6ea8ab305461553b9a77226b2a29c78b14ca1e32a28c5ad2481513e2d78804a89b15c47b7544b8d9a16dc96f54498ade3f9279cc9a50c021b2c9714f3f9e7e3ce49714f238f123c8c3c85447935a) (ReplayFast.packedGroup 6 0x308c5078c20ad1b45ac9734feb935625148b0532f90a21f7c425551d84c207a412d4f959c92393c7e482c707e60e3a7fac9af24962984927557b99fe1f4c6805165a2ca4b0a7cdcf9b2af54d5e7cd9356a00b40147fa4fa79f4e2fd29acd33917ed55eeabd9358a91755ec6d650e5a1ca354c6b44f919f22522c7ca951d265d3fce7f9948b1fd6339ab45cff319c555f67f98ce0a1cb4394abe4fdd9ada3f72b2ec0c72cb9526e26c89a91226526aaf0c26f133d418e83195e0a7df4fbc4d456599e0a5962a6dceff29b55a264d781eb2b295a1e9168f6d24365852ab2c42d083a55944d55549aa9226aab42c261017205f4a0053918a2a4e42ad9c27f2b6554663129518a75b4eb44d0553384ce54caa80c0ad2a0154fe4cf85710ae654fc4d0549d8ede5272b41c3f305c20f32ab3c17b2acd539ea7389aead0355944d75431910250c2887d10f135944be39d912ea80f501c4d654378d1a26bc3478681286d4e869d089a6a6f31fc49bc53b5a76a269ab3fc9af128621fc49553c991024f229c2c2e927094e8e20a82c927454f8e4d682e727c53e5e7228f96ac7b012cb1e55c38fea570ab08c5712c21573e24295ceacfb106c19a82b123494fde21493f6a52b4a544d1567b8d0a16a42d99240a997532c4d25415a82a269ab3cc6890bda18a493f56778d1616c42d49382a7771f749dd532ba66e4caab28c6852ca154a68e8827d2a522692b3ac27d134959ce4b0924eace3041c4f28100acdf2524926566d92ca4932b35c42708523db2b34c9af22d64922b33c943135d59964d787db12c2539ab31c4ad250959866b58fdca297161c8a55659acb226aab2fc04f254559760648f6cacb702e40775659a7a217dc96856579e9a3dcab2ac66925b557c634395f0aca710842118f6caca316b4b0e564f87f60f42b26c0bd01823db2b25c0bb133d592608289cf020d4d569aa9356ac7b02b40b594feac7758ecb1e89b89d033fc47f4912129822f4a73ece7d1d0208227ead0bf1fa9591eabe8d6721c93a2eb22923aa4f749ec4d24e8f9d123a3c1044e859d0a3a2c10454dd8cd25372b22c6970d2a3dbab21cf3d1ee5525672c8e571ca2456ca4a5641929e49828bfc9a722fe58fe91e8a5f258558f667f96351a0158ee6808cff065658e68fa89a8ac6f33fc5118d00ac6b1eec19789a8ac67269c311871724a544de3bc9136a5d326bc9248a2d25d14ae64d4886f0b0e4ae2b01c9a302fa580ab18c27d020955aeab5899eac5f0bcc3ba89a89d0f0814743820aac5b269461092032c5730ac6205629818e4e02a97c51500fa083a7fcc99f167e3fe28d7d1af2a5d589e01b81c5033945f673d8f6ca92b406ca4a515b8462456aa9ed53d22f9589619f96238a1213e2b10c9a30c0624349068a5725b54fe64cf83d9133e02dc9fc504d934a16f434f904cac3f1fac3f78f6eac3b1fbc2de9240ac37269c4c18f6f2122175491d52378222044c91b901aa9bf12aca6f51f7988e47dc6108c2aac333c947b95163866e14a48b1561793523ec450c9122ac2b0b1c19a93a2ac2725848c054a1884e4ebaa6ad4d529423dcab08c625242d583e05e92aeac1b09bc1309069a0d2269aab8cc372ae230e2b05c9a104c64a42ad1d02f2b454abe04692aeac1302ac0568f6cab9f120c7b888ed2b9d581eabd8daaac0b26840b8922eac07134c7db56018e0a23d493052b380fa57da8bec4a722fa561c1f183f1256557fe50a837aabfb175c2ea8f6eabf70ad4af755f981fe278408053f782f64fdaafbc85710a20deaafac9a70bae577aaf9d05d24a157c64b28934abdf0dfc4ea8378abbf3bec77b95df134d57b638c91f0a1af014486b55ddabba26aaaf5cfbd059657a646c8a4f11a5579e04883949d93268c76489a91346012426991231cee42aaaf2c04721d9578e4d5894310fe5772917c9a1096e48ba9b8d371134d578689190611d223ef446755df8e064ffc96155dda5a2292c93155db8d32258c49a522f807a48baaecc12704624542aebc047020d575631189a0aba7024c04891acab9b1004ae655d1825e0812ae7cf7d1ee55736ac6838f2b97024c8d655c98eba4b52ae3c9451269571626989a8a54b1764ad092a4ab87221cadc5275934a49d44ec927cab83268c95089cf23c156fe2ec95a12ad556f609595bb84ce0812764c0511d9156e63bb93e6a54b267c01c83e5254956de4d3868d0e0648c2adac26f040956a68e887172b522692956c70b255a00e44cf55b3934e47441429551282956c64868fd2ab5f188c83455ad90ae21441bb55ab9ede40bc3ae877725a94f6e2ec93daab3f567c4d355a9812246eaad3d1d125c546de4d39415246247444d181d1236d4dc638b9370ab4b21fcad1c9611269566643f9598a10348c496291d121015686087899ea12f1d3c84b559f8e2e4dca953c99f0e061c1c4d08037254d39fe0818e7f01fd56762eb9064ab37564c7da918b1ee156664b090831269565e4d491f51a1156564b19254ab2704340438104a9ef269c05c94f6ab230ccc05c83f32a09563e5f38be903ae07647b8558d8802562e048838eab1348bc75292909d4f08147538208ab0f044408989b8ab0b049c0a092b49dab3b547b853ab811e433a86dc9af0a0a436a847c9af12c6423aa31c9af28c610b49d5916aa8c726bc28492e925ca07b480653aba01a)) (q (ReplayFast.packedGroup 6 0x307a84cd1352131435689a90d4afa75b7468f57d1af4a3022be7d7a5180d5f36b6e8d20af9726a43aa93ef1482404abe4c9af09f6146c97257c7878e279c1e754598d965162be2c1370a0e4adabe1c13f25695f0691483c4a3f30fdc8704ee9a56e3ba494e4fbfaf4a5b74bb88fbf26d25eb48fc5009a26a4cd480457bfa23e3082bded18f00fa516abddcc43181a3ff2b88c07d2e215ee619b96e8af6f08f44dc5327a64e4012bdac12f2e25441e9268a792dd139a67348e73220d5ece220844506ed5ec64d787df2cdd5ebe09b9712aaa314942979551135d5eb6674963719d544d689a8e0912d6382a89ad13513495eae61891f6ad3740b48b389a909920bbc16583f324bd435e86b89a8a7af4f5cb4d8fb2a77f14144d7918f277e29ec92657a9848a09047b857a783d25a3a9ccc12d27315e965fe979d17fd5e8e4d684b727715e864d28c23185e55cabcfc9af0a0a0cfc924579d83d6269c34d81e313495e6e4d7833f21b55d8e4d7976325cd5e6694f89f325395e5e1ed977caf1326a43aa9788aa631c74a9857958a525d92bc9d61121215e46b038db6af0b1dec3be8f6e9e0f3c2c78393d111da26ac2569784af1f26ac4709262af170f94bc5540582ee5012bc6d31f238d5e2e01c8302af131614809578793562384aee55e98eaa404a7a9c39713be0e627a5cf4b1ea657a2bc2c505056e106494f562b981a447c60a962aaf0709f40b98263015e096abc0c4190a0e527abaac3e52ea95dfe1fd80b107915df61fd80b107993fc6bb88b4f2a0e3fc2bbdd14f25015de64d6841927c55dde0979312aeeb26a426982ef24b95dce8ad91909ff33fe4bb8cb272c962ca2b21cc171856590a877c52921dd5dbeabe8cf6aedb141420c90db141a4b92bb5d58721d9527e4d584af293d5da61ec976781620f2a85dc529066e42eabb2c41906965292bb1ca3323195d86344868b1edd5d7e20c968eaebb26b420c9446aa331de4a8c575b896e4a02b98d08721225cc44d2575982f60604811575782ee05c48114f9f934e097c4d381e91f3d5d5615b9554aea73e9401e878eae53267c0879728ab1714bcac55751859614bcac6574f8746021c97d574d934e1a34918574b81225d0aba4d00518823152ba3c3351ed95d1619b973eae870e3c5128390ae834c6c3c7573bae764952b9fd03f2a160e540438f70ae7b04b495b4e839d063dc2744c3771d120dfa802d33920093e4699c8f90a38f4ce48e35007a672401a9a0d33926813eee99c8fba9f7f4ce47df5367a6724d9a8fcd33923f1521e4cf9589290d5cee52e924eae733dc481f82b306f95cde8c7924eae6b0b049605733a43612b42514ea19d423a7c9445731934e09ec836572f8186012c951560b806e0764b05572d934e07a41309694ae5714049645631812258c2b94c99f006e4dba89cc77922715c9e25792829d070e64741838eae4b14942989258a803097ca005723935240d4a7693eeae430bbc26990faa35f33e48d75049935e1f7c824571f80a251e2b8ec9af13061fb492a571b934200f4ab6571983de0d4c046930aa3ff47fc69c54ad988a47dc90194aca1eb41bc87a95a6ae2f26bc34c897f12be4932b8ad02d234215d4a2957138a2a0812b88d18f128a081298cd319135959564d1857f2ca95c3e5f3867f17d1499e67f87c51a01590e88f8c40adf326b431196f9280d3c86790964324cd5c363be858525955c2e4678a7711a150e634089a70e2e567c5249438ae1336fc6e088ef2b9d3e6667f8d011f32538a975d2eb25b24514748925cae0f4b5cb82ca3f24cd5c0e82e887f20e15c06380870913754bb62bf866925d95bfe7c18f72adfb01dc077549580ee5252b7dc9ad096e05cc8a456f9896e2682b7bc88921f95bd64c195daade708d411789b89f6326a492f89d11f615bc634886931edd5bbe67f91671a015bb68e8871720855bae305927eadd30d3c92a56e7a31e141492c56e5934609ec0be9050adc74f0c1189196adc302441fb838ea673318caf08c60a6b34d6499c96df17b94ce699c8bf4adbf2f9c5f48bd514062f4ab6ecd17069e3452ae7cdbf2b9e3702b6dd37d28f55b6619f946aadaf26ac2fc874b2dab494453b9160ada7097c062817324695b468c7894306f55b3e8c784e524b155e60ee84292af15b3603e8267040a5b2e5028202ad9326847d2826725254dfe3c6937f0f215b1e1e883dd07a626e2b62c85110ae57dc7678376a01f267c7b69435201d51263bc9448a01b26bc8069440ad8705dca8056c1933e0f9401e91eca4db58247cb52d193564b44533926cad7f024c7de881508020e3ab5ec5cb0b9e3dbab5dc9a900a20fec92e4e7d838e070c4dc4e859d0a3a3c73e92eead7305f412d56b787ee3ed2b52c33307e65a92b5acbc1265626845f88bf329822f4c99856b3934e02e413190f5934e43d483756a585c25a92b58c9a704be525c88556af8e763e4c96a56ad934a258c343942928b24b8aa00c1db28015aae6ab8d5923fe34e49b5509b9046426ab54c07d04095a9e4d382610172442ab52c3d5079d5a8e8a291a6ad4302e48e5569f8416275c10656938fbe5a4ab4ec9a7018a53eab4dc1cd03a640fab4cc37d13ae0dfab4bc51325915a564d3910b13ca4912b49c9431fe95a4638c923aad1f26bc28392e8a677252c967533fa67e4cec61b8c39185e) (ReplayFast.packedGroup 6 0x4da69b489a6aceb1a34b3a57ed91025fb29bbc7d926ed5e0e0fa9782a20f441c4d750bba17626ba877d0ef135d5e560f09794ac17582c4d050e3896e453c25790e321395c36b8689a8ae435c844d656599e125962c57c3a30a5e0ccc1f9808905960e6ab49d693135d56feadf899ea62f3bfc7809316a9b73beca6d568583b65a129e3d319278d62b698c842ea733108c9cc5055815a4152bc0d78113555c660559718a87350e44d3551f8ee6547aab3d567134562ae34a88830c164fc29d1c33527453f5e8a28fd6b107620cbdd51c7806e043c0e28045251d4c7e98f91c6b03b11fc240901aaed30cfcbb4543b81fe50ecc0e58a990a254e2ab1d5872ac5579608795e4b14f475c36f88eb259d629630595ecb14707bc0388204b14301c498255ed934a16fcaf6589f8a0e4922c4ed01b0205626eaf082632585626604580fea2e701d48b9540182d25002abfd57f238d625e67b8d0cb12b01ec9775849b09236fa92bc96724ad624e1a59766a00b1c5c340923aac87474413e923ab107620cb21588da0424f44c468f72a6474c8c8025653aca64922922c9a704be07a492258919e7a2342a30cdb31356368c8a99460b11f4484801531fa002447c98f588d8eae1d2496654cda99a3f72c45d729207d4a2e94489cd25153fee7fd97cead6b5ad4be757d39a165f4ac44d01b2c91620ec418c40a95f024c97d50d5a132369c86a94aeb10f26ac94f89ef2535621613f825aad235af4b48576392d6258c4d7834b2ec5620e9018c22b0f361e48e355e9a05a57a29ccc1672731620614280feb0ff26bc0fa9762b0fb024414295f8aecf0fdcbb351e98e3247a2c3dd48b1b6d3f668a28fd8b0f3484c98f5877836251e2aacc75b2ab161d66db8fdd2c0d565e7de9742b0a32f044d089a317aa5304c285637afa658dcacb51cf934e02e48e7587399e6616ac38c27530df525c12d586dac9602e491d586b935604dc25c8511256d61a6bdd911f1881612e1fb984ab0cf21bca81932ea9133eec9a19488a9670ccc7d992faaf4f5e9c4d757e1935e1494bf05237933e11d491b94b2b0cb48a48fc586398b2401ac30cc1729114ebe9d78f6cb0bf2fc4be7585da3f62fa2c2dcd092fa561668ad98579ee201dc1015855850a3f42a8dc2e12a354c362d9930cb0a752f480d9822b0a34cc4890521d80fa4872c27c1ed03de3db2c26c34b29dd612e046838ea4f3281493c520f934a07740a4920eb09360ac6e052b18c0a238c2fb86cb2561611e91492aeb08b448460b529382564a4ac21d27b3083462c8ad514b8e3a452a909d1211ff93f6e199903f232943566da90d51b863f6c909557b99fe3404abd87cf137560fe66f8cf2b07b3ff4bc6583b9a125f4c6964ee18422084c1c74edf9dbe3b84944552baa565f4ac1cd48329755356bf38f8329a9522669c8c2f295a3164803957d185631049a38cf718aa343480297cd19ba4d2c6799488af77305cbdd54a9a952268abddcc212c5a30acbdd519587320e541619194b06f31548025009a242305c61553559a8a4d4c9ba93552cc24d6cb038db71b8a4724804583581224882c19c2c72581595e28d84ff23194c9699291c6a97752ecb2b5831935612ecbe2582f817e023407f582da6ae3f74a30d35b2c0e5184ac1582b890612147b854f9934e0314a7c582993461c5ca7554b3aa6e267c01b94b32ad556a68e887172b522694502809124f1609e05891caa9430d44a5052eda5da268ac12cd2f1a8243c46ab5823810e59229c2c04b015a4e12c10d6bd1ede160c7f2539983ee4e629b0d3611ed9415601a9054b03f0244afc581da3a248eac0dceed2b0d45d67539174a46b02bc1309234a89315e4a24581992a625344dd53698e3a47ac52d923ca6cf4d9c7df9369302f481c66a57c5af8a26aac0ac3dd2591604e9b29368b0231cecae4506dafba26aabf7d0252fdd5db64d7833f2ed9495e38f9256aceb269cbce86872cea41b2c07c9a70d3258cac06d40b232d602e4ab924ead1307a40ed96891349602609792b4a9b31d44a6c580786960f6ca01580584f62692c01c69d3003181c93f5799af3226aabf2c2332fc95ffe06291f8a8e7269c0629472a0330d2c80c57fda24e4b4abfdd5871f415fe6bce86992216097c4d357f79f5e4b9abfac5851fc94dde3a09376afe707b4bf154a9a95646e47a694a923e154ae67589a919be33cca9557f190ee495abf7d14710955fb63a0875b25a958864d1866f2c415fae299852923015fa633786731ee555e60959578afcf30dcbd48c38afcb02148c857e382564ad2bf0c34b219551064d7833f28815f7e7bf8f72afbb04dc74057db8c1643f2be5d7cb1ee55f669b39368ae4740b4b9157d78b724312beac8ed1ee5470e36686cb28ee1efc7b95361a02e46927c8cf9d22054cce99990d49d03463c4a192b6aee30d2ca7857a5af4a5dc474056ddadba5dc4bd28f90a26b44d49b05489adba44d4a445543af4a5dc4aa15583a26a560a9b4d6dd26d14ce6bd297712672470a991d7712f4a4c8a9a5d6dd2695439eb6e90e6a37b5dc48de5367aee25e949b35001aee25e948005321aee25e949905329adba5e94bb8933926514cb6bb8932ca64b5dc4bd29324aaff5dc4bd2957e9fd35dc4bd28fe89fdb5dc47f65121af4a448298ed7a52ee24c727f7d7a51fdd3f8ebd28fe31816)))) (q (q (q (ReplayFast.packedGroup 6 0x268c38b83f7290155b64d084af026e55b2ac2c9ad0fb603147e784892b094d56be69354b0d72684c359245135961aeab789af135a26844d38173018a3f3c17b82f92fc5488e2de8816a40f26a4675920730e55f761fb91daa1934744864506d928641b2a89c2672a25484619983d91e7f0fdc05883caa6ab616c9aa556faade267a7a6c8d71e9a3cfc7b9556f935a56fc4d789a5134255bc34c9681135612bcc798983242226844d695bf135e55bc4d286992d0226ac25798f31306099ca8a97dd229253c41a6921aafbb02c44d289ad2b7e26bcab7869912c6268c8dc87170c1a419c79789a12d0226ac25798f304ce545404997dd091e486c1a683f724455f764d489a1135a56fc4d786992d0226ac09b82671dbe12bc4b18e9113464a14bee986b1dd2503c92d83f7111a58848a2858701fe606c0835211892648441fb91eeb1e726bc34c96811356258c915924d26325f72ab7c9a1135a269c0b989a52b7e26bc05c97f92d0226ac2578fab2d6326844d3826302e65454b584fab85ee106c94257e3934e097ca4b9694a90311ac8468469290156168d583f71342097c0b98333146a4a1417b82f92702525c09595852fc639bc233973ea01b4df47fa52c1811a4beac0ac51130295d5e0438106a39f0bdc8e758f1a05e5bd2adfc9a1275e26ac20c84af2f89543e1e9950ea55f40b49575583a6ae35049ad9582a81f58bc94258d9934263649fa57e9989a3efa8e7c9a71f5e473aaf4cfbd0ebe5b829d7d3af133e0f64c49562193461c5c4d4860d1342504490694091eee4e0409592892c4257a4bf44f9f85ee611c9c053af935a4ebc4cf8f9f091e50b44d050bb90de1c649f092aaa85b5c64b1e916aa23b174c88e52ab935240b49f7857d20693e7ec6e89a1135a21444cf93af1f3e2694c6f834b2196146c93b57f39aae3f7293bc34b1342099c26989a909a213140b683f72e3249dc24497f2a4ef02c44d0826702da4a14b6390e304f2070c08892772d9207fc95557f3a7025fccc6cc12b03424a22c64c0af3191635e19b9442abcf23c446e9262af470b9cbd151778c0a182c816930d1edd638e0959312a75f26b474889a11346267c9d798e322ee5accaf389ad133e28841ec833f2c9d579eaf389a927922554428874b31ae219c2d68fc1222620142bf98d8abcf0cfc1ec9403091e14a419f83d907ee500caf3942d06d213e2b27c0b12c9d5ace4d381732d6545de4d693af133e268413381e131de0d2c03e9177217626844cf8267275e0d2c03e89ad14420fcc28498dd2a0a10ac05b940ea17726a43b890bb13060f6428498dd243a56f4215848f2b7e50d41e88405265d3baeb458cf6a0470784216916b20466282982c1f926094abe2bf9012b1c726b4c7193aeae5709c4b955017885a45ac80b92aeb1ab63544d15723ae4626a2a27c81f289d4ebe4d2899f135a3a444d093af31de3bac215842d091e1244243943531e2124424789a9134210b421595009dd74ebc4d289a1135a267cc7798df134618347488eeb02ee05c42499757219625acb858fbd25823db40f7900c9dd74ebc4d289a1135a267cc7798df134618341338e9100fa0f6419f850928820e04865941303de07b47738eeb12d64a14b8584a9096a3ef496094351eda00ccac380eeb1e34c649e498f113461c5c30689a104ce3dd401992a32c8a3eac948914528f6588490685d5261a19ccab758f1ae3245aac77c9a702e63fcac76d0b51edd63ae4d187170c6216047d4547ba81251eac74cf6f20ba49faa80d5012e323db29d7c9ad134228d49fc833f0a4a5894a0981ef03da4eba955d2ab2ad63e941dc90e32509437652290dcb1cf05c4bf14f9f934e02e47cf58e5a7d256e47b75461a6ae5182c71c1e1146a149cb124ff7934650247fb58e1a29e1e22c6fc943317955e60b89578b1b34084405880d31b163762848337213d636e2f892d0abcf14a4af35245934e05cc7cf89e52489635e4d4875f10ce42d4c6b5487a316521ac6ad40931aa3dbac6cc6032e15635eb868f6eb1ab161438b8fa8b1a71a04a2c86b2b1a30d6c1b08394b19f432ca0d98b3134a1834b854ff79346432ca0d98b3134a1c5c7d4860d290616149f496452951426684c8ff6b19b1834c5d58cb8c062342c42c9a70d021c5c91f54619fba5182b26d64d310958b6b169836b193098c0b49884b18f3fb499858c59a1a5f42c61c33f07aa5f1ac60d1d1237555c61a59570a1670cfc85958758a1201f41045583ab06355cc3a8dc4aae314949735267b0b65f4c93393652ae25e32c5fccd52f6d4d86b8c9360b17b21fcb7a58bb92d21d7cb855869808e4a3a9aad8b526a9400e6068c15200661a2c5ccd471ab54d2e1fb934ab16f57f4c54534b81225922910d22924415ede8e2985b2fa647d46759364aaff3034990978d2f7e55fa8dacc37187246d4bdb585db0ba2f9a870c3f321c149b67258e4d24d95abe3bb8f012d5d3fce4d381e92d4d4d069a08ff29f773eec7f95343a6824d0a7ffcfbb2685426684c8ffeaf9b5f349a558b5af9a34cabe8d7cd1a613e9e7d397d0a6b34d64be8500798b6401abe7cbf32f9d62ce4b58533134954f6259953ca43b0f6490e58678ee2619ab71d6e313494bae7e692eaad235a444d35731af3a5cc2b46d68d135d62c6af080e8a00b40144d351e9a3d2269ab2bd657135d) (ReplayFast.packedGroup 6 0x3db2a80c7912d763ae4b8c8f6cacaf637c4d54ff787e60f42b5dc05107f65aec3dd8318aa3b05f413f951cacbf0bbc0f09795135623e403e98dd26323afc275842d09ce41c4a1a905d0bf208141f992ff07a245ac07081812cbd606e177984c9e2f072c0e88f70b0c31a34381964ca36b1f7c1a794eea9372234a4e58eba49a29ec925564da586291c92957a3935e21fc91558659882401ab7fc6d92dfe5ea2802d409200955beab789acb14b26944b498a4a4ef08e494b56fb8bfa17acb6d542d84fe60ba9d6c09327bf4f7c4d255bf8e1e4b8aab7d56f2b7e4eb4a16899f2df64eb4ab795bf14e20d6424387df2196146c93b542d933e12241ac83f723dd4eb6ab795bf2df6267c9d6848f285a26829d6d3ad13fe4a14a099440a75b1f7c9d6848f085610b4c3253ad93fe4a144cf941313fe268413398d92e324e0285dc9a90ee2269434090baaadf26b44d7956f069e1f7c9d6848907ee47bc4cf53ad933e26bc4d296fb275a55bc3ed87df069e37d461097a3017259342478fceac9b268413389ff250a0bdc17c949731b25932bd1cc4d2f46123c1fb91eeaf47134c4d491f51342099c26589ab22a6368c6e68d6319d236cc26884c513fe53045e0958126b23f8cbd1928519aa5d9c1ee98eb0162526c8da812b267a3fe49448fff265606a4c2f985118366182c75c3f705ee50d48ed53adadf6268425789ff133e268413394bd275a145490e58f3834a040aab7d6fb134226944d789632ade1a64a7389ab095e27fcc7989831f5604dcc7589a1134a26bc4b1956f0d32539c4d584af026e4c6428a92b6b1d7496c740848f083a48a41fb90e89e8b525cb5c4f2d935e260cbd84e919d2226b27f8c99f167e3fc2a5ece532979473e17c91cea97b394472a94bcaadf2684b7d89a702d253e2c35cd0d2f993d26bc692032afd52a6abf900124065e32b4ac74b2f895ede6d18cd52f6e413cc5a98251a8a4d4c9ba9460adf726b4b7d89a513425a5434c89af29523d244d2986b2d2a55bcb7d8699135e0d6434a89ad1e5a3d144d48a2107f647bc4cf54a9935612bc20c97c49e8b26bc4d1891131aa3dec7a298cf091e52a27a4c9a5134661ac48896950e2e3d247d4914513425becab78699135e0d6434a89ad1e5a5e743ee8a711f266354c758f0f1e2e26a426784c31442606c4d58ff72cae1244215842d2a02267ab2bc9ad1352606c4d584012cae26bc92498cf234a140c7de9061229205c4a02938d24520234c178ed9020e3ad44dc4ff7a29e12dc9e5c74b0f113d264d289a32df65a54ab78699135e0d6434a89ad1e5a5e74c3589110c1a18c4a048f931ef63d244b592e7091e10b4c325695935a5becbce89a1134e05cc12f9694adf726844d696fb135612bcab793cb0fce26bc20c97c4a7972684ab7986b134624444d293cb0e2e3fdcb7d89ab233226bc4d684af08325f128ccc9a51f52268c8cc9319205e24842c28f132476511c4d456fb934655bcc358911134a4f2c38b8ff7306226bc1ac96fb0c1a478c79591f112d626bcb8d89aca3c7268cab7986b122226949e587171fee60c44d783592df6478c4d189a50e2e60c44d78359135a53c44cf51e3934624444d28717306226bc7d489ad135216149f4962112d65c6e865848f085652a62169864b06321fc8cc4ff7adf626b44d193cb0c6255bc3179569135e61ac4d08ff7135a268c318862f2ad226bc1ac89a50e2e1834c188f2b23e225ac865848f085610b4c325831935a268c318862f2ad226bc1ac891128123dec7a298cf091e10b4c324ff7935612bc20c97c49dbf1064a2252afa55e26a2b7dc9ad2df63b7c4d189a530d624449e5956f0fc21f743ef87e3134263547fb9409134a4c6424896eb20ba48bc4cf4ff7935e3fdcc1856fb93523b7c4d289a330d624449e587172ade1f843ee9409248a26843f187df1346269430687170fc21f74a049483135e07a4b7d9319295225ac8c6971b20ba0804a3d8f752c1e45aab8dc9a1096e5c6c4cf522f9342099c9174edf9dbe55bc9e5986b23c628844d289a312221c5c3f087dd28123ea430694830fbe26bc53887e3134205ccbae89ab0e963bb498c93e922923c5c78798e09ddb52a44b590cb085610b4a80899ea3c7268c4d287170fc21f74a049244b03726bc20c94452d1e46940f794049dbf61ac4d189a52ade1f849e587dd28121c5c92289a3122226943f087dd281226a438b8fa90b0a1834a4187df135e1f8c4d0817304be07a4b2b8edf26324fa4c0d4edfa95251ec4b5905d21963b7c1fb80c523c6123c77682752d8e267ac0dd7a713554916421884124754f2e9e589a1248a26b2b10c9a3134a1834a418f4da3e23d349714fdf85d660ca9e5d56f135e26849e589ac9dd31dc43cb8790a09f26a467491f5302546664d2896313461834846954f29063d367978f4ca797269c12f8173134e0314b4a93cb1f9d470e3de91c2ab0b2924929548185ce601ac35d86b2ade52041ac8525219628d44d6549b87a60fb41e557ffa7025ffac35d56f2902268c4d2986b0e2e526c3ef87db124e1f9c3f28923123e50244d684c9146a26a4ac2923b2332267cb258fcf209e26847ce94132e323ba2827c4c91352413c97191f10b0a3cbc95f85db1fbe1772774d8e727015616ac2956ea333268c2c391992d215206ab789af0fb62694c358699069e)) (q (ReplayFast.packedGroup 6 0x214447c91d331c946561af94eeb087068c94b4ee1933e506c4d7898306be53ba941d41b135e1a64b488ebf263248ac4c1899f323726bc8da94ef2d020d344d59057acae5c82a8dc3f309a650d4a77951b210a0d347e483df2cae013c95190571f8a4c6c84e4ed9af4659fcbf5979d24f55bde4d7868d129263aa742d15b1d0a3dc2b48d6912dee3ba44cf56f7a83626bcb7b8ed93236267ca0d91b5135d646ec8a899f2d22506c4d796f70d1a5ddcbce991b321a0fcc26992ff250601240278f6d0556456c7709842a5075ddc2698ecd24ba3ae4a1a96571eda4a0c8928443087a4652770c443087a45428cad15b22a1610e94181ad03564f0a76cd41b135e5bdcbce991b2d22643485f89ab2bc6584c43f88f911ca41c482e8ed92836267c8da89ae9db36454bf5899f26260fcc26992ff1db2497475c91989db30fcc024804f1f923db476c9843232a3ae44fa8ee103460224a3356f789a6478cb4896f72d0a267ab7bd6912dee5ddc4cf92ff2f2e0abc9b15797ad22506cc8d97972c9a267caf096f709a663d493889af31d6252497f918f07e610dc221985710a226bc75e968f1d0563d64cf969125fe63d2c85cecd3216469c7b6912530b13a0e4b09192b0af110c21b885125fe0fcc9ec968f89a644fcb4791990092067c0d582ab22b64a5cc2b577783ba5dda75ed68f23325c84024819f03563ae475e82ab22b64a5c74158f5b1ea53ba9aac1811f9146be06f8202af2f506c4d791b5133d55ce7b691832eed3ad697f9363a77a3db2b7bd41b32365a44c868c231bea26bc85f89ab2bc6250cb09967f10fe496469c87df0fca0d3c45b96f72ad250f44d595e3116e5bdcb5e88b91b66358c4ad88df22a621fc4a18da3189a59349da986126c61c2475a8c0d133e2f545f4911f1fde3fe47d3933d266e30645ee8c2f2c6a55ccb159863306e4d04b45979719aa547cabd8cdd19d64d1c8d78cf31b9a4d52c86c9af2456223c446943d2d7a552ab48c4d323c65a42c8ec5cb2a9540364d7894320195a46b4884d3134a506cc8d97a3135626bc9158699111a223c20080511d9a50f44cf80b1323a642cafe95b3282a60bc38b990cb23b100483954b1a3a252c2b48d41b135e269434c991b2456223c446943d2d21646ea0d89af09a6260caad90f902f63f24a77899eacdb26bc34c966cb233086c10a9150b22f073c7b8590f90b6643a89ec819204215d489e566f935e1a34b375915aa3e526c8485913ad9656d2c88c35f06d60ac4a1a83ccac2726bc3ed9612b21f25e449f9260a3a71de48e94ea99d52080ac86d6572d8d642e85f8eb9055e5cca9f2cf712016012418c573390a25ccaac2c17d2b0a4f92c84d43507b60f42828c28520a159462ea9650ae4f05b4b935907a59e26eac82c5d30d021c649f2541b85de506cc82899eacaf0604b2b5733a4ba0c643b887bb28f96416b8c8401083201442699905270a5ccac82d84d10a25a3e85f84d324e246648a78eb92d1d45de7ce86531f6d4ea693f93f120ba4a62a9ec243047e3dc2b5dc67723ad506e1a5941aac6b534ca90985e9dd30144142971aa8bf1c3c929581b9b9a4722c70c7d31375506e177941b31c2267c9c2971922d5506e4cf90bf31c24c644d588f92f4e10b475f941b00a2606c269945f2c1221448e684012e3261547748f6d134a56e47ba8181254662acb22931b2bfa3dbc986909d2c6a1e1a89ed13d23116386c0d98e131fa63e2c70c99f2836517cc0d90cb13560144269851b0a461004b8c98e1270a5aec75c838b070a3db4afc817b04f254f425152dda5ba4b8452f89a4ad77100402884d306320bec93858e189a6638485f885123323ae4b47d25d06321dc43dd8790b00f07bc98558ff8bae1754c72545f85de517aa0dd41b133d5e9e4d585f511c649bab1ad1672c2d506ea0d82ef3099489e1e4922707ba42743c384bd2c6a448ac81c04f1f6d3a1603b8e84a837506c75f842d286a0bbc1a583f32a093ba67de8ee924b9506e2e9981b217e0d2ca0d89a532062104bd389ab315663fc1779806b207606c17785d3217e134cc81968f2f4e07bc4228835233249c4bbc8eb9229e5aec3c85903b0360d2ca0d89a505de134c4d598ab32060bbcc03590391f250f42e9990310764ea4c7c590390a20d2ca0d89a50e32432cc5985d3217e640c42298f90f121e44aad979d03da07bc2b88f6d1ef63dbc2dc930d2996014479b916722ee585ac81d4152272212ac7fc8f931fd640629189b8a39b26ac47c98ff0bde62ac8e690b9134963fe53887e11f2644dc8e957a7ad1e5e9c9d4575b82da5d6ac7ec1ed03de48b2c7dd5e1255163e61b7835f249163de381976125854ea6bce81e127525052c7acebd2331475625b91d4a9a74cacc2f94d32f9d465672d9194ad8f469cc4e551d815e5472766cec71d9a0c62c70c8fd24e1597e118965ea90b17fca424eed9d8e3b347d8571b8802607a8f1cfa321f14666269955b2cae43e275ac63d0c72458276cd15f232e46567679194aa0301241909616b13306040bd8f6d24526262c0dd81b133d5f061fd97c0ae670abcb99965782f63db2b2fc13522a14ef602793bcb0370bbc8da981b2cbe2694b2b85070832597c4d28699303621444c182ef217e134c87c92712ab65de40bd8fa3229e110c1fd80512a0205ec3b888472eea479c8aa8eb93146) (ReplayFast.packedGroup 6 0x5c1296bc9a10c4642a496b591787be267aa6bc75b27cd563e5f38be92b1e268490f89a329ae645ab50c0930bc203faacac9af0d325652c21c96331662694048918aa7cb1a6492a4ed986664e32b8ec9af12c25c72c8dd03f2bdd61564d381e725e54666bce92f2aa27544c4d055159342099ca8a54d189725342bdfc33f2dd14c8e3db89072025641e8ee9906a6431f7c1fb83caaa8b269c13081db2a895b064cf807d04ce5b02abfcb3f133e2d3ca83957eb07b30344d28c23223e60f2b20c8532c8144867fc933717ba617c99891212006303499093232f7e4c9a7efd79d03d2505291ad5752469506e177941aa32b2524c7856d7adae26aac86d4770f923ee292fc8f927954d8684893d8a837267ca0d9361135e497cc8695b307f60144c1791951dd2269491593191fbe4662839c771315160ce0be9280b21b267ca0d9361321a4c6491589a530664bfc20d96571462134c940590da6c2506cc8689a5232a3f7c97f9198b1c31f3cc7057c1acbe3a12c0ac4ab04da605292fd3613066506c92f841b2f82592c2e9899f07f641caaddc1372b75497eb25925f00a261549b089af28362694915888f111a267cafe8699232a3f7cc8d525fa4be5c84c19525f933e465492f8fdf25fe595a92fd41b26c264344d24eb5825e4542a71c33129c54d869b0899eb22b11f423f9586a39704d495b929b0902537ab49d02f2dd5634e2f998d2a6c360cc26990fb306610648ca818102f64d82bd1c1350482080a9dec88f24fd45de8e89176a07301dc81c5833935660cc9de941b133e3ba4bd189a4b09b424492553bda77a4c644cf89ab30666134a0d83db2d2626948e591a331666454163920f1d696456c1989af277a4c644d5941b23961f7cc26899f07b65a4cc8a51cbb09a267c05891cab22b26acc1989af1286506c925979d134a0fccc2684d30e9623e4c8a90712bc65404bba925f20ba23948ad8ed901124f94a05814330855a4eb4996a0a77b26acc269833133e26bc8ca93bd287a269497f97029fbf0d247ef5703935621fc47c970320e20d24b485703935623e4b81543d87b626bca0d96a10ba650f4aa556a1935e5a84c8e954b069e592cb41525f8636497ac19d833133d637e3ef98deb213439c9a65833b09a60cc215842d321160cec26919507e60d2c1ed83d1306602d48cc590987e60d2cc84500d9c96393c80653d3851648e2b40c7192d015fc64b397f0b09b61344cf500d885a4662c8ec9af2a9664742e7900cae0726acc19970327a549ee040927aa36b5b0c7b6584d935623e4c2688510e96474ca0d91b5237e4c641f9984d10a226ac47c874b069610ac2169435239a5e9c1e880512e324a8cb2b916b108e1dc4b9790d72636036c3c38ee122ce2694c559139261a44da8dac9af236a53ba8dfc9ab11f26134428874b23a6506c8df9195069660ccb8c9198a37f26bc8da94ef935e26ac3a591a32cfe578c43f88b52d5e42428e6c9ab11f221443a591d30fbe1f849f491ccb09b26ac47c874b2836134cc2694ef135e0d3c1a4834d1286595c8df93191fea493c4d298b3315a53bc1a484292a3562b6940920f315946fea778349069a4662c87c709321d5a0634b9414a9cf50d41e34ec5935617d4471919aa54710644d5842d08564f2c4cf931b2e3258248b59657254547364d7835913561d2c8e6525f8586497abacd1d12bf14d561429224a837267ca0d93552eb226bc4c18a631d8a5c8420e81811f91534e7fc94d29d8b3b1498c89af069e0bbc26989ab1286539cb4088f90e962694aee834d316622e4b2b9281241e62b6762834d2cae0fcc17784d3286a3f2475a98ad009e4a8c9d88431263646fc9135913abc2644a9aad41b05de134caad90f902f63f22a0dc99f2eb226bc4c182ef29dd5d661a5899f2eb210644d588f92eb210b421584191356506c41a884505de0fccc84874b0f124c6cb8c96572e5e45aa96bd70125ad5d664cf82ef09a643e4bac971923315d66bac91951fbd44f640e913cb133613cc4f541b85de46541a590e1017e030c8b58fdf23315a4682e93d2adaf2554b6b56798c1659e2759c14b2ace3acc950519585de134c8ca840100a23b34b488ebf28366264b488ebf283626bc4c193552d4a42fca0d89af2d223afc8ca84011faa46d44cf4fd594c6260c26980511d9a3f548d88431133e26bc77489a52aca546cc565899af8226acbd1840100a2134c4d28091050a6154080989924523a6c74e9191037e39cc8ad57c180a24c6420e9229245661544d25355883a5c849aa97c0a09326bc346898320915b5e4d588f92dad46568ca899e9dc30fcc0288091050a48a40855195ad22465421a8433083a3b841f99283134a3afc98c941b135e42fc269968525fe3ad4a1a921b2cae3dd4027912525463b348ad98612dee4544bce93d93222174cb9994151f7a474438e96af21624be4c858fb7234e578413289d304da036410c8f7122764bbcc3395571dca585ac88c3f3083a6442c30c7df0fce1f941a793ff079a618407091aea32b267cb489319217e506c4d789ab1286577477083f32506269475f84d32d0a4bfcb2b88df11ca23748ca87df234663acbf5895b116a5e7435086a328ce3ad474d8e952dc6174c3ef93112f0a4ffc88e93b520495b8ea8096e305f64a02b71d3f3134a497cb0b8ec71ee2456cc2196e2a8cf))) (q (q (ReplayFast.packedGroup 6 0x269c4c182f905ee0ef41df83c32c5e65f43f687f710725024b5a924524624a0c8e887170e3e1c44cba8091287641dc81a8fbd2bd23d4cac598b30a520e7c92c8f5f20fa460c7ad8f912ee565f6cbe899ead6b50244d682ef1352424490b96112e1a267acbec9ad05de26a4486997b134e260c17c82f7077a0efc1e1962f32fa5ad4848923127b247dc7bb938132f2295452b89a1206e521c8c1957931c6639c7ce813f11aa3f4c4678f5925721ed43db8f4127b23d7cb1298ea9e8326ec7a09843241a406c8a2858721d965e64d691f71eee4e0477e89a713065ad484893d905de26a448683bd077e0f0cb0d930923a2607c0489979228a41dc433959b027e56a295cd2b92026451404894a2a90f3ef43af96e0a3ef5ad44d68f6f1ef24bfc9c056b5935a0bbc4d4997b134e18c490b96112e1b26847d283b90786455acbed97b134e260c4d682ef13520efc24a848b32fa3ef43af96e127b21a8c8489409242e58447d292ff270e4e02cbec9ad0916125417789a9121a65ec4d389831b9a313417391f519aa33a417c83bd07720efc1e1997d0c62485cb08970d167e3e944d08bc110ce21bc7fc95811a722d3cb5a93592a0e5e9460d8fe3182e4cfc61891f71ffe618c9a4957d19ee3434be694872cea1a64801983d204655e4a89983719be37d4bdb5487812226849ec989b290d65f6cbd89a7130626b417c909124625784cbe8f772702486c8b58ec31d2a26acb88984cb2fb26b47b78f7925fe4e02cbdc9a7135a0bbc4d483bf1306175c42185d5205e65e44cf83b92c5e65eca4d931727ce4e444d5597b934e26b44cf95fd1ef24bfc9c059798eb64d84af45977a3ba4932a1dd1450b0a4244a1d58a98fae62a2cbac0912d6d65ce4d78963236565c66a2985b28c165be4d690f913f649c29cad395134165b64d5887f128a4fb2cb5c32325a565a648292d2b2cf21fcb3954619b465182a1bc9a70e0650dc96153e5a7ca26bac7bd8f7134d65967c09130b2c753747e65933b09e460cc99584db09a26baa30cd3926ea533ca305961aaea43e2cafd8eb135d5bc698c916b135e5bc4925595db2ba05b4b1784d321f165763b889a8b2b726bcc279440b2b314240f0995780fa0ddc1bd8ea71d9e3a12a98d531134d5f064cf8e6d2f8146c64d5851513560ac48d8543f883250fab4bc4b52d2d462633f9188a8bb101405883cab10f0ad4c4354bf9a9e52fca2e55498bea5522caac16d1341654e346894524b13ab67378eacb2a30ab41bb594f8d32269c0b997f8a46752649194ed586ca0d9c94f4e89887604cc21c95ef1d123b52ca6d1d129ed39fe1fd80511cfd652e1ec8073329255ac1bd8e8d2ac165261ec807306ed651e82e90789e8b09847a2594585624a6aca1c509067e0dda8f0d1e11cd63edaca0d23d14b648eac9fc07b327b0e8c1bd577d87b25df2c9dc0732c1d54d6b259534ac6b58d4b5a5773aee62692c9cc9a713061a34afa98f6b26f26bc4c187ed2cda29e4aa94ee192863b82c9ac34f0fbe5a62982c073260964ceaca89a4ae730f9401c9738b0ff26bc1a5987ea7bf2694a3b868127bd64c68788d5aa07b17bc81e528182da4a02c97d18f0a124962c96d14f250964ae0b98633134d64a620c98ab13556166c2c82031d563a8c94a56a984c214240f496a8a5ef07a42848ea6a077469c81d92f71ee1572639e95c8b24f26bc34389632065649608983ef02094ef631493bcb24721fc4d5501f8d42407ac90c9a70d1a4dcac8fd5e12a460812ae3c68d2b8d3ec67d89123008e01347b882bf1ed9616674f8ea525293a0e15880dd2d1f58247b6804b1f413af64d18f7127263a8cae056f3864a5bcac2bc07d2b7a46d2c7ad71923694d8e13396a8a04b268c9c98f71028a5702ac4c99f2b124092bcbc5d70baa5b8a7f5c5f91fd5409680d936eadc740bc7b790652621519e03c956aab571fb4ad551b5a45a46d28d7c9ab095e5cf6b9e89aa9dcb25149be8934aeaf0434bab555780e655aac85d43913494be67de87592e8549b6046926cae6705b4a0c89a2ae4f134cb935911928a56963f695a4b0c3269c37f870f2589449638d9036a507269ca0493089d3b267c133803723d962b68e898aca9df134ca774e9b9d22132426988cf0c12268aab2c26722b63a140989150a36326ac09b916eac8323dcb204fd58ee24cbab52c9a309a601449aa558d8a525632a68c3e729a13ee63b89714b21b64343e38fb8a44f1a0cc0055ffabfe0de2b1ad33713462f545ee9634aa373054bd08c31295962b67ce860d2375633648698cc9feb5784bce82492585540e7b7950327f94bbe1d18087021a4bbaa77d41b2e4e2682c41c9a1095e04dc9c9816d25155bee77c96faa63b3fe499b8bdd30be305c98e9883224144e61a780b107b64c8299acdc523924cd28b3c9ad02da12bc7d54ee1935e260c3ef924aa63748a48b950d787b2593aabcd2ff2af24e02951c9ad0996109490a527b934a460c8ad927aaf4f58bc3c7576786665d9a8e6d2ff2ae5608e0869822b103022cc40528ba5162682c79c1a731e539f61fe83ed1cf95cbe7b693812e5d46fe0258f6cad070ad49c9591d969e541c9965691935610448b6949eaae7486cab957038daa4deaa1ec9ad0822132c943570599aa413a99ad33526664262939c9a924e6288483052d7934242a431192d72e02) (ReplayFast.packedGroup 6 0x5efc8b584ed1d4e652a7afc9ab08323d7c92a56cfa42a12bc4d5887f2b8e455c133818f2e2264cc17b996eae2301f410297110a12493a7afd79d0d1a529acabc267231e569480899569d7f3afc1bb562b8efa175c8a289830fda54ec3af88671fca1e0c81a87b1121a01444d14e898c564ff2bf5c9830fda175ca9d877d3152215c4d1887f26325fac31593fd13061fb42eb953b133e160c0588f150efa62a442b89a310fe26ac4d68f751df664e4ad98fa100fa1454086810f1d1202c44d189832b663e84087887f1356145403e89ad123a4554c2c955c9d133a24492994322aa0ad4c2c8f709d1314544cf807d32be59b4bce89a52cbe5ddc80d90112d895fae4cf89ab135a3dd44d084af02da4854a3884d1098a02c4bf58e890a1e58aa744c9ab021e406c15a929f256e5cf48088e88afd7267c03e956aac571434ac3589581126252a30c9ab0826621e4d58f7122da621aa00c0cd01a20dda8bdd8b30a4a5c2ac75c9a127fe4992aadc9ad05ea556ab69c9ad099610949435695a17e5a52907d41b13414fee9fd9808ade30cfc86b59759346161c4869040a1175784125908aa183242486053f590de3f52b86c9af084a5f82c5bc2e72eb5519e4cf901b28ce3dc2860c8792181610683289aeae630fd491c54a784ce529ac80c51b320151c64d0813303824a2abd2cfbd111a5abaaa1d5432f4a2682c4fd89f135d4c7698e842d270213b49365205a05a40d298ec42d085650d427583d907ee0f42a17cf6f0b0250ba7d3cfa717ce4d64ac08bc1177e28045f4513da27a2682ca5d94b133d3ec67d889a8a397472c4d553a98c524ea27a2c0b91e8949ee726927aaa0744dca81587184ba61c27f4cfe926395a4e77c9692ae5f595cb9754efa9de26b2759ceb313456266c4c89aea55f3c1495752e7935e0cfc97357038ee258bc1e2597d83be65f2a2ec86728b93d967b29702a77b1a849de5051a0a2268ab93d7271359535e44094d6ab932204ae45321869e4c82c8fc703323d60cec1989aca01b40344d65355a6aa268a839c7d720e55d6ebad89aca3ab0b8c8ea5501aa0226a2b95c3e72e5542ce85989aeabcf579c4d55571aae226ba7d5cfab1359495e4859256b0231f64c0850df935e437c9735941b282269a875d0eb135d4c161a39304a03f18bc80f52ef80f24bbaa68c27129a143764d290dd25c55a868e896a0b21f23fcc875777883a5ddab1fd63f134d51be178946eadff1b74b7f564dac9a269aa4dc7e5293562860ef98a0ad870bd4b6156af9df65aba983d917260d52fea5f8d4cace759cc4d758c385ce630aa0bce551ca2563aa4cce5b1cae563acbdd97b13594aa67d292a8b2f765ec4d183c305ee0be4a4c83bf282e0be417b9183240952664d3949928e1481617c82f732f6268c9028e4b2e62260cc2098b70d1a6442c5bd20530821fb4cbd89a305de26a4b17899f07860efc1dc83bd05ee0be4c5b970d134256940a4915704ce4fd401b9959263225848755731aae626aaad2d18f128a01f4ade570d8fda3de44d189a92e1a57f44c1899f02f60524ad289830d1a6442ad2d68500fa5694b98941f2a3e4514c3e55a5a82a56948e8918f14f25b44aec93d9071240fc8dd954b32e96106c2089450d1a48147bc997b13460bbc4d4970d2bfa0be40a489832de2483c38185f911f2577c31585712da64992907c9a127ea4c64216992724b214cc90756f18d1a3de4725898320ca5bc4c6e98eab0830244cbd89a305de26a4902970d02920ef41df83c3308230347f792051c9665ec4d182f705f255cc69c82ef13520b9cb86962f07860efc1de98b721e234940bd81491ef247d466a8ce917aa0ee4294852f1bea21fc8bd93612a3e26845e094c127ea5004ac08fa7091e31345ee8c191b9a617c99f951b1ffe618c9a4957d21ce33dc9a68d0d2fa23514a30985b19e63374c1b962b184608748f0852931665facafe89831ebe1c6434c91b32d9e547cc9f89a1281a3dc28bdc87f31665fac0a48983050a65d47af86992d9e64fc7b895d9133d6106c2092051ef257f41df83bd32f6268c1778149130645ec7b790652122267cb42807d2d024f1c4d05841850a65d4c2053c7a7ea4f1cade5681ad026304a0a517b872a268c0bd81491352547c4d093f502564e7c245928b133d4d864c1906526c15036a06917aafd70e7cbf54f5fa8165dcc81f97ebad323b1c1cb58b78292392c7bc89830fbe214488e8091050a65d4ab989ab316e5facc20d84104595c363ad95c2b16f1d2c3ef898326f262da902c3c32702023c90256b5a07e3d4acbdc99f135a0bdccbd92ff246965ee1df997b282d65f60479204b2f765ec4d389ad05de26a4cbe888d111e5ad43fb90652812485cb08970d133d5ad6cbd89a732fa2234b5a89ad05de0be417b83bd07720efc1e1962f1ebd4a6694c8ead25113d7e4d389832462578443f89ab14f6223c4469319135224348c19795249a3d7c35797af1272619c997886110da024483686230e0242a4b80943b20fa23cc99188ab25a541b6048918f135626842578137293e41b41058ed122b639bcb5b91d128315ebeaf089ab0a2a5084bd789a70c4650dcb08909124625784a9197c0af5f2684a9197aead6b1a8cb5a597d935a0bbc4d483b9077e58bccbe87f529ae526c3ad931713564e444cf597d935a0bbc4d4890d32f6)) (q (ReplayFast.packedGroup 6 0x269a882c9ab24fe417483c916d30564412733ce671cd64a42974d18f128a4ba2cb2d965297d4d1e43f95c6aea31fb41a79750a9cf0f64a734faf866e3db47d7993aa68b4d149a397ad19ed5d162929744a6f726a42c3890d0c5e4deca0451fd855247f29bdc9a910de1d6cbc292caa25326b4269994aa6633fe49984f658f6e1ed47b2912926f566167238e4f309d660e1a596e0b14b6294b0f51fd9cb63954c8d52d3a5a647f2cc0d38123dd65fe7638ecf07315566aac89a89d2b2f74c2f4ec3b0c607a462657b79f6657baad7d5af134d5cde03e820930ea5cdaa89c87f2e39408e28a965ea2df5d9ccbd9402a84b1c5ca1253159ef2412c98a927f1eda268482e916eb07b251443f98e29e7b3cd479e9102adab5b544d5500387ca5ef2b3ac66d1341528e7c6907ca11709dcab155d5ac96099caea908aa22f269c38e9116a74f26bc9d39018ab5330bc6225873935233a48fa9872a19b26bc19b90ccabe757cc4d5559ba28a4182bdec9432f79441e1a78337220d5316b8794c4ad6b0cccb5a55ff866e1424aff520d981a447c992584390a62134854503daa32424481e9064aeb75d6c4d659719a4a34e466a91f519ba343467997d132e13d0634c9258a573463c03e8376ac57117cb15575b89a60b8cbad4f59a6323e7423288d2ac471494b1155f3a0ba57cc53c926eb1af635c4d74fd3b1663e7410f94caa7670b1c9d958e3b16614a492c594d8afa6532abccf1f2579521e7b994590b6e1b1a79bc9a50e3216fc79b5979a7d24b42caccf6f226e65628fbc07d0a1265427c8d1451d22195c7db5327a002447c99350478462411a737c1371cdd3f6e1f98fda9eb740fcaff558b911a1d6c98b55e99d224a1ab5dc7032a465ed2813c505204d50861999420aa7740bca9d5045a08a5aeab9ac2ab2e693a1e7439298acc7598c4d657c180fa5ed4b4357c382525f0aa1bce9132dd475617196f91346134c8ea91e3134154f6a9e94372a7a08e49fe5437a7fa08ec7b854198a0a5432c9ec07932794b4e533878aa8af515cc0053238bf263aaa1dc7f50fee269c9ff9938a4cf33ccc2d92671a0141b64d084b703824bc299acdb726ba4cd2c33ca5524d159fe3ef967e9eaf4b2c7ab92baad2f0f9cb4b539593425d4c3c8914f27295ebe38e91d10e2e3f444d250278a4a409a745c7171d154a269718f2f23e13ab64d6817d2e413f861ec8fe0b183525cb5353c78ae2497a744cef7226e3a22c65c8ef319565a63e8867132d13b2676489a8ad0316dc40f8816af9726a49f0942922365f2aa06c9a521761c64a14594b935a48b487c57df92d21d7c46854c5a98a5f7cac7552583d25492c0ed81d2b0d44c68988f7d297d4a0693195dd229e4a044d0522f934205b4917555d87b255727afc27d303d44fe8e8871720dd3afe8a78e91250d57de8b49286ad8b512c8165959ac3e572274ed02f2e39655e03e92f6aa17149419b950aa2af0cdc925546787b2519ac43d14d310d59b68c785052cd95fae0228fa0ac7b0be4b1e5111ac5e4442951d14f2545589621296249fd723e47f55571aae226ba8aaca670f1d61be12f986ea7fb131426889b8b29b1ee481a50e185de4382ab8c42505ee0be47d79570a3770704099819ca2df26ac158916ea79721449e55549aa923dca93cd279237558ae2328fb69fd73fac4d5553b92c259cc52e9254a4cf616c93387c119fd580e7ce860d2c05426e2db909b102d5efe8788d56b15362a4bdf8849135a54ecb1589a5329a54ec4d389ad02fa53e2ca6c9a30b0a5844a0889a1329a267ab15c9a7135a024413e962b018a1df4b0893fd134645142c183f728f158ae4d094f7133d62a6c548f1510ce1df4a9d89ad134e0fdc062875f25960bbc4cf96cf86665412c54d53b135a269c48689a3018a53eabdfd53b0fda219cbdf89ad0efa212cb258f13133e62a448694fb134562a6433875f25960bbcac889a6af7f26b4a9d89a7133e02e443397bf05de62a4a7d89a2af7f54ec4d388572f7d62a62c29112aa771df43f68f751306175ca9d98a910ae267cb67962b22aa26b4bf589830fda175ca9d899f0162215c7d2857122ae2682bf5d21713465facbdf827f05ee3d12bdfc333271d54fe17796f0a2ab0ccc3be89830fda175ca9d899f31525b3c8aa89ab00fa58ac42b8f752a9a4e44158993300fa3bec77b8ef9016254fc90b982113465efc8e8827f2b666504a5389a0af7f0fdc1c495f8a2ab1df44c185d731521fb4a9d96cf2c56267c4b089ad10fe571c03e91550efa260c2eb98a90fda54ec4cf887f12c2571c03e89ad2d9e58ac42b8f7504ce5efcbce86992e222694095901132ae1a644d2899f04ce01f474e9958b2af59cc74e9956af7f175ca9d899f04ce01f442b93c12f7e5b14afb8ebf24aa175cb4481e1247626948e891e926e202c489f8fa09d7f3a9c7478e9d1ee145564d0951f2c22268c05895b31f4245544cf80b10d32269404883f701fd45569e091552f7e5b1489fd85920355b3e4cf89830fda175ca9d88570efa1d7c43389611eea3bec77b940927fe3c544d189a1135a05b4a1996cf135a25843f683c3016a0f0489f90fb21f226ac8b592552ce65e748c795a500fa3afc7b656cfad9e267c98c8f5f2632267cae3807d22ae099c01b994b2632571c133979d0d322694cab924f09d66562ca5d3c124aa) (q (ReplayFast.packedGroup 6 0x50f2850d45321421e34c8b90bf06665d0ca2d837f0a3a11641ce94df1da966f6b1782ef135240b495e88cd0ebe1d6c7de99b7218604bccde59b7ac5e0bbc17389a9205a66cc4d184cb336a56fc81a914505ee0be44d599b728d258bc17782e7135240b4cda95bf336e4b444d590c3206a0d0476d857b1e1e3dcc9f791550e8e1d5496687fd074a66fa76dd62f05de26a48169035336656fccda99b71db61d7cc4692bca8d34e04b3596571ef2052cab392a123a251a49cf82e725a2463c4d582ef135240b4b178ebf23363f0c9378f73217e3c648aa99172a46516a9cfd3ef257a5c8c78c8f1d1f7a1d6c3af88cd134e3dbc9aa83f7134a1a5c19992f5273e268447c9867b0ce49aaa34c9a9205a40d42bd8f0f27de3afca3450c3918e232c95e5155a2aa430ac46cf7705ce4b444d589a3228a0bbc4d4902d2c5e0d34c468f7d1e3215f41fb982f285a0a144d389a51e3666fc81f99ad134223e481498ab337562361a688c905de26a43af8f7725a2463c4d589a3205a58bc7b9988d1f061d1c7e192cd229e23e4404880f1342535c0b699b11ede3afc4d790c72c564e4c8e8980523e264fc1db997c9e374b444d589432e1966fe8c780751fb30dec1bc9917217e1e3a76dc34d1eee58bc17782e7135240b4adf89ab206a4514cd980bf07ee023497d8edb119229b4bc78f731e3215f407f8fd929ae1cf43c7991710660f2a7eccf6f25f6268c8e8828504fe26944d39645315647c44d085df335a4afc2e290a51fb23df481f4edb87ee0d3404692fb017e3ddc4d5962f05de66cc4d184cb135240b481a9145257a4aac7de875b01fe6204b24942d30963dbc13c828b134a3b6c4d384610a3a62accdf89a0af1f1d1c1d292ccb36f26acb1782ef3366268c26589a9205a66d4adf9035228a0bdc17c905d336e5e3c7de87a30eb61d7c46588cd27de4aac2bd83f7337a4e049148fc91eee612c046982f2c924becb3284610a56147413c8edb337e2682bc7c9ab336e4174b1782ef3366268c26589a9205a66d4adf9035228a0bdc95e88c9118e5e3c2bd8f190afa3c7478d8b4f17d22d94cdc946513463ddcb3289a102da414417382ef135247d46748bd51f4e3f8c7f6963518364cfc66a89a5184230bca569343269202fc7bb89ab13460bdc17c962f02da66b489896471ede17c4606969d30de17bc9bb8c4d1782614469298632f763ff4873957d312e26ac7bb8f6f0be2268c0b680bf20ba368c5ea82e705de26a48fa8ce919aa58bc4d38c4d306e3374679985b316a4d3c9bb8d251a5a351cc9893572c8a01d489a89a302da132cb125135a066358cb309607226a355c9b6904f07ee476c59e8f48a26b268c0b68f771b9a41744d584cb1ede59142f880752c4a44d2a32d3812cae3de49fb93552ace591cbce89a523a251947b759b985de26a42be857b1efa231c46489a3099645141fb99b91eee02fc1a6808d305e50b4c40964925f609e414589a7134a3b6c7469025135662acaee5025934205b4812918b07521184afb59b985de26a42bd905d1356268c265914505ee0be49c0966b2cae3de49fb93552ace3afcbce91d129da498c8f889a70e7a3dbc795941321d55e3e17789a92c5e40b495e89ab2b7e3dcc3a392cd1ee63e0c4d58747336e58bc17789a9205a66d4bc389a13366268c0b69035228a132cbc7914f250e431c9c982f92cd611842318429074a4044cdc82f91346132cb1782ef336a26ac3a3978f229e5e1c4d0816d250e59ac7c19035228a431c9c984292c56071423099b1118e23244d782f705f249ec82d8093100e482c87589a6a0b7474414291f120b6653cb2e89a6b37f45a40b69286b37b58bc17783f7135240b481a93ef0af666cc4d184cb336a45147bc93f726aa559c7b7979d23a25c8c8f889a701263cac875834b0a4a0e3ab32c9ab0bde5772c37c27f30dd591e4d595c91e864de493192a3135d5896a0999b10a125894102846d03164a8289acdf5206644d46b19646a6ef4ddca29964525465992aeed5dd33771cf47b759b981060e4acdbd62f05de0b9c4d4902d2b7e40d444d88970f1a1e444cf8f19322e3dcc3aa92cd00fa66dc21294132c4566de4d783a506665b42cdac8c3117e4af2cd9c9a9205a40d4486857f27dd66c64d6816d2da556fe45e88b325793d964d28f652b7e41f298dc2f726364e0289acda31b4e44d2cd7c51304d20f5c96455e79356250caf359a7884a669ac23ce4d1c96611acd6c16d1cb6395c72984cb204946563ef91949e5b26bc8248a7b1e5966ae8c78505324e66a681789aea7470bdc9d159a783d2588acd2d2ed149a5952c75c9a11df63bdc47c857131d5668ec59896121bd6686b2580c52475667e1fb8104a097181c825599d8db208dc4d25623866e588ab37c9af0fb659baccdc4af2d29666667589a9268a4d24c0b957cafe3242439189812fe14cd6b039334ade7043c023810aa78726949e1915b064e5bcaccbd065211d665603e9993821e00dc0775525aa4a269ab70d49726153ae675c96e0b32309fc7a2598f87ee0d241e256fd821a5bf2cc6c33b073e3d4acc5c33b07460e5a941c9a721224a0acc4c9a9058e662297ac39725ea024cc5991f0b3130bb492e598793462f4c90f8e94a97f546cc31514ba296268a948d145061641da735c4c1098e26e2b4ac4192d2960163509087300a) (ReplayFast.packedGroup 6 0x5bd4c7f50b7a31e250c85b84f8b1ff0be48fc5983866e26948b7899eab7f17542eb902f130642d4ace95c6a2df0f648b75945b28a26aa810c99f2c9640844b189a52b7e258448f98b333063ef44d6979531fe26aa810c3f723b556fe4d6964b2e320d2c7bc83f727025412aa8ced1256d66d64d4907d228e4af2861d1d104f65052a03d3b924e2501c7489482b36f174c4c193f4a2f3453c8bc54d5824e04f421692b4b2370cdcc8d523fa4a6292491f5637895e05b490a57f7afee26baa97c13522b654babdfcd2526da5efaa7dc9a7015e53eab2cc9ab128a21fccb68f7314ce5962aabc99f286a555aabcd57925954f864d286810e324f82903d2072c6e616ac4ac23307466252972c9af06964b92adac7710fea535a84fd16b0a12427ab89c07d2e25412e82596a900fa56d4b1950d9921a26948d6954f12c61834a418f2f2956436446d54579ede17b4a2b5961b2c226b29b2ce4f1c8e392c4d7916b274d5f4ec2d97d32f5a4d92b87d4172e1e5352a39d62f2de2267ab14d79d23a21adc8cb530185ee4e04a1a80732601498e75f9262ae4758bc17799b313465c8c725962928e65c8c7bb99b7082258bc17782e7135240b486199b53366268c81a80bf2aa251ccb918f77336e1044b1782ef05ce26a481690c3336a56fccd989a3206a0be453690211efa15ec78c9453229e3afc0b689a11f4623e4bcc991710a2267c1a68f3eaf3351f485f873b1ede5e6422e845908e645b493d86952dd6417495b918f0a0e26bc87587db069e612aaa8d3ef257a15ec78c8fbd0eb61d7c46694531ede453c1a683f73096149422c9551135e464c4c1943d079605b4c8b89a128fa497c9d490bf13e64a72b14c9a72c5261544cf50219ee61d149669021105a0d341fb92c0a8e75c8c72599b708220be4808947323325e7c98d89a4a33351ccb918e4b2c5e0bbccd989a3134e58a48cc899ea8e75c8c72582f9202266dcb1782ef135240b4cd995bf206a51ccb918e4b05f24044cdb962f05de26a481699b3134640d48a28fd9310226a481695bf206a15f49558f7314da41e4c7483d9133d620605f83f731013f6617789a92c5e0b9ccdb84112e46392c17c90111fb22694b72848d3366268c0b689a11f46651c53688c9205a430ccda95bf206a451486695ed017e3ddc20882ef135258bc04683f7305e59248e891f110264d549f3847508e6406c4cf53e7a7523dbc9f39317253d43367bb808d219a0fdc97d974f2f1e117422c984aa8e751cc2be92ab1ee629b403a906f07b2267a837cf4f074a4b3485f912ca8e7268c4d3817d1c9658a417c90110822132cb1782ef206a451413f947320de39e473d8eb7220251e476b83b307fa3d3c9438e8d29be0ebc81d58e99e9e0e9496690bf225941e6039899eaf1f0e94816978f13423df478c903f20f24fc488250799ede04d483c873d11f21e32bc7cf732f1e4b3483c873731d1651e7bb89a9205a66d495e8fbd0eb61d7c466984b1ede11649f8994724fd5b96cdb962f05de66cc4d196e52c5e0bbc4d4902d206a4fec7b98f192e46392c17c90111eee66dc20899b31346132ccda91452052392c17c901108220b9cb178ebf0f161e34c8b90bf225940a695e8fbd0eb61d7c4668f6f27fe612c9f8927f011a0fdc295846d08b241741cb92a120f212ac9eb56e5934212bca1e53fbae46392c17c9011336e58bc17789a9205a56fc3aa93fb1c960be480890bf0a2a65244cf53fba59a267c1d280732a993f66b9199b72c5e0bbc4d4902d206a15ec7b982e705de26a4b1790350eaa3c3c72582f9202256fc03a85151fb20e9496690bf3292267a896c07522595c8ecdb84112c5e0bbc17389a9205a66cc4d1903505ee595cb91857b1e1e4fbc75f94530f161e34c8b90bf0666548c8965723ac5e0bbccd989a32702052c17b9657336e0be4b91979d27f55c8ecdb97232c5e0bbc17399b313460bdcb2b89a9240226842088ebf14da40b486199b52b7e5b943c89029133e645c7b992cd2bd21fe43fe88513126496aaf4c2ef13525c8c53682e7205a58bcadf96e5336e66cc4d182f72cae48044d084111d7e40a47b992cd0f22645c4cf95e90956132c81a91452702052c9508ee311923accab38f79218666d41d290a105de58bccd999b72eee268a850d0a11ede4b541a1807d1e9d5e7ebce86992f3d5b96cdb97232c5e0bbc17399b313460bdcb2b89a9082240b481a8ebf217e5b943c28f192342267c1ec833327215b96cdb841105de26a4b1782e73366268c17b96572e4657a425584cb205a40d48a2938102964a847718ebf1192559c8e88eb31ef2430cb72962f05de66cc4d189a9205a40d48a293812ace53b4173962f05de66cc4d182f72cae66dc20897231d7e26a4816878b322e514c85f95e90956132c81a91452702052c9508ee311923accab38f79218666d49fb94b31ede3d0c9aa833333794fde25591d1066647c410b828727ee3ecc21f837ea9db0a144d256e5934e5b94a7689a523e242bca598f6ea14347444d294b323e166f6a918376a6ab463c28290eaa967024c2de83f7051652cab91d62f05de0b9ccd989a9205a40d48a293812ace47444d184cb05ee595c7598f79336e104486193ef257a5c8c78c8fbd0eb61d7c46689a71ede4d5414583f7134a1a5c8f88093337a463c8508899113a1e32850d0a1229e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260c19b8699204260d486c9679315664a49ff93bd135652c4afd905d13565c64c1a98232a3a3de403e8509066e44147b884ab094a65147d6820309d25784132925323a258647d997b71d060dea86cd64b216e66ac2e9971907ee60d4c11998320964494b7a95fd1ef201f428485d50bae40bc4c190d9066e1a6481089a104ce05b4b9491b124fe5c64284833723fa4fe47b6527f934205b413387710c164e4c7b88f81026249fc47c9178a4ff5b24ad6902d0f6a4a2437387170dca1c3c93f99ad2206225486993eb24c151ee4d195d30e2e2434a04947b1f52520c82e9145020e5684adf96a924a65784c8982032dfe46e2afdc39f2bf552c62e9964b2b420114b2494b11f4165161208eaf25c64b84ca291bf2d4160d619b9835213d412ecc1964b33565bd4afe8f7907ee5c644d4904b00a2134ccc48f6d31ea2684c94955aa097592ccd596f52bfa3de4b8c89a9245a660c30583f700fa14242ea85d7205e260c86c83370d3240844d18717281251ec82e904b09da07a40f084e928e6494ca1b91f12372578435689a12d7e080c320863f1d36091412094e32b59412eb2599ab0bae660cb7a95fd0c1617548178699134651ec82e94092e3214244c1904b13425b0c98a9362aa13080c7d8c24125c5538ea718fb0adeb0fdc85b964b335601f4b8c85090baa175c81785d313060cdccc1869920423c047bd87f50eee5bd4a84931113520f648a1912f327a0e7cad592d51f7a563495f89a92cae0144269927324ba48b4c7e94d51ee2406c7389536a57f268cae987170c1a46e48d695cd25121aac27492bf30ae17144d090a50c46537480e92eb228a3f5c91681071efa406cbd4812722a14c46cd587f500fa0cdc98883d9225d46c64d089ab236254547b65395a8fa4e52cd5c3f723b556fe4d1890d0bae660c2ea90212b7e26accd584190c1a40bc34c95a10222043408997971346243420c860d0e2e40bc19b8699095e12ac25289a13202515ca1c8623334a4e2c84b81f52d595e5ebcb87f50eb6562c82988ceaf2f57f4a049104a62b17542eb902f33061a6481089a30c1a56fc4d599ab262a40844d195bf135612bccc1916b1ef63db4a029797229226a298ad5fd28124c52ad6c78d0f1642fcad650d9a16e43649c283e531860cdcb8c807d23ee613cb2b8f6d254a57fca6a903eaf2f17542eb902f13061a647bc959d2f2e5bd477290bf231e46ba86cd8c30baa175c81799830d324084b2589a32ba61c5c30690d91352433cc7f90b721b226a417183372c96660c4d195d3219e4eccc6189830d324754748927100fa0f94284971928b6658417f9158a3ab43644d4964b3306268cae990cf23aa0b8c200860d0e2e630c2ea85d7205e1a648109535307163fe4d084b731fe54d6c6e9288a19f630c4c1869909da10b421590cf1eda46d401a9055134255d48acd1592c654366cc189a30c1a630c2ea85d7205e408448690d9084a106446789ab0eb657f4c559534a1b3660c4d1860d0e2e630c2ea85d7205e1a6481090d9121a18342ea85d7205e18bca0486332df25674bcb875b23b2287cb7a90bf119e11548c79003253d4366c6e92891346243438b869921b252aca418f071ee554d6a9a89a0a16f42dca40899eb1ff268c38b89a908020b8c8ea98391d2249c2c1cc9a30c1a60e4c7f8fa8a16f42dccc186992042592cb1098d1321e267cb8c931d21c247e47e785d331be17542eb98f1135640bc8c7893929b2526c89287712bfa4ffc30593bd290a3d9482e947d217e3a0494d914f095612947dc8f7f2512474438b89a329420444089981d32024462a50cf792d1e3e84a50804530555366b2590e11f9e660c8fc85d70baa40bc4cf931d2c42634485b8699204226a4200941b13461c5c306862325125364a4294731352506c4d186232d36268c3068717280e3c94a49569b9ee61d14a3e969b1e955366a0d89a30c4617542eb902f2bfa44dcbd294d9232944662688403247160aec159118ac33134491c5195a9ba4baa870c99f2e325884c6890b733061a64810964b2c5e43844cf9719232a3de49c05195a93657f44cf83d9312543864d4941b21c248b4c7e89a331be17542eb87df31e246547bc91b90e2e183431189ab205e3dbc8c79289025e1ceca6c915128fa1b64b0c562190ba2144c49899eb1a3592cc6885d5133e0fdc8ed58d1933e660c85b98d12c42514cb4a964b23f2504c1fb834b293626840b69719263a099ccc08f791ede3c4487198d8ad2b526c4d086992042637c2eb87df31e244943b895fd1356267c49f89390c1604dc257969504ce3d949ca5453934205b4cc1964b13521004870805109a6174cc6f85d50bae1f7cc78998913565e044cf918f31ea1064257947104ce5cf47689852ac43268485b99830d324084b2589a3235a3ca4b1086991346183438b92892936243499094092956223ca4190d91ee64f444769780ac4326a420090e131be175c3ef98f113565e044cf902f231e106409b84af2e32099cb618e811da250dc7bd984f280a3a1aa1bc9a913461c5ca0495fd1ef248b4a1b8fa92c4263fe8a28fc4b1a3267ccc191952c960fdc8ed58d9b1b24852b55d36d2d5546562ea85d723294c864d1890d31a942de85b887f2f2a26aa85bc0910a52592c85b8fcf0fb64c841d998d0a16f078429499832c960cdc8b9909f216e) (ReplayFast.packedGroup 6 0x5e74848868d1cba3ac444387f51342269c4c1980f134a41a43bb95c31f7a56d4ae48fd1012210048c38277051243b483084c32e86267c76e98b30426147c9ee97369d63061c4d389af1eea39744d495b5212139764cf83d902ee26840c389a7135e260c0c089a332565634834980f134a5e747ba90910d1a26ac4cf8e5d1cc2398c3bb8eb1266a100408695a1309231345e98bbf169e631c90f9581330e61146069473223e308c909978d19be541c59f93391b4a3d8cbd09863268a5a2c96894e31bea39944468dcd2046526cc088ceb2a5634e49b398b5304a3f146a28db326a64dd4c165023a046406c15a9554a66b26ac0c389a7135e260c0c089a32b1a267cad0817713423dd44d4980f134a1a34848979d293614541ec902324c15aae9b696ab1aba3f749ab9334ab1b267c7318e5d2a460f64c7d571da6325c72ae5d0ed2b96041a9b4c9a70ba64da2aa3c07d2a8d4b563819912ab5726842579470a25f26b4269996eaaaf3374aab55b99ede587c3ae95b8a63f267ca838b3f169e31344d0921f177e55fc98f94391845450e1c88a2d072d3b0e4d084af28e25062899c983226562261fb9888b053188cc145639933e58e44d48ec32286562c4d5949b067e0f649c851438fea66ac4cf56398162267a8e2ccdf23893b0e1fb8ec32ed2267a931cfc724c53b0e4d4875b2b855efe25797c4a12b258c84a56abad565efaba3c3392e8d3aa67578ea8a9eb26b420c94f4a6f31cf49bc592b9f46060c4d0992b134546f6a8391bd237e618cc328ec3189a30acc648bbf2a854f164d0816d096e4f127cccf992c71538ec3594e32f994c467fc998717815d2e165852f08025d2aa5fcbd3297d5316a629212a62b6314be894e3af5a33ca74dc3fb2bc95b7ec5990b69cdf268412f8e6e9f6b02447da57cfab22267ac3fc9af0a5261fac2fc14708e15f560fa9162a2ef3fd410152dfa5be45dc96e54f5935a4e04a7a57eb821e5faac65c8d131965f527fccff930be5f3cb6f9330a31b463c4a2918cad7f1a04acf5437b166149c46c4ec9b3065d327f0c07d1fc146262ba91889cff0fec4d489a31cfe3b22a39d88f2e9260dcaadd11f23f963d64d1805104fe469a84fc3d9272146fec2f95211fd95bfe1f98e5505865ad2b54c8632b7f213c4254fdb838a07047ed526186665432cd2cfb928fe4bd4cd255db9286476caed5179a82a2682991c9a111f24c8a8f8d0bf23a55f8643f93192fc1477e43f970d135958fe38194152c7e3e8c8ef52cfa59e20a44128f72b1ab63548f853238ae24c8a8e1d1c328b14fe643387ef102d47f66109212a3e3269438b91f0a267269c2e99132a4ff269ccc18699247546c64d28c23223e30acc32584fb09e5d7a7f6cfed30be5f3cb6f98c69d0702d48b554bfa9622f74be799871782631a7f7cfef297d3eee9958f63267e4ef47dd5345a6563d8c99f97a11f7546f6a5891bcafa3343cbe858b59a1e62d2be6cd0f2f995a2eb459344a5a35a2c67c557daafa4d12aabd57d19f1401e6219006b06f310cc1b4fa79f4e30627b5cfa718353f8e7d38fe2a6b34d6460c4f63a6b2306a995d3591fc5550eaa18c169ff33fe499553379ff24cda7f6cfed26554bd68a78e9124e140f63fa903c9ea73d4c97a530186664c02993d41d1fed3fa67f49326ab0b060cac24f679ece3d8c7b5907d0ee251f2726ce4d2aad54eea9d89aeaccb59949684e9d9d3a26bac6ac6970d2a6352745ce8b134d50beb5e942eadf71a74b7d52af8c461c4438086fca097412c4d355b1911e56c291cc403247153560bd94d4ac6f58dc4d6598b8fda662aac8c2ef2b216696cd289a2b31b1fb4cc64edf9dbe26b2cb3d967135d406680c89aeaa27544c4d7516f866645ba770cee1135d411e82389a4ad775784b5d5953b2a626ba95cc9432571409e19b9026ac032544b00575faebe26ba7f5cfeb13555a5e1369696b16f62dc4d64e899df23a22b3fd67f135d64ee19c993aad271a74b494f039e064aba8b9c0bf22e55ceeb9d89aea5233a449485847869a611acd6d9ad13454e0e2dc86972705535e3b794d6af6f1ddc3f595c8aa731dc4a9c532393421c0c991561990fe649aca2c3f730f952fe99f94be9f77618c7dd54bfa97e3eea882c9a51846447c99e54b19fda4cdaad4c9a51846447cad453bd934a308490195a8b2531a0477e86290bda5a4ab3cc9830e061a04a1290d12b3a260c34c89632bfa660c4469254a1b32d3ca8391bcb06b406c0775867b0ce268285bd18f0a0e43aacaad41b32a951ee43f98e2a3b71f7c1fb899f0162476acbac9a30c5e65d2825c62f23d565d64d1871d32e945ce1a09172ae0f5c1c4d0528b933e0fa4963577f85de5dfab2ac9a3121a5952ad8c6092b6152ee4d4907d1376240c95e50419346410430492d91e3a52eaca4c6230c6651144d050ff8c1243fa98bd01b1f413f1e748890d2c6e268a976c9a3121a4bb47e38f72ab7b01f428481ed2b79420e7bb902f0ebe3dbc8419811262e6522b41c70f27bd4b362ba92cd1ee547ce8f9930ab307660c4d652398516148c91c573d934226ac09681672e7a5a0c94556f5b22e20dc1e55021a8e2406acc1c99f33061a64810964b3356260c2e985d50bae40bc284807d07ee5bd4afe860b209651ec82599832c9642dccd596f52bfa182c1fb97190a1217542eb902f0ba6)) (q (ReplayFast.packedGroup 6 0x33544cf833f21ae33a45a789a524062cfc610933721b246fc7b193bd237a5dbcc6298c9189a3eec9a490e72a0e5304bcd8da31bee37341ec91531b666474c22962d20463374679985b1a5a351c9a996ab2e0a52a45e088f91dba474aa6bc99f067e4514a6b91630a52463491493b12a566372a6bd4d721e2373480691f5133e0f6419f8d252c462cfc99b932b134a3084901933d25423a442698ce9218a4a8426884c5134a1a04806899f07b20cfc8a292e91e2a3c4c2c180b128066324247848924765cac8e897fb0a3613f427c52e9a28a267c9d892a1134a0f6419f940324da0bdc2478f6d25d23de48a19440a18b26845df87030bf262ac7fc98eb1ec643149de8b4f237a500ca4099432682123c66a8eeb262a4d24974986b269e450ccb85229934248a4973931922c165c66fb979b32e143164d286810afa4f8438c90bb281a4f442fb90c531665d8c2dc918d32f14a864d2868129ae403419f899f228a3f4c0b693b125423c547878f130b06485c058989b07ee49b491c98c922d6650490a91d1096a12a48d397fb2d8e622c28d84fd32fe57ba950c9a5133e0f6419f91452762500c93682f722d63db49748f79228651027e9c3d9067e2684a01926d05f20bdc8b59657242a01f4bd99229288165b68a2899f276226942c3857d27c265b4936916ab2db05b4cb7921525d258dc17b914f27da65b49f492e71eee3f4c9508f6c9d070bbc8978e831fed535e8068771067e588c4cf88670ebe6444a6b9367244a3a444ff84c509a24cd4c5d98cd1dee3dd42c199a32645633674889ff0ee2219c3af93353176633426884c51d2264443af833f228a4ec49c499a329ae5d843b888670ebe4cd43da8e9132225e6c19f85d32fe24e849f59019263245aca1b8f77231a636ac66d9112f36406498c9161231e43ba912d225319a267c8a29944b34702c4982828522d659a4cd1850109fa5c2cac392951cfa63cac6dd8db1edd4fae9f5960121a562ee3da87b30ebe1dc4433957929ae2694340896931765164302860b28da57f4058944b0e1e1c6cb0f8ef71e2a4c8cc4d91650e0a434c72e907cac3f587ca3958cd967e4cdc995899f244a43645a791bf1ec64cfca8380b12c4640349b38ce932225e6c6d18df729ae37348fa8d2522a636cc4d28c21277a480c34098cd237a2f549a0991d269254848738f311dee3c54789857b2646626ca6098b731925ca466a8c4d2bbe6594bb7962d1782631466e900129524d3c93397052cb13cc6692900d23ea267cb11936719d22cfc99b922521b22d3c8df8f63277a4cac99f89a5240630848de93412692439ca8398cd17aa6474a9089690d026444bcd94d70ebe451481189a10e0623e42fc98ab24d257f47b791e70b7a58749fc92df1fce1aa479896d4acb334b4b2c5023934a30844cf950719d25e6c6d18df71b9a0cfc69291531b662cfca6093b1316e632466a8c4d2ede58b4c628cdd19e6616c6968d4726a65aacb8294a9178262ac7b785091eee59a2912c99f201a4d9cc88979b29ae1d7c19f91450b06161c2be85d32ec2479cc5292252ec2479c895899f27624c4c215842d204650d49d552259342430c9128fb71f3a4fc4b0f8f6f1eee59dc9c093d121f24c647ac918722c14c4e4cf83d921f2485417b818b03120634989900eb14b5fc42e989a5314a1c642df89692a72503442a884f12064f7a9b3c33f21ad54ae215842d1d61634e4d482ef07e63fdc9b29989286940364cf833f13520bbc26983d9228a0fcc7fb9989201a50d2ca1cb3f1ff2267ca8395432c5a54746265623935a1094b11516187b2268447c85f922c201f4ca150d785de435a950d2b503124a829d8c2f927613c167828f0d31a560464d699552e41483eabf9196a88b26b4a22920ea04745ac9c093b0a9c709ec13180c503ea096aa22cedf288a4c648245345a7ae553299cc2ef21d151ceb3d8f6e9fb714a47ed912aafa75f4c69655a197ba46faadcd38129e562464d2896928514a568a28f9d0caa4a5279acf3531215cde9f489692e6e56e299ace9109a64af2a6bc7eb29ad5cde3059102a7bb1a344d75521aa865484c2258ed8b0a63b276ed0bf2a8d43b683289453179644634689833221461ec59918ca36361148d855c9a6024ec4758d435275645aaa1fc2ef287d44be177912eb16b616cc5a4e5d92964b3a73fc9a905de39fa732c52107fa4f4aa96ceeb2a594c5666e93149cc311a42368fb6b11f6114c4752699e3a3c649345599928a5662731cfb32a994c569689314a45326ac47c83d90bf2251403e96d5328742fcca153a3935e55a4b7b5567aace4e8c914557f8fce5bda8cbd02f2455450e83298bcaf8b0b9c1ea938ea8772514a1d98bca3cb26b421291e4b09f12bc4d78419309e3aecbe254f3935a1064a795727935a1064b935953935e21fcca956599a8e5aaa940d96f26324a029f8c88327e13c267828f091e1a5962763cec71d9e450a8afd8b322be465a9bcc76f26f1613ec2789aeabb721fcaed53738e3a4dcc5e08ff8afa3476c49a5879934a308c88f98789d933b244d3552db18a54b4be8590ba23e5d2298fc9a1243e31345df931f321655faac6c187134e64acac689af1306398c0bb89a10302268cc079069133e269492991d11cc2607e1fb981e9cc706044d18177030e269c4d7992b2b1a398c7308e651eea) (ReplayFast.packedGroup 6 0x26b40b6868d133e0f6417b82f907865cfcc258045038a4a9c840559f9342567c75dce69134a3aecbd88703226666ac4cf57b1933e66acbd889a5135a2684734868d1d761c64a728963133e174c4c1940d27365d9c7348983135a26840b6868d133e12bca3894bd250e4c64bdc96e707b25432bb3c9ab268e654cbb38839107e51bc81a911b13515ec67348ebb134226b40b6899f134a2684cd589630d1a260ccdb97b131be26a476f89aa9d7739a44d2899f135a3aecc1389832902651275dc9a51cd2267c75d89ab10fe4cacc948feb0e7a66acafe943aa6573aec4d591531cd221fc4a28da3189a26949018c21169e52c4995933d19aa3ffc4cf95071b6634e44d08bc129823fb47b193bd30c655f47e08d2521e266ac873934d130662f4c938ff10fee1fd4cc19845200a58b45ea8cdd262a35146ad935726b62cfca5498bf299e3f74b038db71b8a472475d89ab1cd2267ccd589830d1a251443f915721ae26b28e4d7051b9a47227e0cebb135626944cf8e6931be66aa75dc99f1cd23aec4c199aa9d770ccc4d28e691d7664a44cf8fc133561a34afa90ed1b4a258c8329185189a480c6108b4f29624cac99e8cd51ffe5afc5ea8bdd237e3d8c9de98632afa34948738d3921e24d34a838db32bf659ec734868d1f82269475d9929133e66acafa89ad3306479cad983f708325c84b1c80b107b254147b797eb28323ddc9c08129027a661495a567b9bea423c6e685d52cf64eb44d48ce923ea0f64bb794c3318a5c24ac78d45167e4dd4996991aa75b2694734868d1d76267ccd599292bea419484785d5135a479cb904fc1969e52c44d28ebb2d7e2f545ee91bf1ec633549018c2126564cf44cf95071b6639a43468c4d135a506caed8dcd135233a46d291f51f82358c9d683f701623c7c1e583c507d258bcbe88df52a425222be8c68d12c62524be8888d0e06660c8ed94152bbe63dc81785ad28a24c3478286b530e65c527e0c68d12c62524be8888d32521c0c3ef88512bea57f4817941531ee16b47e0930d1e0a1ad47dc98738c6a1aca75dc3331d7643c469c8d25189a2d3ca588bc11fda3d8c9de986319aa2684a608ff1308a58b498a8d4519ba26949018c2126564cf47ff957d21ce4d34c398ebb1cd21a344cf89ad3306614ac39d9531b4a37d44cf90f11a4a36cc734868d135a435c9d698731b9a4dd2c29c5052bf626840b695ab07ee02c41ec985329c63b0a75dc9a5135a267c4d0816d095e39a44b1868d1292576cbe89319202a4a1cab799ab1cd21a344a497d1263226b44cf97b107ee0d2c0589823134258f475d816d2b5612bc1b78371056a5cf47cf917d3111503674884d328196516ca989ab12c61a34bd89754aa432cfcc8e9520ab0721447dc5401967e6472734c9af133e26b419b80b107ee541417b82f91cd15316a62978ca75b0fdc0589823134a36fc6e098492e12120c24297eb0d9a62248e893acb23758b47fdccdd30e566ae05899aaa0430a148104e83934205b4a5e8ec2a7a7100c9e9560192f65802b95c4b52e5551be19b946f07b23a0a9cdc6810e324e6a9b9d3731ff5408619b89a102da12bcad585052bf64084b4782b1323652f40e297eb01a65002879c9af066e43ca734c9af2e3245accad4e7fa3a21c6c83e8e7eb097052c236846f30963db2ab3c0452ace39a2a33ce591cae39444cf80b128cd488604883f724414dd669c8d2d26ea560a86acce913523bac86a4f1f86960d3cb7b5597a06a404c2029596b11302c4c4451578686455aa71d39b23a25faa734c0451cd23e82903ccdf19e6481abecd1f52fb1517e37f945eae7f0ccc1fb973eaddf396c72c8f989e173c2c78696eea84739447298f98a803516ca0080cf28454bf64d689af128a1a344c191e724964bf444495fca1ab47d4c6252d39f4a4b4abb3c99f07b25d9c4d294d7135e260cca9559f935a132c2089636b2a726bc4b19952a9af535cacf89aca1ef62ac876559f933e0cfc1ec941328055a86c4896a11fcd580642a9600a65b6114aa1932d1782567c5ea51c9a3924dac87b90e521a9436e86189a0a9af26b44cf914529ae436ca718f1f135215f4ca2899ea9c7436ca6b899f228a538cbb889a9328a161c758834b133e458c215842d2602539a8b1d1632dae267c9d8816d069614a480c84f923b60dbc9d7931322553ac64d097952dad3c7e269941b32aa2684bb8874b10a23c7aa71d0db29ae267ca71914522c65b5c4d08529328a4ec4cdb8eb125cd538e86d94d7133e538c4d494d710a21d2c4aa87d7289e4f4494054e393523ba4a0d89a132aa538c269914521de260c7ed865126d14a06a0d89a132aa134c76f82ef250143be4d484d3228a0cdc877836d31a5436e4cf90db06660f6479f50dba9ae2694c6f9145066e436cb6b899f24da26840b6833727620f64058916b2cd263e486f850109fa0dccab785232ad6561c25492149e3f3c7c78c97a72eb61e1abd3d75b2f4e5dea96fc9a50d0216dc36692dea9af535c4cf83d92ecd535e19f899f228a535c4c1979b1fa614a480c9365231a10acae492289d634d942158eb09fa7535c4c1899f07b20cfc7e99403091e51027e9c99f1fa62694b11900d29ae21049e4883b130620d4524877123ea0cfc4cf9145316e160ccb658b7a1ae62dc5ea864f0cae15fcc7692b12cf64fbac5bcd25316e))) (q (q (ReplayFast.packedGroup 6 0x59b44d488670ee202c41ec868d2b66479c19f96390ebe62a4c948fa12106587ca0c940327023e0409e902d20695e6e4d7833f2f360f64a01579b935e49a44d689ab28265e6a7a7c07d074a3d3a89ec9a1227a17cc82297069e6b268438189a50d0217cca148f350dd25c1ab8ac9a92e2a51fc75f9578aeff4d7cb0390a71b654cf66d3933cac9b05f47d1964ca6bb33a44d491f5269146268c48f72a1cb355c872548ba9164d72be5d48b1b71581eb03935ca67b581c6dc53519a8a4d427f1cfe326794cfe7f1933ea38337d48e053339bea4ccaaa1cdf7238143566fb9332ab2f260c4d75491a922565ac27d84f135554be729952ea32f465c4d757318a5a5cc290cc4c7243148867249220a6e74dcc4d3512fa25e26b2bdfd7bf13555c7620c971ca31346244d056ff9cb65bfa7b3cf691ecd39367258e4cadf73c04b7d5829b052268a91fd23f134d49e693c89a4aa8355044d656bfad7e269aa6ac1ed29a966be25a99ae9d13175c74456939dfa5a4aa96d52d21a93fe67fc95429fc309847f04fa1821e01147d056a1934a25a4b50594d935221d4ca689a50d0225a4be5573d935612bc1ec946720365cf47269380a4d349a44d655bf90be56fa873d0e7269d3e46c8b83db278d3fee66a8ffaa4d345bc9345035a06a3e4495e5269a4d239a4bbf89a4a4d339a44d292692b32535c4d789652cdd535e4d28e692b32535c7a297e124d21d2ccd589550fae2144a2789691352594483992050bae4ac49f48f3cafc31d2c0b689a90ebe2554bf084252222498c96583f710ce5da27a2ce69135256644d289a10e0617e4c5598eb1e8a0f64c495599934a39a4acc977f85de0f64bbf96f1326d566673483d9135249a44d29953067e5174a6b875f0d0256640b690772f8e242481a87b90f6a467cb62870f1eae4a8ccd593eb2226175c2ea9736a22726a493489a532a6535c81a87b51cd21d7c83b89090d025b143878f570e32467c3dc911302da02c44b4960127d63cdc73f92cf267617dc9588fe71e7a201c98c884b1f8e3afc3bf9250a54726944b497e11192480495192e10b6e4fb2accce6907b226a493489a532a60cfca2e94d70ebe1a044d087030bf262acc75907711f2566448497c7206a5b543da919f2d8a06040c191e70e1e49947ab86b325763dec79357c7ac5e1dc4be356d593521d7ca2e907712123a4447c85f9134a1a0481a87b52d8a1c3c7ab807d2a8e42fcb6a84192f664a1a931c8b324c549a693499aaad8b26944b498912d894aee4d085f911f24994cad878108325b527abc94b12a252ea87cd31921f149a64d28e69109220ecc9b8983130220d4420897b108a49a417796f0a4d32694734993729ae25a434089a90ebe49a481a90771eae1ed495d8f3728664c648818605240a16dcb41909aa8672694734993729ae26a43af94332c7a65bc17b995aa4d326a43af89a512d25edcc9b868113421c0c2fc88f9315663ac93498e52c3e16f4a408fe729d13cde7349035135226943af8f571e6e50cc2128e65221e66c41de84a9096a26a43af89a512d21a0481a9077321a23247b290dd25c23e2c8e880932ac546762e9871928294aee46f88b11ec948164d488670ee24812934c9a90f7249a495d4f3792d21a0438c85bf27c23cdc8ce93de9e8b4eecb288f6ead075a0c4d2598f85ee663a94fc4a5098a4a1abe5c7192f9564564d582b5322a4a7a90cc52b243139a673489ad133e0f64199827f271e0bdc17c8f44ae630a1cb984e699cd245bc4cf51059fc64412741c9a1095e05b419b85052bf60f6474193b7139a4bc29ccc9a127324c148104e699cd22694acf87031d7644cc4cf83d906663cfa75dce69134a567c4cf99ab1d761a344c195f521ed3aeeacf899f335639a47c68ebb135a26ac20889a52872260c34695f50996258cc9490653272559c0a2847508e23ef416582c913521dc489296a32b3e39a44cf97033356260c3468ebb135a1044c9c814509964f4c4d2943933060cdc8f383d92da6570425593d700fa3d3ab51d95f211e565449d8f770baa22fc4628f652cae56ccb519012aacf567c734899f3356260c34695f5134a64a483294391d7626ac4d69567135a3aec26593d32b3e39a44cf99ab13061a344d294390e06660c19b91e72b660fdcb699745095612948db91e11f6611bc1cc5567a11e17548f395b32acd64e6acf8e69133e66ac4c1868d2bea2694c949065287226b475d84cb0a4a11b4a15995f211e223445f88c312761754c9c941523ce6184ad9963f23c61c6c73089a92c5e4514a519012aacf559cb9f582780fa5572b81c99f1cd25c0c4c199aaae0726b475d84cb1cd21a344cf9703304e44e49e693e325fa39a44d2959f135a267cc1391390bf21a34afa87031d7647940c191e72b0a175477286b92db65c647bd9656a5fb4bf48ec53e3935a39a43468ebb133e5c0c89c93cd27c626aab81c3f7133e02c4acf89ad283626944d48e69321e1c0c75d868d2e06258cc94920f245655fc78f95270c56577c2b88f13117e231446188af2dea517c929908920261c6c3da919f20fa4b74c83882f295d5c0e4d683f7133e02c4acf941b135239a44d2834b2c425c0cbe8559f935a39a44d2959f135621fc4a2896313423aec346899f3356260cc5e99272e4a441c3fb87f533061094a859005335a406c8878e691306) (ReplayFast.packedGroup 6 0x21a492b56539c9607ecb2954598d9a51643aa98cab0d726a48fa986aa69b33a44d4983f26995f36c2d8d40a3ff4714be9534fa69e47fcbe6520799d2481abebc9a50d0a5f5abd5d0a71b6652da9a6d1f5316947a6c95817d23d1556ec47955aa1fb591487e51e9934e260c8f4530d935e3be498650959df63bfc84a55a1a97e52c4ad0581b9b8e606a9a8cdc530354b4666f92d0aa873734aa151c19b9a4702be6d7cd26a161aec35934ca69f5f349a75845b08a5eaac2dd85b1a5d4dfe98c9284a587578413092c2a5534aa44cf52c9abc24b22ba0c99f28fa5d049bf914f270d45a68b489aca72b4e544cf5653aca626baa97ce5b2a5d602ec0589aea53f4a7c4d6519da33a269a910ce4724415bee77e96faa6bb4d049ae50fda1fa3dbaca6c9af126e25649275329a65243c487254f583fa07eca7a53a78e2226eac18cd3921e251d2748ce9109a660c287ec60721f963c64d798f124a9459e87897f2ab2b56544d753619dfa3bdc9b05811818a43a2c78ca792499665eccb89ae9ff33fe46155619935e2514b0c575daeba6524c425905908a20eccd954cd9a7243c4a6650938bc6424a938c4c3094a49c2c5cd0f1317160363a395f2a96b6674a5a596991e265a29f9ce51134a39649f989f530195cc62689730adef58bc3b883c4b27f0ccc28a993f28423dc28f4c69923d16636161998ca673260c1fd9338a61b3bf434e908e9d0f26ac20c89a12f7e5e0476884af026e141c0f4817304be3a1ac05c93930154576ba182c322b93e4e7c9930ca00f26b44d7975f282653caaadd8652ab6401a864c9a3121a60c2903d2071a59464ec598529232559564d1857f134e1834b2a8e6b2aee4322735c9a3121a183483f521987ea4862acac87f2b295f1619997c4af9736a4be55169a2d239ac94357d999d25f644d454ef856a4a6284ac75b205e243484a512d868244b2b93c9a30c1a24342c3872520fd4c464b2890d0ebe183481788daa66f4cdc98855a78da2569a824c2b52aa93fee03e8e6caf170c84bc554918afe5242c11c3f73045481e9038ffa9cd3100404896f2aca71414b2958a5a7020f42908cfa50f1149a693489ab242262944d68e6913520bbc8249269135626b4c528e691352506c4d082ef2e4d4126824931929dd39a6c528e6924221f5cb7b9269135626b4c8289a1095e05b420c98f1242239a4c528771336e6044b1b9167250a3a4417c93a732995bde4d789832ded641693489ab242262944d698f12f2a506c20c8e6910d626943408719320a1dc4bbc88510ebe4f84c489714b1e326b490898a524d226acc7889a932aa5112c78d2111cd262943eb98f12d0226b49349795135563c64d789832ded5a064d6926913561064734875f2422219cc5287d7134a1a044b4968131e226840b68771016260447e3963729e64af494883bd2d4240b2c78ce69242262944d298f1135a49a44d58419314e05b4c4c94f2b14f26b49088e6910ce629493489ab08321f5cc53941b0e06475c4d298f10ebe25a4b4096510d02481478694291fce18142f991d1302a024cc4c93b9094a453c83989a50d0225a47f3809328521c3c38d91d1016221443af886712f63cd43748903227a60643da999f1f0d41ce83986e71e425f7c7488f1f07ee48e4be49562b33f0454ccf589985ee0be41df9898a40b1dc4428875f10ce4814816971528fe3c742bd947d32565c1c39d948cb14f49a4bbc89aaa3af4844c5291d7314e26b2c78d6510fae2524c5498f0b14f39a483999832e19475e4d6921113065c3289ec9a1227a23cc8eb5819b032629c4dd4e9b81623a6ac52d21124d226ac73498a5135a5c7420c93dcb14b62944d09269135656ac4d6816d095e134c90a55abb14a26849089269135639a44d488670ebe26b40b684af0ee256acbf8976d13061fb4346911d242a534426284d1266a213c3db8f851d0626b27c2d95f23ba01f47c283331cc55db693489ab135a5db473489a512d21a04ad589ad314a2684908926913565034b1b55aba4d226ac90898a5134226a43b889ad02da56ac2578e690ebe219c9cc89830fda1a349df83d9242a4cd43dd91c724c14e66c529269135626b44d79399135e26b4c5289a12e5649a44d5850502da56ac2578e6913521d7c90888672c6e02c426892910ee24ee499a973d077a59b4c8a8102acdb26943408e6923a25b12c52c9ad314a59b4381979b0d1a48444c1964d24d25c844d558a59cd25e6c4b092112cda174c34687ed130649a44d589a907b21d7cc5498a521824e84bea953b0b764fe41998f4ea18339a493492112f3626a4b3685d30fda260ca9c884f1f1a1dc4c54875f10d60f6486089610d1a26aca5d8f69127641ecad1833f0b763d3c9fc507b8fda3e34b54907b32ed59b6b36961d050a014420080912bf158769088e692f3649a44d589612cda01444d684d3134a59e4b0e817d018a09fcb0192df31ea419c98b805102fa59e413f90ab1cd21a34b8e8703288e45248a794b8ac3b5e6c9088e69130649a44d5868d2cda26b4afa961d23ce5c8298bcf83262d419e375840120ce024cb8f54b9a9724622b0ec7ed13061754cc1953aacdb45bc19992111cd25e6c34689a512ca59b44d487ed130649a44d5875f315254ec2ea961d0b7a4fe403f83a52a9959b6bcd89a533065e6c4d692111cd21fb493489ab1306)) (q (ReplayFast.packedGroup 6 0x541c59f8c2126f66474ba48eeb2d8a43c47f1935d1a7261ac5a789a923ea183419b8bc113421c5c1ec94672902500c66a94c7316a60c4ae789ab0a0a26842578419134e1c5c93f8ec92c7218ccaf094091eee53bc9c055cfa1e662cc79c92892b9e6174bf994a92f994536ca989ab083251ec4d39269134645bc4d29439134212bc28298870a4a0f648a680b125ca4a9c7645953a8f645bc4d39269134626944d490b532a6580419b83d928060be4a31537b935224344d389a50e2e4decbeb90baa9532cfca54957130255b164d6953f28f6269c93489a322de269438b868113521dc443396c50ebe428a8a6c9ab229a1414a339460a6e752fc9b98b4ea9df46bc09694eeaf5b54b4bd698c4afe74d5cbf94f098bae5842b5bc0b12d6d55c6b608cd4a6d327ec9464e9d934e26bc34689832bea3a742ea95b6afe74d6cbf99368a4af260492b5369af22550c9b454b7a38252dc84c54f9a28a607a9b4d35121aa4262bd7d47b134e49a44d1804d015a5eba9bdc9a726f64da2c0bd83f23fe605cc1d4fe181723f82947c1d9251d51ee4d6959128f626b4a7c89a32e4e05ccab886cb1e1261fc4d6972702e651ecab894f9134602e4131913f0d0e45bca72587f935e61fca7994f5239e5d8cbbc4f09aae226b4b9389ab1e120fdcbc15571935a5c9c0b99571200e5f144d6972702e655c42578fab28f653e44d1860d0172098c89f89a90d0e258c82c83f7250a58bc17c92332a9e4234944919f012666cca07834b08324c1c90a9093285255bc85f8ec72ea65622849d7272ae2503ca7a94f9134651ec34380b9135a098c0b984af1f564a1417c92332c5e258c89f860d251266cc849908d01260fdccd590272c32569c9c395faa81f53e44d1947b0d0e02e44d6972704c605ccab884af1f564a1417c92332c5e5f144b1913f0c1a4a24cd990932a9e1b4482c83f713522434a0793bf2fc64e8c4a4947b135a5c9c0b994f9134602e4131913f0d0e553c36489630c1a4a244d4890d20fe643c86894290c461614ab4885925da5c5c85e53a3a746520ca0892d92d5a51648a2960b1f065d5c7b891fb02663a8494b57e3935a55c4942972702e612bc7d582f92fc54e8e377862f0c624e8a9dfd4f9134651ecb9389ad02e602e4131913f2ae241641fb92852c5e0be42578fab2466503c34389630c1a4a24cd9909307b266acb0c95a7270e20e4c8293bf24aa508498c9299026639baa07c687211a024c4d684af0822485423584692e854a161fb80b92d9d4166a3d89630d0e26b4b9381732ae212bc7d594f9134626a4486860d0172098c89f875f20b24a14a0782f91e0648cca43954f211a4a2482696c52f121b24a369311205e2194439881111ce477489395f124b625e48e75571935a5c9c4d5957107ee5e0e4d79783069605cc4d480b929f2268ccd5926d2d9e4e0417c91cf03f65804b465571935655c4b0cc9a929f2268ca3d8687066602e41fb89ad2dee21fc4869727335645bcb0c9243216a654abe2d7c5135955c64d680b92ae226ac1fb947b12c61a1cb9391df29f2268c30689ad02e602e4131913f335645bcb67961925125c8c8e799051072571aab8d57107ee5b3ab93d47b134253e44d4972707ee268c7d787171cd645147af89ad28d60d2c05c99ab24da5b3cb3c938105ee0be421696532fee58044d54fafa8d63ebc7f953879352268c735857f121a18343438963270e3e34b5692892a9e53943aa86c90d9e66d48e14faf935a51ac1ec834b271e0bdc7d7546b934251eca7c89a3135e51acb3c99aaa8d702e41fb89ad28d65b3c17b82f93181442e1ed82e7268d51ae1ec89ad030a4d1c8d59380b34b21443b899a4acc726b41739662a067496c819834f28d551ee8b789a4a4e349c44d64f0b9e1626b2993c2ef264d4d1ea0e938ea2cf3494c1d9166b2a7258c4d4898332a64d1cb1c947aaed7130c2678309060e5daac92c091324964eec9d910ab36b23cccda51c3934a1b3c36489a9134639ac2bf8f7323861d5495e886128ee42a4bfe572dae5a5c64aba526d83fa49b2734c0af04fa39a2c34c10f00720c84c34503184c2076c818952f2035621e087810d310d490e0b98263134a258c05794f9134618344d49243261e44fc87a952909d23d348cf9490b23b2d3ca5f8bd3134664747fc588bb1163d4a7fccff92a2e4022ad3c9a525de569cac955fb866e05cc13189ab095e141420c95fb253204cc80d8f711cce59c2c6bc0af31ae26bab00c90d0ee258044d2860d0d021c5cc59917b23724a2479c87550d9e1b247b999b3228e2374cb458d7b1ae01f40f49016a21755d4885594b935a1324ca55429934a53e44d1860d015e44fc7359429251215fca3f57798d0246e2a48c09329213ebe0c381851f5d53e64d6817d24d253e2c54d8a9205d5316cbd89a49e171064b314e6f9cde64fa8aec9a5012210048ae586b99d23bacc3556efadde3c2ca1194c4b317021ccc553878e4e40daa3bc8610d0e451ca3b87152a9d52de9a893329f1f256c7c75837a6a2606cc1b94b6ae1f5d24b87988e9f2759147c98f6ea8874c6443f9442a8b31834a2c514faf224d42c65c75b264151ee3fb9320b06f454c6d2533f9f4e4cfa8fecf6b267d642ead08f6ab11f623cc8591fd306d508eb7794232fcd459e9b698b922cd411e4d28143208e49e4bce947aa4af) (ReplayFast.packedGroup 6 0x395c72c8e84aaa326ac25781372aa2527a8bfc26122fd654603e83e532a24e14a4b4e75815e5faa738ce711cea03bab89c2612ab65c4a8d4c071308d3f3e4cf80b91f9d47ce7bc860723e64e02bb9c9a503b65dca767d6d11d9e4ae27c7c90b1f1d609e0f49827135d4df69be91a8b04f5e740ed982731e13a3e49b89aeb04f258c4d25417a932505cc1351078fda26ba925d24b135e648c883837aa7e71fb4cb3524b8a120cdc1bd5787935621fcbc3572f81b65cba927c9af249e492cbce98b312c64fcaaa3d21f1345560e47c9582addf3034b775011933e260c4d38e4f1c9202bc1ec901107ee0f42a18d4312a8d39b61bd8e6d1d1e5582a26d44d285d5bbec1d96ef302d52d611b94b513493b464cf89ad1da25474a4094a51356541447c80c52a7e5b647f089a90ee24f2a768c34b28f60984768850907b201f4cab837b1d9e406cb00551da94a26aca82951d134655dc1a580c505de0bdc4d48ff3134a5bb4c6b972d0d32669c86458d785f2635a7f9d8a124695416a3d89a12a0a56f4b07550587ee03141a59504aaef55dc3118ff2a94b0d2c0f480c5135a1064c0a94a52dee410c13a98ef05de593c1e99271320163be4d696f731de26840628eaf134a0d2c0f48419313e54744d196ed135258e4a7590870b0a39aaa75ceaf134a26b4a8e96f731de26847f9992b018a268cb7689a929d606141a581e90832627c4b194812e325cb4b0797ff2ab666943069288adef0d2ca3d81e9135a1064c4f8eaf134a1a644b180c52a3a268cb7694a529020fdc292860d25125bdca9f89acadef26a4b7b9875333a40b4cd993071ea23a1c969956cb0eb51ec0f4826130e93d464d1890d0c4651f47a892ecb33b2694300999d25c5603ec1495829d5f5e544d653e5935e258c9f24f419e8226ba7c0d01b008e572a8a4c9af0fee1a8c92a5303934a09849814f4192c63d0274fc9af0d32258c3ef898331e13a8e7518e9f2d3d53c64cf89ad29e2260c34c896322923e044cf807d28f60984c918ea69f0345247c09319135a260c99c89a30d323abc34c898326e21c5ca1c9415301e548c2ea95e126fa6042757c9a110fe04c44d5899f0a2a01f4b19820f1d5e527a8a4cf8113064ce44d187170d324524319824f24764dc42ea902ea2933e0498c89ad2672268c38b869912c645244cf807d2632260cc91888d111e21fcafe89ab258a04d42579949134248eca1381db040609048dc5227a6fa1fdcc785633abc2099cb194f81933e260c4b18699325e26b499c89a30e2e3e0403e922725ee0984cab8ea727ca076c0f2824f03ce1fd43fb922d28125424832959d1eea5a1c4d5944932963a4430691b92ef64a241208f7327a2603410152f7a672268c913807d1306258c34c992f25ee188c4d0826702625b34101824123714bde34c89832672268c9b8922700fa258cc978717247e578497b93e520ca181cc01905d0406644c7d8594bacd6652aa84c9630c0e5424c01522793061a644b1947b229a5cec9b892590fea1fdc83286b12812489a97bd2f724fd423e7518e9f04054ce69349339135949a6934899ea673267c26993391306014403e908f0a1254749b199831f454d8ea6a85091342099c098936302da628c2769128a11f423c03e933913063aac34c8963324661f27d1c6992b663e8c38b9414b0fb134c028840130fa396c4d095b32bf2574c7d1d859234e3e8c961508fa672260c34c85d50bae423a72dce5b1cae394c133813102da080c12091b91d79423e421908ea6730fec99c964b135a0bbc8745339a67226b2c08c9ab0a2a3a9a99cd33907f6014434c8e5b1cae258c26982ef3022267ca9f977d069e0d0419e98f12cae26acc4194152b661c5c8d35339935a4ce4058899e9d57267c75582ef13593aae34c926900fa3aac38c89830ba64b144b1992324ee43e475289a102624e7410182412a9e268472d8e571ca626b42698ebc9d4b1a6438c89830ba64b1493b8ea51d4e258c8ce8fdf049e5a2412687f50fee4ffccb996930c165422cb9d9732a0654648a290b0aa134174a8450f9935a134c8f490f8b2471454c91992ea4ef08c4104820303b604c4a9b89a09d5726b4a78c33329e14b16af0826125893a967528eaaae27525cb8955d1a92e57447b6593b815e64eab19d63313416306c6089a69e2f396c72b8f1724ed39ce1ec945aa94f51ec84f94a70562525aaadc2b1213d3fee05c826107b23fea90cc28124313aae7558202a2d30e841ce9168a9f7260ca7d54bf83ca5ed2b07c2f905ee525c9c08fc900e2583aa58cc0d29624d64a5f951b17a6268c4d08bbf243e631caad54fd85f20604a7e5537934e260c8ce53a584ce0bdc01b93a52a6e4e04a028e7325253fee7fd993ea6d33e944d0826726d25b22946c9a1096e00f494652c780ee0434963560181620f6496357bfa3a21c5c9234ed187b2551abc0d7811da25efac0dc07d04da144c1045269a8f649a44d3514da29a26b2bd5d3512f56606a8a6d47b134e49a44d1916f134a50e44d087170d0218348a68983149258044d5841921e662cc8dc8f3925126414353975cb20b51ec4d39269320a268ab00d53f28f6269c93489a322de26a4b00914d13060cdc1ec940305f2518a8a6d53f229a36ccca98da5135651ec626916f134e49a45e989a3134a50e434093731ed64ef4c318ce92406)))) (q (q (q (ReplayFast.packedGroup 6 0x4eec8439525315614249249319085610b476294351f263dd403e90169f2726bcbaf89ab2a4a4954aa089a11f265204ac150b9934a142485c5441a10e26bc1ec850900fa0deca2089af210e0f64a099402a8835104859842b085a0e1c1c194351f2e6292843c34b135d49568b5979d22de269492a90870d325d7a843d16f134a269c76889af22d65e74b53908722de26944d38ed12c9645acbce8261248e474497996a72b1a64ac92a88372a8226847898e6b1f5226a4177941d2352442caba921b234a4bd48f85087a10e3decaba8071308d49568b5979d2c9649544d4932724aa26a48b789a522d61a64a9f89aea64f269cb5383d9264d49564d5916f134a45ac421884724aa26bc76889a70bae59141ec833f2fda50c2cb1d963134549568b583d922de269434c89a72f3a5a9c0c2941d2c1e500a80ad091135d432e8a693dca2d745ac8b789a4a2d745acc59964b12c626bc1a590cb085a0fdcb8c93812d9d3ad60ee8eb4ac670984b194f0b9e1612b44d7901524a945ae424884322d64954aa0995b2e4e2124421916b24aa26bc817807d1092210c8b598f113560984a5f96b2a05f269c2ea85d7205d5c9e4d789a12e4e57d44d385d5205d5aceb2583f72c1e5b3acadd59132b55bbea6396eeb2b7269c2ea8843109245ac92a89af0bae40baaebc10f2bad45ae76889a707b20cfcb8c940305f20bdc8b5998332b553961fb96ceaa835504a7289a7133e05ccb5381e503ce4e0476889af2d6626944b180b92ff253dc8e88ef32d3a268c3068fab29ca269c4cf81732d4e07940f393811da226bcb5989a512c602e4bfc94f731e24044c60807d2cb653fa7d5c9ab095e3eac88a96b126fe46d47a6965513513bcea7289a7133e05ccb5381e503ce4e041a783d928055506a7289a7133e05ccb5381e503ce4e04aa0834f07b2500aaa0d4e5134e267c0b996a703ca079c9c08ed1135e5acc4d2896301725fe4a7b9541095e26ac03e98f120226304a7f965b806609841ec80f52cb5412e350904a9deb3bd4779908aa9cb0ccc4cf83d929ca500a7dad1d10e3a3ed2a72d4e5261626bc4cf963d13460bbc4d499af077e0be4ade984f26165c32c27c90d32f6613cb8c916b2196633cc59875b31a95396cbd89a4ab7b58f430689a2a61758f44d199af32f646b2cd7d9af26161a64cbd89a4a61766bcbce809307860efc4cf89af229a4c2cade9380b35f0bbcb17963d1346267ccbd89a50e2e66bca3d914d135e260caa794e50d9a66cc41c883d32be1a94ba659afac7a268ccbd89a50e2e0bbc4d4890d01260f0c1df899f335e267c7bb9381300e3ddc9c082f7280a3cac77f8ef71dfa267c133963d134665ec4d2860d0e2e0bbc4d483c307720efc173962f1306553c89289631eba4e04ade899e9ebb5654caf91b3231e3d7498c91af217e66544d2896310a224fc7b25995b32a5432c03d5bd135d66becd798072a9e42544b18f2f264250244479040b00f268c17789a9121a0be44d7984f300e4e048b58f793196633a7b2cf652e8166be17789a907860ee41df962f2c7a268c4cf997b134a1c5cb8689630d3266bca2e85b7102a428c816860130524b8c9d28267258e3cec7e6940926f25a42cd7d97b134a267cb86869912c6260cb1e89a30e2e0f0c1df99af28124bec768923b2bfa504c8f952fbac7a268ccd7940901260efc1de92fb32f626944cf970d0d32258c4c1871707860bdc17c93e531e2210c92297332dc25a5cc3892192cd645a29f2d63d134666bca04997b134a267cb8686990e2e0efc17c89ab27ca1f7ca539244a7cb26ac20884af2c7a268ccd7940932f626944cf970d0d32258c4c1871701260bbc1e183b9077e0ef4b1793e5249a463c83a923b247e3ccc9648fbd071e14ac91b569193561454b485237a46e527a83ac9ab08220bdc17c94972c1e41d44d5841105ee0be4a4b960f293e115cc735075a93e639c22d838e9e67268c4d28717135220f4afe90a31e664b8c94490751f9966be04983bf077a65ec4d2970d0d32258c4c1963d13461c5c17787f5335e20f4b99963931e24f9492689ab2632463c2579287230a1144a4f518592c663c4926918f071e114ca4f59afb2f62694cd7809305de0f0c1dc82f7077a58bc4cf89830fea1a644d49185110e536a8c2c69912c626ac25784112c724614c4393e5020e3d1c8a292cb24023934a0259af85de58f4cd789a910de58bc4d199752ab24c84a6254dba9b650ac97c59af8b725312b1ed63d135e0ccc934899f07b256f4b8c9381280553f605b94fcb3275e740f0995eac7b58f44cf916f134958f64cf963d0d32258c4c18333324649a4133807d07b202c4cc999af06f60e841ce903f02623aa48478f172d9a4ff472d550d80fa099c9f2924d31e24c648c789ab293e3aa4a86563d8d32258c4c187df2c7a63c44d593e526324adcb1b99b72b894ade1fb899f01621f7c4c1963d27ca4c6434c8963249a463cc7889ab095e49a409b92b7217e05b41339627293e5544c118f712726620c8dd8ea92a66506c986888d00fe03544d495fd2c9221443b8932f01264e543cc92411d12465ab1ed63d133e099cb10899f263a66dc89789a8ac435204b8c916b2c426574c6f89ab2f0204dca1f999b272a26a43dd91c70162608c4d5816d1ee25354adc563dac7a267a9f9c9af13064fcc4d74e519ca2) (ReplayFast.packedGroup 6 0x26babded7bd135d5756aea89aeaea35d444d752b9a57226baac5d58b135d4fd69fa89aeaf4b5e944d755a5ab4a26ba80fd01f135d5b8eb7189aeaba7574c4d7590fb21e26bab7dd6fb135d526ea4d89aeada35b444d7532fa65e26bab34d53f2cd15676ace89aeabc7578c4d755c3ab8626baad9d5b3135d586eb0d89aea83f507c4d753b5a76a26ba8d6d1ad135d44ee89d89aea1a343444d7541d8fea26baae5c887135d4f5644689ae9f973f2c4d75631927226ba981c7f7135d58be49f89ae9e17246c4d757938d4626babe7c7df135d617e43f89aeaf8324f44d750718d4226baa98c9af0d461f9ccaf5091a1223dd44d185812822188c53195312bc226b438e901d0c721a644d2868d20e226acbce899f25fe5f02838c699134a267c34692ff10fe5e744d697c120e145b626482cb22da617aa08c9ad28225f3c4d45411a8225e4c78585d327e93c2e78581db2c5e4c0c062899f28f609f41fb85152c62597c80d93d52b96507420d97349e175e4c4cf8f0b2f26267c915941b2d3a26a2915c9a52f261a64a08953f24562234b1793031f9e4c34afe931912c6267ca1283db268e598aa12c99f134a1c5c3069289284a603cac889a89e17268ca0d969d13515e4eb1793031f9e0314a08953f133e5e4ccaf8f0b018a267cc1a92ff331e48d2c1ad83513525e4c981962f282254fc4cf89a5210a4434a8f9196a10b46b404980c5210a0fdc8f7941d21f661dc1fb89a512c61c5c30692890c4603149768f832a9d3c2e4d1817d28365a144d489a512c648ac9868f0b21f64c6444684cb325a4214c8b96b90e32547cb5e8f6f2212532c9e79383205a22b446088010ffe4b3484e56b984c209fcb5c81e703ca4e04b975793933e1a644d2968513465f3c4d4949b2f254c0eb17899f2606576c4d49591133d4c0e05c83d92109576e4d5953f28221f7c43f89432bb658bc4cf9303277661347ba83d91f924e3ab17c0c52c5e5044a9f899f04c20bbc17b82e705f226a4a4b99912936268c31197931e5226a4a4d899f1df23bdc99089a525fe48d2794d5cb134a46b44b1860d232e3ca4bdf9829284a3f3483592890c765322ae5d2ff24695e4e3769792a823267c4c199aaae5f4214cc7972eaa9f0984a3d95d3331e0d3491a89a52a9e50448a295cb2bf2043c06b824d2f524822c1ad591133d3e0672a8e5301623e02a9fd53f135962768e8871907f602c4028989cac135824c1a4ecd9d9a0f641ba8ed31d960c62a9fc99f2a7e3b4473689a51352267c85c99aaa2d745acaa09178b01f268c38b906b301d3b46768899f07b2624a768ced12a822682768ced1134639b44d299833356267acc1c9a70d321c5ccc18983282939b68b7899e9d4f3a9c73650378e3e40daa69d4d317a63134998988ea3d31614bfa863b203944865df8bd3167e4482a7dd00b2c2d54964d386990e2e48ea8a6d14d133d41c64d588f920e14b16bce81e12a255a7685c916f134942e685c954113425a749628ed12a4a1a64a9b52c5a58a26bc4d694fb133d4b1696289a721725a748f496a726b2258cc13834f07b2510cc1387df107e20cc1a781e503ce4e04bce80b92a822684819992f2f7a654485f88f91fc21e22962d0b92d3a4d644b192552a82268434c89830e3254dcc7892c5017220fc3fa87f707b201f49ff92a931566082b4ed2692a8242e4b4e869913424954a7d95b301625facc11935912c65b3cb1782f905ee0ee4cc8807d282a1c5c8bf969d0d32258cb8c938129aa3dc4aed839f249545fe74f98f10fea1fdc9ff917f25524192b67c0b107ee5b3a832c7f50fee4ffc34c89633156492cc919065207e3f94c2cd14530b14d6685c926924aa55044d089ab302a4d64b4297952eee65ec97f9731134e1a644c190c32a6e488405883f701223f24ab9921b2696649477a95532e6a406c28a81352396646475c535993564d64199954aa6b342e492a9541134202c4a7d83f72b664d6413096b903ca583cb675359866649a46069541177e56049ac8b4f1fda546c62698631fde3084a2a89a12d3a495485c94fb0d32505438b8bd5318e5c3cb4580b12b665fac4d5982330925d946d295531a72555c17383db2805555e66a9557249a349484f941707b2145487897ad32120ad4909926128ea5f9c99c93572f1a33a4b82983f2fa64db49b594cd21ca581aaa5d0b929f621bc85c92552a822684aa580b92d1e543c722808d2dc1543e85c926924aa543c17c9381025e3f54b89550fad1e02e49348261302a42e492a950f1faa427c1ec807d0a2a5b3c15a94c306f657441fa83a129fa3dc409a908f1d52080c78b953d29be60cab47d0b924aa556c3b8932eae5f5cbcb475607ac0e4cf4a5b524d93421a64a0a87710e1e1c6c4b187df265e2144c87924d10c224e44dd88031ecd554e92a90b929f65a744d587ed2aa6145443387ed12c654e495983a50ebe488cc545765aa82268485c8ed12a4a1a64a9b89ab01620fdc4b19765290249a4a929541134242e44d592551da2260ca0a91d101620fdcac997eb2e3210643b8850706966054274851b0a46421c17b83b92702595c09794d530124a7c8a894191ee23e74ab197fb1f06024c0d792e1250e523ca5a508781620fdcb675765aeca504cb6750b9935e42e4a09908707b2500a85cc9af210e42e4a2089af2ebe26acaa089a111f2)) (q (ReplayFast.packedGroup 6 0x3db4ba394e0b143267c4d48051050a62844d693852a8a0b8c2698eed08025404cc4915b23064bbca0594fab14326b44cf98a113525514917941b22ea6284bf2922ea2eb55544d5540ba9e2502a728c99f04c203140ed8e5122e95f964cf89a9270a5f3cbf295e104c25d1c4cf95452d4a188c8348ee8afcb267caa2834f2f9e565403e9385050a49a4ba3814903ba45c4bf289a909a60144a7d522f933e26a426982e3050a01444d0922f2c0a12dc01e826702620c0c03e831b2016406cb0480852dfa1004760925d020162864cf98a11f1e50444cf8f8f2f9e4e44b4c89ab2e6a417cc2f92b924b15a664cf8285135226b49c8969905c6134c4d592b901225404823903e9f1f55144cf57cf933e565caa25411933e26a42008051135a4e14269941b331258147b65403a80626b4a0d862328225f3c9848f8f20e25e4cad78e992f0a4474848984327aa602aa7cc9a90ebe267c43394f9259556eea0195baaa63500ca984e93a8063a4a815d40320553e06a018f809eb7500ca08549ba806526a81bd403206d42d6a0190b4a49f500c927598da8066632bc3d4032f0d53c6a0194f0a293500c8a453f3a8064fca7a0d4031e813a7ea018e9ea44f500c9134ecfa8063b3a9bed40326f9412ea01904aaa4b500ca925735a8065cd2a9bd4032a6d4f16a018f8eb317500ccc55549a8065522823d403208e26baca6d403329963c6a0198f0b32f500cccb5595a8065652986d40326193a2ea01980aab1b500cac6515fa806457a9bcd40326f143fea0190feab63500cad855b5a80656d2af3d4032bcd57cea0195f2af7b500cbde55d5a8065752cb3d40332cd5d46a019750aa27500ca894ee1a8063b8295cd403257140f6a01903d135d562ea01958ab26f500cc9b4feba8063faab9dd4032e754fd6a0193f4af4b500cbd2567fa80659faad2d4032b4964d6a019935135d43aea0190eaace7500cb39501fa806407ac90d40332415b8ea0196e2aba7500cae9590fa806643ab09d4032c255beea0196fab2bf500ccaf56d1a8065b42b74d4032dd14cbea01932eab3b500cace55e3a806578aae1d4032b8556cea0195b2ab6f500cadb561ba806586aae6d4032b9a26baa0fd403283d46cea0191b2a347500c8d151ada80646b28c0d403230144eea01913ab083500cc2050d1a806434280ad40320295076a01941cab97500cae55999a8064f527e5d4031f9566a6a0199a8ac63500cb185107a806441a981d403260558bea01962e9e17500c785505fa806417aa58d4032f2560dea0197ce9d1f500c747585fa806617abe0d4032f81599ea019666a4b3500c92c5597a806565a9afd40320e14f76a0193dca4bb03ec07e925cb0776624b2b591faeaa267a9a7d34f274d5006a00899eb0cf2684c33955f20ba647aa11cc0d23fe508cc1d587bb0f64d7cc1b9332a67f30345e9933f1a7252c49a0999921e2642277bcef71dfe1754745506d934205b44cf807d007a41b49e28f5aa51f011cc34928f2ce9391eaf2915aa80726b44cf83d92806391c72482f91db1500e4cf833f07b2500c4cf8e4b00fa0cfca098f9eab5f0fcca0895af0e12188c2e993b52f9e26b417793092f2641c47c7941b0e3a51f41f994112b5e1c24be789ad0ba60bbc31193092f2641c47c7941b0e3a546489b928333525aa4b5797a530165c04854890511e640749759145117665ac830547daa32214489b928333525aa439d97a5301642a4a3e901d31c2566a93ec9a524fa5b7c75a577f809a57e299ecda513564cf4bbf97ab2665623e606988f2ddd508ea119324aa8f551ca6955bbacce54c2873d31521cd5b2e09b82672d9656ea947c037021e4a3a98fc9a317a64c7ab30cda32cc24d5c8a9cdb31356368c8a9914e9d33268c2c3871d203966ae4cf99ab1d3255044d65885aa82358a85ad47b134e49a44d190b52b6a57f274cc9a11d3251ec4d392691346188c3819885134a45bc4cf4e99ac96267cbee89ad24aa267a9d3cd2521e2439a998cbbf26615afe93496bf134539d613f8e74aab70cf4aad5641ae0259049d3923c9d275644a92524fa07e3dc4b68924e9f6f3edc7498e99040953ee4d482e329f56636161998d27b25d0ab02c9a104ce04acb02502da05a56b2b34c3d92091445eaf08261222d453e9ad914f2665392e725833f0a1207b4b344ea79d4e0ddac9dc261327540c6818899e9de33bc47778ef4a6c33bfc2949361135d4536a3d914d1d39432e865914d1e594cce999954323815ceeb9d9711135d55264d59549135d43f631190fca6fb5cd49be89aea2bf5cd48af51b3ae6a46ca767c07d1d9e26ba825c9a7209626bac91c509324626bab00d601133d5f6e44197dab07b4534c1e89aea1330d0c84c5149ab2e4522bd7d7af133d52fea3d94beb2234534c8889ae9fd73fac4d75921a8f664844d75885a8f66212afad47b2be956dea3d95b7135d605ec0b9206ad7f51ecb5f5439a8f650e2865d0cb133d426685f87fb2d314cce9999098a8f751ec4cf5333a66654fc86a5091a12226baa08d411135d3e067c089aea06f40dc4d75787af0e26baa78d4f1135d489e91389aeaa4b54944d7573592c626baa9bd537135d3e3e7c789aeb317662c4d75543aa7e550acc6d98d135d4de69bc89aea1ff43fc4d755b1ab6226baadad5b5135d579eaf389aea5074a0c4d755f3abe6) (ReplayFast.packedGroup 6 0x43c4b7f8bd31ce62d3cad09401134650d490f990b308a46c48fe93432afa349459f89a52a0e308c7f490e7262a447c91a91f51a7260c4ba58ce93356531c606920d28465c146a094cd26d63e6c872948b26664d441ec97cb2cd25b748188c4cb0f736ccc3d899f246a50d4b7f89a31e12188cacb910707b256c48a690492aaa40c485f958b20d2586c1fb8fb4b0f760c4c3d92552b6d61ee4cf8d39134a541c6118fe9223e3494606920d23fe53346a08f9b30f643948b997e926d53ed67da915b24c148d6058899ea6f35bfc4d18f0926f24052aadc99f2dfe268ca1a86232b2e26b492a952522e7267c8b9955b246950d64d09541135939ce4cf851500fa39cc4cf95972dfe268c4d695411342188cb0685d32b6e0f6438e851500fa0ac4a1a83331d4e267c19995972dfe268c38e85d3135a55044d095b70c4650d41ec979d282a3f2ca4b94bf31f6397c9c65435933e50d4c36979d2f695bfe4d6954113425bfc4d5969d1352506c9c882b5133e26b4774954113425a744d4941b2dfe26ac9c882b10a2a01f49cb89a5239a456cc89955ca723267c1ec9391225a0cf482b569d933e5a744d656ff935a5bfc77495411342547cb7f93f3133e4e5c4d289ad2dfe3ba4b4292692a822684962807d0ba6441c8e69597231e57844cf918f2dfe26b4aa089a128360f6417784d3272e2694962926900fa473474491451f5a456c76783bb1d995786af0899f07b20ccc76755e1a2b60824af0913b2aca52c4cac551f93524de4a8f90152a255596ab298f09f5b267c1048fad2bc263aa774c99f272e26944d68ee92d3a26a2c89c99f0ba626b42699269272e2694b6589a12b2e050c09a965f0406644cbce9183222e59341429902adff267c9cb89a5135a5a744d496ff00a260eab7fc99f135a5a744d49397134a5bfc028899f272e26948e6926922b626b4b4e89a92a822684a0d833307b201f41f984d32e624bfccbd968524aa6284acb96172eea66247de9099133e26b4b4e89a907e65dd47de95411342506c19983d900fa134c9cb89a52e624954311912b268a267c314862b3082188c03e91cd272e2694acb985f2b86493c80a90c2a68b26acc0a9344a13349844d5985f11f2570c84c899f134a3ba4934814322e2267c4d2826d1fea0a149e15171a2e23db47ba901523d6430a84cd03f1ee2493c84c96d11efe20cc41f8f232f0e5522930c99f07b201f428a9261026a45dcb2f50c3a186469a8e6d1cd13520fcc4cf9537135a55044d091cd13520bbc9cb89a51d365a1492a804909a653f4acb977522463ef473b95c322561c7431195192096586aa9bd1cd135201249cb89a5135a60ee4cf89a909a64bfc1f9983aa39b267cb4e89aca9fb267c4d6969d133e4e5c4d289ad135626a4b3e94fd23994e5e4cf9397135a54dc4d4941b00fa53c49ff89ab2aba267cc918e751caa54dc4d489ad29e2417cacb989d22d554de4cf969d135939d673a899eb247267c4d69923272e417ca9b93ff1d5a26aac91d69d13514ffe4cf939720be5cd4acb98f1260650749ff834f314223e403e89ad32465f6cace9841226e4b0cad98f751d1215c4ad6906d133e4e5c82f97352b2e63c4981941d27fe5f6cc2089ad2a6e547cac889a8a0db41b44cf914524d2134c200879d331257e404695d32cae3edc7b6506dad3a26a29cbc9ad2a822682c50c99f3142269482f97352b2e4e5c4d598f1283a4c0c934834f1d3e26b4c91906d27fe62acace92c330be46cc03e83e5327a56cc8f6973929e226a4bc2899f07ca64f403e8fa52e723f94bfa9858a72f267c4d69397323e506cb4e89a8b143267c1f298a12d3a26b2ab2c99f24d2559486d915ea7eb565c9fa50698bae1754b71549db06e6664a4e51e9a3a20a1491e91e9134556364cf89a92b1a26b483484ad05c61454bc5921ca61b417c9868ef726e2665a834c99f314226a44d1906913425514be789ab30be525480598371dc2584c8c08f5b316658a2805c99f135262844d1958d20d2525480589a12a8a26ac87f862300fa516cc209935073e40fc80d92ad251e15c4aaf545b935262844d1958d292a516c4d55629933e024420086232f9e01f4ba182c320363dc4b149868a8b7267c03e985f2a8a41a44d086232f9e1004048945b2f7a4f049f990eb31665d0c161901b1ee258a47349869b0d24f6c956923ca92b267c1d19494a0d355044d6558dab1a0adc4d5558d933e26a44d6958d2a8a5f3c8348feb220e6444cb3918f055a3944aec97469ca3267cc2f89ad2a8a26a4ac690691fd65f3c883996700fa0acc1569911231e39444cf901b205626a4c5089a3135a563417195452f9e10040489747312a58147b8900b0c4661a49ed8047255a49cc831923d071a62b2834c2ad23053fae4cf809113521004c5089a3135a5634aa297cf1fd601f415982ad20365d1cc4a96051ee2188c734986927b6011c95690692eb248f2b14c99f23a258a438e80472e353faec2f89a9135a563415b899f135262844d189ad2a8a53c415682310122100485f82e32f9e5d1cb02813f024e188c7f5919124ea4544b4f981b23a257544cf807d04625514be791d104fa03e407a98b127563db47bc9605027e049cc90862324ea454491e98b3231e567487555d58a3e0d741b1960d2baa4154bb58396a0ab0bf4b0b558d933e563482a5747933e))) (q (q (ReplayFast.packedGroup 6 0x58cca0e9303069e1c5c2eb95fd244e43f4303988b13415d2e4d49231219626ac4d295132e955b06b60899f24aa26b2b60c99f00fa432c4d5923130be0f944d496ff1346565cb6089a10c4643fc96191ed06025ef4caf8f41207a61044d28e892c864514b8d5231a462268486589ab2dfe268cada923113425edc86589ab30be23e4a58935f226e5bfc4d1862320be2694bce95972ea25d2ccac9673329a495c2eb8571231e5f04adf90a8ab6b26a4ada8f0920295ede86589ab2462268447c94b126be44dcb7f89a30c46565cc2f97b72bfa40542b8960d306e4cbc428874b23463a2c7ad95e71ec21e4c7aa9640ac1b267cacb960d26be5edcafe96ff134648c44d090152c2226a42008ceb296244dca0f91450ae2432c4d5985f11f22f4c82f910527ba30347d395a9134a447c6118bbf2b02661ca2a98652682487ca838b4f22425a2c311979d1a4a54b49d38f5f220e56fcb39994d24ae463cbe090a89ebf267c4d28da330623d7c9ab987922a6605ca6650a9a152619abdbc99f2dfe268c86589ab27ba48c44d0921f2c1a541c82f89a5223e2d3c8908bd3181a3e9cad48c23177e5604cc3945530ca368c4d6873d2b8656d4bdb95e3135233ac692952d267e60c49ab9153299a5644c3c9816ac1b267cb7f89a324622684311935f29625e7486589ab2b2e174cb069137289a546447c941d2b961cf4ae196a9278a5cec78588b52cc95ceeb9d90eb20ba57cc74797c111ba4b5aaf1d0cb1356565c8d188b52bc548c6aa089aca19726b4aa090cb246240547ba979d280652744d495972dfe268c4d086232b423d6cc1b930d134a3fec4d6967d2e8e5aec91e91d1133e5c6c8a28e88a463267ca01949d13521004b7f89a32ba62684ad08f5b0c46565cc1b930d135a3fec17789a50a2a590c918971b2efe011c8ae971d2c2a267a8aec99f134a590c8ae9193263258528aec9a522ba3e548c1561580fa585496a9183025e5d1a865c99f2806432cb7f89a3134256847ad86232b2e60dc986949d135226947fd8f011dfe3becb5795d308025f3cbce9999316652744d496af08025bfc4d195d32b425e94ba157cfac865c6cbbf8047133e5f3c28a8091080266a47b78f7b23066634ba3915b1d6966664cf9403293a26a4b5784012dfe268cccc90cb134256847ad86232b2e60dc98689a5216e597cbd28f812d695abeccc95a10eba5abaa01d49d13525bfc4d189a12b42565ca01549d933e5274b7f89a3121a2684ad08f5b0c46565cc1b930d134a3fec9fa94032e364514a4d8771283e643c918901f0c1218e496d590f933e5684acb96ff134626843118f5b306e4c344d293f51ff6500ca4e971b2936643c8a29037121a6054a0f8f9d215a58c4caf5815933e26b47fd95a12b2e5bfc4d189a10c463d6cc1b930d134a4fd4a01949d302a0244200903724f214b428f949b2b7652c4a9892af2c5e58c4bf78f892ac556eeb088f6ea7eb56847fd93f5133e5bfc4d195971342188cad08f5b306e4c344d295bb0a5e36cc28f852d219630345e98fa7177e560490f8e952a363134c31954730f24b447f7968b19d260fc9a6934f293a0244a83890d223e308cb098da5135a2d3cc0a80b107ee3bc4b5b963b2b266124bec985b31724d5c9ad933326a25e448a5877129f15f667ad8c4d167e5f628a5d85b299956eeb7f89a3134256847ad86232b2e60dc986949d134a024481b890d1ff656ec93c962f2c623e743b890ad933e5bfc85689a30c46452cc1b95972fde19ac96d9145303d5276acb96ff1346268431195a11eb660dc98689a51ff652743be91e8a93b565cb7f89a31342188cad08f5b306e4c344d28ffb2c86527480a55bbab42565cc1b995f2b765bfc4d189a11ff65842addd49b2029584eb7f89a313425684acb91a33166584c87f95bb2cfe3fec428874b226e4cbc20296e32ba645ac4cf95972b42468cc5989a92c265bfc4d195d31f2a432c74f89a525fe60dcb33999330be26b47ba93c71f22486c7b6958d2f863a5c118927ca2d74054bd29742adc75bfc4d18f092dc561e64d0921f181a313499898789ff7267c92a89aca197432cad04e73933e5bfc4d19597135a621492a95b7134156864cf95a1135239cc4d294f12dfe268c38b905f2b2e26b47fd916a9ce7267c73995a1135210044d6967d286a5bfc4d1959728424f74a1c95f52b6e64848a690d12c9617548e897af2b3a5794cd4918327b24572a10d6ff1ce6268ca1a95a11352188cacb9421133e49544d65421933e100428a83d90162508474d8e4724c15686ad0955b133e5bfc4d194352b2e5684b5f86230e2e417cb1997350a2a01f4b0091b9235a1834bd18f2f2282658aad0c99f0a2a01f44d295a133565b2aad0c99f2dfe2f4c7398b4f2b4247f4baa8cd53216268ca1a921f280261149a191b12afa308c4d28b3f21e2541c6929597135a2efc7f4931521ce61ec4cf975519aa43c4b7f8bd31ce62d3cad09401134650d490f990b308a46c48fe93432afa349459f89a52a0e308c5df8fe921ce4c5491a90a707b241248188c4d263e47fc8e291f5229a30328fac99f31720f6482489a5223e308cbaa91f519aa5bfc4d19435243e39cca838b4f1a4a2f4c4d68fbf22ce4db47cd933d133e10442979507169e34949948ce9315e3a6c8b68f70a67b4cf49bc9512a14f267c853975519aa) (ReplayFast.packedGroup 4 0x406c7cc80c5266e5d2a7dec99f29e226949189597219626ac4d489ad1f7a0b1cae18f772d864954b2156c3a19626ac7de95c3135248c4a8982c71eee5b0c80d94992dfe268cae9985f2b2e1004a7889a5331a2f4c7299309266e3f447b597a1060a33fcba54e53933e394c4d2947b04c2076c7519772ae9748c4acb90cb13565d2cb3f8d252a2643c469c8ceb2dfe2f4ca7891052d8233549a193493212308c4d48da3135a3134c31976f318a60c4b309357310a39cc8a989a12662623ca6656c38162267a7bbc99f219626acc2f92312dfe268cacb89ad0c4618bc3189409134261047bb96c3236a657cc9995a4a037267c86589ab2462544cb7f89a32ba6617cacb89a9080253c44d2998d203662547b896f32bae174cb2154f1933e432c4d5923130be5b044d496ff1346565cb9a871729e256547a09149283a01f4a04963333425ba416195eb2036225444988912516407c89b921126dd5ba64cf89a924625bfc4d187172b2e432c4d59595283a617cb9a914928126684b19807d2dd253c4a8995d3080226b4ae68397326e3b9c81f9525008e5bcc939827505020cb4a888e70ae97267c4d49231219626acb7f89a32b2e26b4ba597350e2e53c4c789303283a1004165940933423a4cc9bc99f2b2e5bfc4d19231219626acb9a98f1326e)) (q (ReplayFast.packedGroup 3 0x432c4d592312b2e45bc4d2973531e24c0cb7f89a3283a502485a807d069e58cc38b9513135a4df49139841231e43f4b7d98010c0e268482e889725c64a247e6903923f64da49468771205945be8b7899ea16b544c86589ab216a565cb7f89a3135a56dcaa089a0aa2726a491890cb13565bfc5e989a32b2e544cc2f84012ba653c44d2998d1f7a5d0cc1e93d926c23034a0e998b28123e9cac795a9203653c49189597134a432c4d589a92a261004b7f89a32ba63ef4ba1983d17a630347d395a930be66349ec998b2b1e50749b0940931c65f047479643133e49544d65643ac86394c91d93372e961c4438f957aa037) (q (ReplayFast.packedGroup 1 0x267c4d680af2fba565c72781e532755bfe4cf80b1133e269cbee9597ab2e5bfc86589ab2462544c8b789a52e6a63c4981941d28123be49905409933e) (ReplayFast.packedGroup 0 0x99f2dfe02bc8d597dd133e26b49c094e4afbb)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800000200000000000100000000400000008a000000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800000200000000000100000000400000008a000000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000200000000000100000000400000008a000000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 85, 87, 91, 122, 156, 205, 231, 234] 0x4800000200000000000100000000400000008a000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
