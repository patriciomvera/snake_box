import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x11562326a)) (leaf 0x1de2c4578ab)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1e23b4668ad))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x15623c45883) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x14ce9228a)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x10716d) (leaf 0x7))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1c23746689d)) (.fork (leaf 0x1422744a81d) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x13365f4bc)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc217c2d857) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be35c4b857)) (.fork (leaf 0x1aa2d44a893) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1736df2a0)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21dc2b837) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1de3a473867)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xffdf825e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x13a8c4)) (leaf 0x1622bc48831)) (.fork (leaf 0xf21642b855) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x15e6b5568)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1e61d439833) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1822844f89d) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13ee76282)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1b22e44c889) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2b3)) (leaf 0x1ba344668c5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1d239454869)) (.fork (leaf 0x1d62b45588b) (leaf 0x10ae0e41a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 28 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 44 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 37 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 55 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 49 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 40 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(start h 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11c63126e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae15c29847) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c234466891)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x148860)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1be2844f88f) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x13866927e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842e859) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1816fb2a8)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1021e42c839) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722a452889) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x12be50278)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b617c2d81b) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x340580a012223846010) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x165ec4586)) (leaf 0x19a31461845)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14227448821) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x145e84506)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xf61bc3582b) (leaf 0x2023f46e8bd))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x17627c4d88b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233c6384f)) (.fork (leaf 0x12622c41803) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1d632c5586b)) (.fork (leaf 0x17a2c45682d) (leaf 0x110619430)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 30 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 35 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 51 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 42 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x11862926c)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1e23bc738af))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c66851)) (.fork (leaf 0x19a2444688b) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x15069928c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1de1bc35867) (leaf 0x6704e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x13f8ce)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235c6a859)) (.fork (leaf 0x10f195) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x17a6ed2a4)) (leaf 0x1b232462889)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x1de39c53867)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x102dfe260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13b8c6)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b819) (leaf 0x1ee3cc69873))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba3646a895)) (.fork (leaf 0x16224447889) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1626bd296)) (leaf 0x1c632c61883)) (.fork (leaf 0x1e61ec39833) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d639c718a3)) (.fork (leaf 0x14227c48821) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14267d4f8)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xda1ac3184b) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b62744d893) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 29 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 45 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 57 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 50 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 41 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x139842)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023c4778e9))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ae35469893)) (.fork (leaf 0x19e2444788b) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x159eac292)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021c436831) (leaf 0x15222414809))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023846e8a1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x13b66f280)) (leaf 0x1822e45b839)) (.fork (leaf 0xe619c31823) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1422644b889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1568fc)) (leaf 0x1d633c658c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15e2b45588b) (leaf 0x108e0a264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x12fe5827a)) (leaf 0x17a2d459835)) (.fork (leaf 0xc21742d81d) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1b235c63857)) (.fork (leaf 0x1a626c49883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x16c6d129c)) (leaf 0x1ca35462845)) (.fork (leaf 0x1ea1d439835) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x14968b288)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61ac2582b) (leaf 0x2023f470881))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1422744d895) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be33c6384f)) (.fork (leaf 0x19224444809) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1358ba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 48 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 39 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 36 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 53 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 43 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x116e2626c)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da3946686d))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1a233c668c9)) (.fork (leaf 0x1962ac45883) (leaf 0x1f63cc6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x14685c)) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe21bc3384f) (leaf 0x5602c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17a2744a81d) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1346614c0)) (leaf 0x17e2dc59837)) (.fork (leaf 0xfe17c2d857) (leaf 0x3e83f07c0f51c83505a074))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x176ee62a2)) (leaf 0x1a232463889)) (.fork (leaf 0xee1cc33837) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1308b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x125e44274)) (leaf 0x1622b448831)) (.fork (leaf 0xc21642b819) (leaf 0x1f63dc79873))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e635c69893)) (.fork (leaf 0x11018f) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1616bb296)) (leaf 0x1c631461883)) (.fork (leaf 0x1e61dc39833) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1c22844f899) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x14167b284)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe21a433829) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f636c698cb)) (.fork (leaf 0x17627c4e89b) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2bb)) (leaf 0x1da374668c5)) (.fork (leaf 0x1021f43a86d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63b47586b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 29 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 56 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 33 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 50 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 41 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(start h 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x11e635270)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1de39c5786f))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233448851)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1576a7290)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x10c16f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1181df)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x13a66d280)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac33863) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1be3746d89b)) (.fork (leaf 0x10d197) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x184f022aa)) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1ec3583b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1d22e454889) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x12de54278)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b616c2981b) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a625449883) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1696cb29a)) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21d439835) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1c629451883) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1448d8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf61ac3184b) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3446784f)) (.fork (leaf 0x18624c41803) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1da2f45688d) (leaf 0x11161b434)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 31 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 47 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 39 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 60 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 35 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(inc h 52 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11a62d26e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e234467891)) (.fork (leaf 0x19a2344580d) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x152e9e28e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x13766727e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23646a859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x17def42a6)) (leaf 0x1d236464889)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15229c52889) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x129e4c276)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b61742d81b) (leaf 0x1f63cc59873))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1a224446889) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x164ec2298)) (leaf 0x1aa324628c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x102145) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1c22844e899) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x144e82286)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1f63ac5d87b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1762744d81b) (leaf 0x12689c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1d638c6586b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x134838)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 30 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 46 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 38 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 58 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 34 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 51 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 42 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x12263d272)) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023c4688b1))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b635469853)) (.fork (leaf 0x15e27c4788b) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x14a864)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf61d439853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e639c728e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x141852)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x10b139) (leaf 0x1be36c698cb)) (.fork (leaf 0x1722644a889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1578fe)) (leaf 0x1d636c658c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1d62b4558a3) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x13e84c)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x16a2644a893) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x16fed829e)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21dc39867) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x14585a)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21b43582d) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13a26c4681d) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1be33c4784f)) (.fork (leaf 0x11e23445883) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 32 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 54 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13683c)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fa3b4728ad))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15626c45883) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x14d69328a)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe21bc3584f) (leaf 0x4e01c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1422744681d) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x133e604be)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2b81f) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee35c4b857)) (.fork (leaf 0x16a2744c895) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x151872)) (leaf 0x1ce33c63847)) (.fork (leaf 0xfe1dc39837) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1005f93f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x125643274)) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b21642b855) (leaf 0x1ea3cc59873))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b635c69853)) (.fork (leaf 0x19e2bc4780f) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x15eeb656a)) (leaf 0x19631461883)) (.fork (leaf 0x1e61ec3b873) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d6394718a3)) (.fork (leaf 0x14227c4e821) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x142854)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13e2744d893) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2b7)) (leaf 0x1da374688cd)) (.fork (leaf 0x102a03) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1338b6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 44 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 37 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 33 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 49 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(start h 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(conC h 0 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1388c0)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xbe15c23817) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e234466891)) (.fork (leaf 0x19a2744680d) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1566a5290)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10116f) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13e26c4b88f) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x140850)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10218428821) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1101d9)) (.fork (leaf 0x16e27c4b817) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x15587a)) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722c454889) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x12ce52278)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xb614c2581b) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13625449883) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x168eca29a)) (leaf 0x1ca31461845)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15629451883) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x146685508)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3446788f)) (.fork (leaf 0x18622c41803) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17a2b45288d) (leaf 0x110e1a432)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 47 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 35 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 52 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 42 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13783e)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1ae1642b847) (leaf 0x1de3ac738cf))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e2344678c9)) (.fork (leaf 0x19a2744688b) (leaf 0x1f63cc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14785e)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x72064))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x136e6627e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23646b899)) (.fork (leaf 0x16e2644b893) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x153876)) (leaf 0x1b234464889)) (.fork (leaf 0x1ee1dc33857) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x128e4a276)) (leaf 0x1762d459893)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1f63cc71873))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3646a895)) (.fork (leaf 0x14224446889) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14c868)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1e61cc31833) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1e639c718c3)) (.fork (leaf 0x1c22844f821) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x142e7e4fa)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xf61b43584b) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f636c6585b)) (.fork (leaf 0x1b62744d88b) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc3783f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1d62ec5582b) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 38 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(inc h 34 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 41 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x12163b272)) (leaf 0x1822c4578a9)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023c4768d1))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19e27c4888f) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x15aeae292)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xee1d439863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x13be70280)) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac31823) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x104139) (leaf 0x1f63746d85b)) (.fork (leaf 0x1b22644b889) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x188f0a2ac)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1f61ec3986b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2b45582b) (leaf 0x10960b414)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x130e5a27a)) (leaf 0x16a2cc52835)) (.fork (leaf 0xba16c2a81d) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1b235c4b857)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14f86e)) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x149e8c288)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d61ac2582b) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x17a2744d895) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x19e31c4784f)) (.fork (leaf 0x19226444809) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x113e2026a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 32 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 48 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 39 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 36 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 43 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x11762744c)) (leaf 0x1de2fc588af)) (.fork (leaf 0xee17c2c857) (leaf 0x1e23bc758e7))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e2344678cd)) (.fork (leaf 0x13a2444688b) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x14f69728c)) (leaf 0x1822f45689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x5d03a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x134e624c2)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a815) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x152874)) (leaf 0x1d232463889)) (.fork (leaf 0x1ee1dc39837) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1025fd260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x126e46274)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc71873))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e636c69893)) (.fork (leaf 0x12223c46889) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x161ebc296)) (leaf 0x1a631c61883)) (.fork (leaf 0xf61cc29833) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1822844f891) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x141e7c4f6)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b634c6585b)) (.fork (leaf 0x13e2744d81b) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2bf)) (leaf 0x1da3746688d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 29 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 45 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 33 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 50 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 41 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(start h 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x11f637270)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1de33c5786f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ae354698c3)) (.fork (leaf 0x13e2444788b) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x149862)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021c437831) (leaf 0x12222408809))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023846f8d9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13ae6e280)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31823) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x117197) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x185703604)) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x10760740c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13d8ca)) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1b616c2581b) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235c69857)) (.fork (leaf 0x1a625c49883) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x14e86c)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1d439835) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1662ac51883) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x148e8a288)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19e32c4784f)) (.fork (leaf 0x13224444809) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x111e1c436)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 31 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 39 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 60 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 43 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11b62f26e)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xbe15c29817) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e2344668c9)) (.fork (leaf 0x19a2744888d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x153ea028e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1be36c6785f)) (.fork (leaf 0x14227c4d897) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x137e6827e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23646a899)) (.fork (leaf 0x16e27c4b893) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x154878)) (leaf 0x19e334658c3)) (.fork (leaf 0x10c177) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d22a453889) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x13c848)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1a228448889) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1656c3584)) (leaf 0x1aa334628c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1822844e891) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x145683504)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1ac3182b) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x17627c4d893) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1be344678c7)) (.fork (leaf 0x20220438861) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 30 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 46 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 51 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 42 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x12363f272)) (leaf 0x1822c457831)) (.fork (leaf 0xc21642b855) (leaf 0x1ee3d479873))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e635469893)) (.fork (leaf 0x13e23c4580f) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x15deb4294)) (leaf 0x118a2f)) (.fork (leaf 0x1e61d439863) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4e899) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13de74282)) (leaf 0x1722d454839)) (.fork (leaf 0xee1bc33847) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1722844c889) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x18c7112ae)) (leaf 0x1d636c6584b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x132e5e27c)) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1be35c63857)) (.fork (leaf 0x16a2744a893) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x150870)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21dc39837) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ca29451825) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x14c69128a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x5))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x17a2844e895) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x15623445883) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e2c4578ab) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 32 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 49 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 40 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 37 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(inc h 44 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x115623444)) (leaf 0x1622bc5582f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3b4728cd))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19623c45883) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x14ce92522)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe21bc35867) (leaf 0x87))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17a2844e88d) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x133e6027c)) (leaf 0x16a2944a835)) (.fork (leaf 0xc217c2b84f) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1aa25449815) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x173ee02a0)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1dc39857) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xffdf83ee)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x124e42274)) (leaf 0x1e22c457831)) (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b635c69893)) (.fork (leaf 0x15e27c4780f) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x15eeb6294)) (leaf 0x18e31461883)) (.fork (leaf 0xf61dc39853) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1c22844f89d) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13f677282)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1be36c6585b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2b5)) (leaf 0x1a23346288d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762bc558a3) (leaf 0x133836)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 28 7 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 44 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 37 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 55 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 33 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 49 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 40 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(start h 2 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x138840)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae15c29817) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c234466851)) (.fork (leaf 0x15a2744680d) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1488e0)) (leaf 0x1822fc5789f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1be35c6789f)) (.fork (leaf 0x1be2844f81f) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1386694d0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842c821) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x181efc2a8)) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d22a452889) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x12c651278)) (leaf 0x1762dc59833)) (.fork (leaf 0xf616c2984b) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12e25449883) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14d86a)) (leaf 0x1ca354628c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14e29451883) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x146685286)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1b627c4d88b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de37c688cf)) (.fork (leaf 0x14622c41803) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1622b44682d) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(prev h 38 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 59 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 35 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 42 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x118e2a26c)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xb215c23817) (leaf 0x1fe3bc758e7))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c2344678c9)) (.fork (leaf 0x15a2744688b) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x150e9a28c)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x6a054))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x13666527e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17aeee2a4)) (leaf 0x1d232462889)) (.fork (leaf 0xee19c2b837) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x102dfe3fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x128649276)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642a849) (leaf 0x1ee3cc59873))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b235462895)) (.fork (leaf 0x1a224447889) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1626bd578)) (leaf 0x1c634c61883)) (.fork (leaf 0x1e61cc31853) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1d639c71863)) (.fork (leaf 0x1822844f821) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x142e7e284)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1d61b435863) (leaf 0x1f63cc5d87b))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1762744d88b) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3b83f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 29 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 45 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 38 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 57 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 34 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 50 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 41 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1398c2)) (leaf 0x1622bc56831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b6354698c3)) (.fork (leaf 0x15e27c4888f) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x15a6ad292)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x19222424809))) (.fork (.fork (leaf 0x10ca17) (leaf 0x202384688a1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x13b66f4dc)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f63746d89b)) (.fork (leaf 0x1722644b889) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1887092ac)) (leaf 0x1d636c678cb)) (.fork (leaf 0xf61cc3583b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x10960b264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13065927a)) (leaf 0x16a2cc52895)) (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee3646b857)) (.fork (leaf 0x1a62cc49883) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x16ced229c)) (leaf 0x19e324638c3)) (.fork (leaf 0xf21d42a835) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2a4528a3) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x14968b514)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x2023f460881))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17a2844e89b) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de33c6384f)) (.fork (leaf 0x15226444809) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x11361f26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 48 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 39 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 36 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 53 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 43 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11762726c)) (leaf 0x17e2c45788f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3b4668ad))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c2344678cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1468dc)) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe1bc35867) (leaf 0x5b036))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ba2744681d) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x134e6227c)) (leaf 0x16e2cc53897)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10e1f5))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1776e72a2)) (leaf 0x1b232463889)) (.fork (leaf 0xee1cc2b837) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d239c63867)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x101dfc260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x126645274)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc718d3))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e636c698c3)) (.fork (leaf 0x11318f) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1616bb574)) (leaf 0x19631c61883)) (.fork (leaf 0x1e61ec39863) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e6394718a3)) (.fork (leaf 0x14227c4c821) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x141e7c284)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xf61bc3686b) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1b634c6589b)) (.fork (leaf 0x1b627c4e89b) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2bd)) (leaf 0x1da3346288d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762bc5582b) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 29 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(inc h 56 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 33 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 50 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 41 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(start h 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x11ee36270)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee15c23817) (leaf 0x1fe3bc678af))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10f18d) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x157ea8290)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021c43786d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x2023846f8dd)) (.fork (leaf 0x1be27c4b81f) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13a66d4d8)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c31843) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be3746d85b)) (.fork (leaf 0x114197) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1857032aa)) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1d239c728c9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x13d84a)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16625c49883) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1696cb594)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1d439855) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea394628a5)) (.fork (leaf 0x15629c51883) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x148689288)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd618c2582b) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a233c4784f)) (.fork (leaf 0x18628c41803) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1da2f45682d) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 31 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 47 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 39 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 60 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(prev h 52 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 43 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11ae2e26e)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1ae1642b817) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c2344668c9)) (.fork (leaf 0x15a2744888d) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x15369f28e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde19c2782f) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1be36c6789f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1376674cc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x17e6f52a6)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x106a0b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1622a453889) (leaf 0x103e003fe)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x12a64d276)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe16c2981b) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1aa3144a855)) (.fork (leaf 0x16228448889) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1656c3298)) (leaf 0x1ca324628c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x103145) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1422744c821) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x145683286)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d61b43584b) (leaf 0x1f636c5d87b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1b62744d81b) (leaf 0xdedb624c)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2022043e861) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 30 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 46 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 38 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 58 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 34 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 51 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 42 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x122e3e272)) (leaf 0x1822c457891)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e6354698c3)) (.fork (leaf 0x19e27c4788b) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x15d6b3294)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ce394718c3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1418d2)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ce19c31847) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1b22644a889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x18bf102ae)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1f61ec3983b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1762b45588b) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13e8cc)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc72875))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be35c63897)) (.fork (leaf 0x1aa2644a893) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1706d929e)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21dc39857) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xfedf63ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x14be9028a)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1b43582d) (leaf 0x2023c460881))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x17a2744d81d) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x13623445883) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1622bc558a7) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 49 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 54 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 44 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1368bc)) (leaf 0x1622bc5388f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da394668ad))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19626c45883) (leaf 0x1be36c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x14d693524)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe21bc3582f) (leaf 0x4f01e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ba3546685d)) (.fork (leaf 0x13a2544681d) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13466127c)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2744c895) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1518f2)) (leaf 0x19231c62889)) (.fork (leaf 0xee1cc33857) (leaf 0x20230440841))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ca2b452825) (leaf 0x130830)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x125643484)) (leaf 0x1622b454831)) (.fork (leaf 0xc21642b849) (leaf 0x1f63dc798b3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e635c698c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14b866)) (leaf 0x1a631461883)) (.fork (leaf 0x1e61dc39863) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d639471863)) (.fork (leaf 0x1822844f899) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1428d4)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13e2744d88b) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2b9)) (leaf 0x1ba3446688d)) (.fork (leaf 0x104a07) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1762bc5588b) (leaf 0x10c611266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 44 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 37 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(prev h 33 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(start h 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x11de34270)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xee17c2b817) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e234466851)) (.fork (leaf 0x19a2b44680d) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x156ea6290)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x108a0f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1408d0)) (leaf 0x1722dc5a899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023e47b8f5))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1be3746d8d3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1558fa)) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1d22c454889) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x12d653278)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b616c2984b) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16625449883) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x168eca592)) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21d439855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1d2394628a5)) (.fork (leaf 0x16629451883) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x144858)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x17627c4d81b) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be3446784f)) (.fork (leaf 0x14624c41803) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2b45282d) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 31 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 47 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(inc h 35 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 52 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1378be)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xee1642b817) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c234467891)) (.fork (leaf 0x19a2b44688b) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1478de)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde1ac2782f) (leaf 0x79072))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x136e664ca)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23646a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1538f6)) (leaf 0x1d234464889)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1035ff3fc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x12964b276)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b61742d84b) (leaf 0x1f63cc69873))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba35462855)) (.fork (leaf 0x16224446889) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x14c8e8)) (leaf 0x19a324628c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e639c718a3)) (.fork (leaf 0x1822844e899) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1438d6)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf61b43582b) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12681c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 38 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 34 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x121e3c272)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b635469893)) (.fork (leaf 0x19e2bc4888f) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x15b6af292)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d639c728e3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x13be704de)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1c61cc35863) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x108139) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1422644a889) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x15787e)) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1d239c54869)) (.fork (leaf 0x1762b4558a3) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13165b27a)) (leaf 0x1ea2d459835)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ae34c63857)) (.fork (leaf 0x13a2644a893) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x14f8ee)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ea1d42a835) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2b4528a3) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x149e8c516)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ba2744d895) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de37c6784f)) (.fork (leaf 0x1922a444809) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x113e2043e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 32 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 48 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 39 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 36 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 43 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x117e2826c)) (leaf 0x1de2c45788f)) (.fork (leaf 0xbe1642b817) (leaf 0x1e23bc758af))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a233c66891)) (.fork (leaf 0x15a2444688b) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x14fe9828c)) (leaf 0x17a2d45689d)) (.fork (leaf 0xde1ac3382f) (leaf 0x6604c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13f84e)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b235c6a899)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1528f4)) (leaf 0x1a232462889)) (.fork (leaf 0xfe1dc33857) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1025fd3f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x13b846)) (leaf 0x16e2d459893)) (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc698b3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea35469895)) (.fork (leaf 0x14224447889) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x161ebc576)) (leaf 0x1a632c61883)) (.fork (leaf 0x1e61ec39853) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d639c718c3)) (.fork (leaf 0x1c22844f891) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14267d284)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf61b435863) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f636c6989b)) (.fork (leaf 0x1762744d893) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x63e)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1d62bc5582b) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 29 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(inc h 45 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 50 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 41 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(finish h)⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11fe38270)) (leaf 0x1622bc56891)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x114a27))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15e2444788b) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1498e2)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021c436851) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10813f) (leaf 0x2023846f8d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13ae6e4da)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31843) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba36c6589b)) (.fork (leaf 0x13225c4a889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x15687c)) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1d239c72869)) (.fork (leaf 0x1762bc568ab) (leaf 0x1328b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x12f65727a)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f23d4798e5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be3646b8c7)) (.fork (leaf 0x16626c49883) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x14e8ec)) (leaf 0x1ca33462845)) (.fork (leaf 0xea1cc2a835) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c62cc51883) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x148e8a512)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be33c6388f)) (.fork (leaf 0x15224444809) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13583a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 39 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 36 3 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 43 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11be3026e)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xae14c23817) (leaf 0x1de3ac5786f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1a233464851)) (.fork (leaf 0x19a2b44888d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1546a128e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1bc2782f) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14227c4b88f) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x137e684ce)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10aa13) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23646a859)) (.fork (leaf 0x1ae27c4b893) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1548f8)) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021e43b839) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1622a452889) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x13c8c8)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1a22c448889) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x165ec4298)) (leaf 0x1ca334628c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1c22844e891) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x145e84286)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1d61bc35863) (leaf 0x110a1f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1b627c4d893) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1a233c6388f)) (.fork (leaf 0x20220438841) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 30 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 46 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(prev h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 51 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 42 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13a844)) (leaf 0x1e22c457891)) (.fork (leaf 0xb215c2a849) (leaf 0x1f63d479873))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b635c698c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x15e6b5294)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1e61d439853) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce39471863)) (.fork (leaf 0x14227c4e891) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13e675282)) (leaf 0x1722d44c839)) (.fork (leaf 0xee1bc33827) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1b22844c889) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x18ff1862e)) (leaf 0x1a23346588d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1d239464869)) (.fork (leaf 0x1762b45582b) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x13365f27c)) (leaf 0x17a2d452835)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1aa2744a893) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1508f0)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21dc33857) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2b4548a5) (leaf 0xff5f73ec))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x14c691520)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10216d) (leaf 0x85))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1ba2844e895) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x13623c45883) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1622bc5588f) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 49 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 40 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 63 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 37 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 44 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1a2a1f2466a8d0f13522cdc60b8bf717dd)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88008000000080080000000000000000010000010000000000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88008000000080080000000000000000010000010000000000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88008000000080080000000000000000010000010000000000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [76, 100, 175, 187, 219, 231, 235] 0x88008000000080080000000000000000010000010000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
