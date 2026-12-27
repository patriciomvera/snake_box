import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x87)) (.fork (leaf 0xfe1dc2b837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xca13422843) (leaf 0xf1ddc256)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xbc5712e0)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13a8c4)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xda1ac2684b)) (.fork (leaf 0x11518f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10ae0e41a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x12581a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13f677282)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xde13c1780f)) (.fork (leaf 0x18624c41803) (leaf 0x150870))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xffdf825e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xcb58f240)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x133e6027c)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5b8b3)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11562326a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe45c1380)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14ce9228a)) (leaf 0x1f23dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 40 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x640a813024043084)) (.fork (leaf 0xf61cc3585b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12e8ac)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xc3d802fe)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12be50278)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023fc4087f)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xea15422815) (leaf 0x110619430)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdfdb824c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x145e84506)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xda19416825)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x154878))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x105603262)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xd2d9e33a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1386694d0)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb355f2bc)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x11c63126e)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea5cd252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x148860)) (leaf 0x1fa3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 42 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 24 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x6704e)) (.fork (leaf 0xfa1ec3986b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf5de4258)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc05792f0)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13b8c6)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x20238440861)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2bf))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x10de14266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdcdb2362)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14267d4f8)) (leaf 0x1ea3cc718d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0xba16c0e81b)) (.fork (leaf 0x11e23445883) (leaf 0x152874))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x102dfe260)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xcf597242)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x13666527e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1d239c728e3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11862926c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xe75c7250)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x15069928c)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 26 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 8 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1322240c809)) (.fork (leaf 0x1021f43a83d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xfcdf23e2)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xc758730c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12fe5827a)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec4e89b)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1358ba)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe25bd24e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x14968b288)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc1c837)) (.fork (leaf 0x19e27c4888f) (leaf 0x185703604))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x108e0a264)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd65a5348)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13b66f4dc)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11b806)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x139842)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xee5d5254)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x159eac292)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 21 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 25 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 48 4 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x5702e)) (.fork (leaf 0x1021e43a869) (leaf 0x14b866))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf3de0258)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x11d80a)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x125e44274)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xb215c2a853)) (.fork (leaf 0x14224446889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ce12266)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdbdb035e)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x14167b284)) (leaf 0x2023c4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x13e25c0f817)) (.fork (leaf 0x19224444809) (leaf 0x151872))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1308b0)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xcd593242)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x134e6227c)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba36c6a8d3)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x116e2626c)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe65c5250)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x14685c)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 41 4 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x12620c09803)) (.fork (leaf 0x1f61ec3585b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfbdf025c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11f88e)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x12de54278)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3544e895)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11161b434)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe0dba24c)) (leaf 0x3603c0600b115c2b048030)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1448d8)) (leaf 0x1f23d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2744680d) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x106e06262)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd4da2246)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x13a66d4d8)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xb5563234)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11e635270)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12a8a4)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1576a7290)) (leaf 0x1f63cc5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 21 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 13 7 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 24 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [121, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x79072)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf85e925a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x11e88c)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x129e4c276)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xf61cc35863)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x134838)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x12689c)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x144e82286)) (leaf 0x1f63cc718d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15623c45883) (leaf 0x153876))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x103e00260)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd159b244)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1376674cc)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xb155b2b4)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11a62d26e)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x129822)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x152e9e28e)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 23 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 46 4 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xba1340e80d)) (.fork (leaf 0x12622c41803) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xfedf625e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x120890)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13e8cc)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee39c5b8a7)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x11462126a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe35bf37c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1458da)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xea1942a845)) (.fork (leaf 0x10d18f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x109e0c416)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd85a9248)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1418d2)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb956b236)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12263d272)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12b8a6)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14a8e4)) (leaf 0x2023fc60881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 2 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x4f01e)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12c828)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xbd5732e4)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x125643274)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14224447889) (leaf 0x2b3))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1338b6)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdb5af24a)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x142854)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x13a2540e815)) (.fork (leaf 0x13224444809) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1005f93f0)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x121812)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13466127c)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1de39c678c7)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13683c)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1288a0)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x14d69328a)) (leaf 0x1fe3dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 3 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 12 3 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 41 0 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc2d83b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd214424809) (leaf 0xfb5ef25c)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xc4d82302)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12ce52278)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be33c4f88f)) (leaf 0x10e195)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x110e1a432)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe05b924c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x146685508)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x7e0dc17827)) (.fork (leaf 0x15a2744688b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x105e04406)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x123896)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1408d0)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb4561234)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1388c0)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xeb5cf252)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1566a5290)) (leaf 0x1fe3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(bitC h 9 1 0 (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 42 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 24 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 47 4 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x73066)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xf75e725a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xc157b2f4)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x128e4a276)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xea1cc32863)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10e615266)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xdd5b3364)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x142e7e4fa)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15623445883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1035ff260)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x122894)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x136e664ca)) (leaf 0x1ee3bc738a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3cc738e3)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13783e)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xe7dc8250)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x14785e)) (leaf 0x3ec3f87c0f71e43585b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 12 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 15 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19222424809)) (.fork (leaf 0x1021fc3d86f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12f8ae)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc8589310)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x130e5a27a)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2d4568a5)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x113e2026a)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xe2dbe37a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x149e8c288)) (leaf 0x1ea3cc5a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0xba15426845)) (.fork (leaf 0x19e27c4780f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x10960b414)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x124898)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13be704de)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xb8569236)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12163b272)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x15aeae292)) (leaf 0x2023fc78881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 48 6 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x5b036)) (.fork (leaf 0x1021e43a839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf4de2258)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xbf57723a)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x126e46274)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xbe16c2b853)) (.fork (leaf 0x1a625449883) (leaf 0x2bb))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10d613266)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdc5b1360)) (leaf 0x1161ab)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x141e7c4f6)) (leaf 0x1ee3d4798d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x4207c0e81b)) (.fork (leaf 0x19226444809) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1025fd260)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xce595242)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13f84e)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11762744c)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe6dc6250)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x14f69728c)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 15 5 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x18620c21803)) (.fork (leaf 0x102a03) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xfc5f13e0)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc6d8623e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13d8ca)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17e2dc4f897)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x111e1c436)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12781e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x148e8a288)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xee1cc1b833)) (.fork (leaf 0x11518d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x132834)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd5da4246)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13ae6e4da)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb6565234)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11f637270)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xed5d3254)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x149862)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 21 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 43 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 48 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x610a212422843084)) (.fork (leaf 0xfe1ec3585b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf95eb25a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xc357f23c)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13c848)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023e440879)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb215422815) (leaf 0x10fe18268)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdf5b724c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x145683504)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1422741081d)) (.fork (leaf 0x15626c45883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x131832)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xd1d9c336)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x137e684ce)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xb255d2b8)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11b62f26e)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x153ea028e)) (leaf 0x2023e47b8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 20 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 42 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 46 6 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0xda1341680d)) (.fork (leaf 0x18622c41803) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xff5f725e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xca58d240)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13365f27c)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1722dc5a8b3)) (leaf 0x111197)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x114e2226a)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe3dc037e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14c69128a)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xa213c2684b)) (.fork (leaf 0x11218f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10a60d418)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd95ab248)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13e675282)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba56d236)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12363f272)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xf0dda256)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x15deb4294)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 37 4 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 10 1 2 (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 2 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 49 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x4e01c)) (.fork (leaf 0xee19c2b837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf25dd256)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xbcd722e2)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x124e42274)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xbe16c2784b)) (.fork (leaf 0x12223c46889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x133836)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12589a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13f6774ec)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xba1540e815)) (.fork (leaf 0x18628c41803) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xffdf83ee)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xcbd9031e)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x133e604be)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63cc5d8b3)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x115623444)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x128820)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14ce92522)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 40 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 7 7 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 44 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf61cc3583b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xb214424809) (leaf 0xfadee25c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc4581300)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12c651278)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17a2b44e88d)) (leaf 0x3283504e09812a24842014)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x110e1a268)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdfdb836e)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x146685286)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15a29416825)) (.fork (leaf 0x13a2444688b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x105e04262)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x123816)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x140850)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11a804)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x138840)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xeadce252)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1488e0)) (leaf 0x1fe3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 5 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 24 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x6a054)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12d82a)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xc0d7a2f2)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x128649276)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xda1ac32863)) (.fork (leaf 0x16a2744a893) (leaf 0x63e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x10de14426)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdd5b324a)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x142e7e284)) (leaf 0x1f63dc798d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13623445883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x102dfe3fa)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x122814)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x136e6627e)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3cc728e3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x118e2a26c)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xe75c738c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x150e9a28c)) (leaf 0x3ec3f87c0f71cc3585b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 45 7 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15222414809)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12f82e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc7d8830e)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13065927a)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x17e2ec4f89b)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11361f26a)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe2dbe24e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14968b514)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x20230440841)) (.fork (leaf 0x19e27c4788b) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10960b264)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x124818)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13be70280)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xb7d68236)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1398c2)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xee5d53a8)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x15a6ad292)) (leaf 0x2023fc7e881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 48 5 (by decide))⟩,(up h 128 [127, 126, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x5a034)) (.fork (leaf 0x1021e43a859) (leaf 0x160eba296))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf45e1258)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x11d88a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x126645274)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xba16c2a853)) (.fork (leaf 0x1a228448889) (leaf 0x2b9))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10ce12422)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdc5b124a)) (leaf 0x1121ab)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x141e7c284)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xee15c1b817)) (.fork (leaf 0x15226444809) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x101dfc260)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xcdd94242)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x134e624c2)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11762726c)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe65c5388)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x1468dc)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 41 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14620c11803)) (.fork (leaf 0x1f61ec3583b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfbdf03de)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc658523e)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13d84a)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3545a895)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x111e1c268)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe0dba372)) (leaf 0x1101b1)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x148689288)) (leaf 0x1fa3d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x107607262)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd55a3246)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x13ae6e280)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xb5d64234)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11ee36270)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xecdd2254)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x157ea8290)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 21 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 43 4 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 24 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 47 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2102202402803004)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf8dea25a)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xc2d7e23c)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12a64d276)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023c440871)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1348b8)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdedb624c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x145683286)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xf616c1d81b)) (.fork (leaf 0x19623c45883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x103e003fe)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd1d9c244)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xb1d5c2b6)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11ae2e26e)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1298a2)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x15369f28e)) (leaf 0x1181f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 20 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 42 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 23 7 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x13a2340e80d)) (.fork (leaf 0x14622c41803) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xfedf63ea)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc9d8c240)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xd619431823) (leaf 0x132e5e27c)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2ec568ab)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x114621440)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe3dc024e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x14be9028a)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xbe15c27847)) (.fork (leaf 0x11018f) (leaf 0x15787e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10a60d264)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd8daa248)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13de74282)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb9d6c236)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x122e3e272)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xf05d9256)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x15d6b3294)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 2 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 49 4 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x5602c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12c8a8)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xbdd742e6)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x125643484)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1a224447889) (leaf 0x2b5))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10c611266)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdbdb024a)) (leaf 0x3543a85d0ae1582ac5102a)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1428d4)) (leaf 0x2023c4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xbe15c0f817)) (.fork (leaf 0x15224444809) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x130830)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x121892)) (leaf 0x1141a1)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1346614c0)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ee39c6b8c7)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1368bc)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe5dc4250)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x14d693524)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 12 4 (by decide))⟩,(low h 85 [86, 87, 81, 93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x11620c05803)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xd216424809) (leaf 0xfb5ef3dc)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11f80e)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12d653278)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2d44e895)) (leaf 0x10f195)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11161b268)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe05b9370)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x144858)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xde19c17827)) (.fork (leaf 0x15a2744888d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x106605262)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd45a1246)) (leaf 0x3483905a0a814a28842024)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13a66d280)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb4d62234)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11de34270)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12a824)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x156ea6290)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 21 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 24 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 10 3 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x7506a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14c868))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xf7de825a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x11e80c)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12964b276)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xde1ac33863)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10e615428)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12681c)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1438d6)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13623c45883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1035ff3fc)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd0d9a244)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13766727e)) (leaf 0x1ee39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xb0d5a2b2)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1378be)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe7dc838e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1478de)) (leaf 0x1111f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 23 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 15 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 46 1 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfe5f525e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x120810)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13165b27a)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3945a8a5)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x113e2043e)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe35bf24e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x149e8c516)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xda19426845)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x102151) (leaf 0x109e0c264)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd7da8248)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x141852)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb8d6a236)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x121e3c272)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12b826)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x15b6af292)) (leaf 0x2023fc70881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 32 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 48 7 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x5d03a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xae12423843) (leaf 0xf55e3258)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xbfd782ee)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13b846)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xee1cc2b853)) (.fork (leaf 0x16626c49883) (leaf 0x2bd))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x10d613424)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdcdb224a)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14267d284)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1922a444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1025fd3f8)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xced96242)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13f8ce)) (leaf 0x1ca38c52865)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f63cc6d8d3)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x117e2826c)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe6dc638a)) (leaf 0x1111b3)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x14fe9828c)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 15 5 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12222408809)) (.fork (leaf 0x1021f43d875) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb613425843) (leaf 0xfcdf225c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc758723e)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12f65727a)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14227c4e89b)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13583a)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x12789e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x148e8a512)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xf61cc1d833)) (.fork (leaf 0x19e2444788b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1328b4)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd5da4346)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13b66f280)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xb6d66234)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11fe38270)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xeddd4254)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1498e2)) (leaf 0x2023fc7b8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 21 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12e82c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xc357f2fc)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13c8c8)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023f44087d)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x110619268)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x145e84286)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14227c1081f)) (.fork (leaf 0x1962ac45883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1318b2)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd259d338)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13866927e)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb2d5e2ba)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11be3026e)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe9dcc252)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1546a128e)) (leaf 0x1fa3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 42 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 24 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 16 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14624c41803) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xff5f73ec)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xcad8e240)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13365f4bc)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3cc5a8b3)) (leaf 0x117197)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x114e22442)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe45c124e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x14c691520)) (leaf 0x1f23dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xba16c2684b)) (.fork (leaf 0x11318f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xae15429813) (leaf 0x10ae0e264)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd9dac248)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13ee76282)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xbbd702de)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13a844)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xf15db256)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x15deb4566)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 37 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(bitC h 10 1 5 (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 44 5 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 11 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 40 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 49 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37d457c4e439bea2bda720cdf515e937266e48a109c7f37245074e3d9b92283271dcdc9141538e66e48a089bab37545014e379baa280271acdd513fd38ce6ea89fc9c6337544fd4dc79b8e2792717cdc713c538b66e389e09c57371c4ef4e299b8e2772713cdeb13a938966e9897c9c47374c4bd4e219ba625e270fcdd312ed38766ef895a9bb337644a54e1b9bb225226edcddb1279373e6ed893a9bcb24b46f28dcf123d38666f2891a9c2f1ff43374e158ffa159a709c7fd0945384640084769c1f1ff42354e0d8ffe0142705c7fb0075382640a87c70cf61d62703c80501120cac0784e058d7a1b1c19182f09c070c041794e01852636826ffc8110766085412d4dfd8a6214cc4124dfb81ea20126fccb0f162237de33e8217102137d65788daf15e537ce4f3856513d137c60b28808995f20140788caf01ed37be039806e9bdb201c2ce824908d200dc4014cb5849632d41294d3192a625546e5c49f1015371625c808d1019371e4ec8dad13b537564fb89f91ba320240978131101a15c440a4dcd93ce218c4f44dc9940a36d45034dd789ca02fc4074de9938a270c4cb885d1331378e4d680eb135d37ae6f589bf135a26bc6ee8deb1bc2374c4df8de312da25f44c78deb1ba6377c4df8de3138226944d389971332262c4bd8de912d537764c088591305378e4d789ad12c621244b24deb9bd6378c6e9897f1bc225c46ee89611bb225446eb8dc91b9a37446ea8dc71b8a324464788e09b8b37144774dc79b8e23f26eacdd5120d37466e889149b9b37344924dc99b9224d26ebcdd71285378e6e98de11bbe37646ed8993132a26044c1897d12da25bc4b1896512ba252c49e8de31b9e372c48e891f12322434698890a9bc724b4493892901da378a6f5cdd31bc2377c4d489ab132e26646f3898f12fa25bc6f4c95b12a621144aa4de79332265c4c08853130537966f289091b52242a6f2cdcb1219378e28788049ba725cc6d989749bc3377c6ee895e9bbf377c6f08dd31b9e372c49789311252247448f8919121a34bc4854de19bb624fa6efcdd9129937766ee8ddb1bae25026eecdd9129d376e49b8db1127137664a28dab128d375e6e48dd3126537266e68dc9124537366e88dcd122537466ea8dd1120937566ea8dd7191e323446f4dd79b8a23b26eacdc711f5374e6e48dcf124137266e68dc9122137366e88dcd120537466e88dd3191a322c46e4dd39b8a23aa6e8cdc711f1373e6e48dcb121d37266e68dc9120137366e68dcf1916322446d4dcf9b8a23a26e6cdc711ed372e6e488ff1b9637346438c8511ad37366e288e49b97371c4794dc99b92372c6448c8711b1372e6e288e69b9323d46e3c7ff11e137163fd88e29b870024450800a9b83002444f800a9b7f002444e800a9b7b002444d800a9b770024448800a9b730024439800a9b6f001441a80069b6b001441980069b67001441880069b63001441780069b5f000441680029b5b000441580029b57000441480029b53000441380029b4f20043fe88209b4b1ffc3fd881e9b471ff4400881c9b431fec3ff881a9b3f002c3fc80089b3b002c3fb80089b37002c3fa80089b33002c3f980089b2f1fbc0054d958fba002a6c9c789001536463c3800a9b1f1cf40054d8d8d1e001a6c5c68d000d362634580069b0f1a240034d858d0e001a6c1c685000d360634180069aff1a040034d7d8cfe001a6bdc669000535e633380029aef19940054d758cc6002a6b9c661001535c62be80069adf15ec0034d6d8af2001a6b5c577000d35a62ba80069acf15cc0034d658aa2000a6b1c54f000535862a680029abf152c0014d5d8a92000a6adc4cf000d356626680069aaf132c0034d558992001a6a9c4c7000d354626280069a9f130c0034d4d8982001a6a5c48f0005352624680029a8f122c0034d458912001a6a1c487000d350624280069a7f120c0034d3d88be000a69dc45d000534e622d80029a6f11640014d3588ae000a699c455000534c622980029a5f11440014d2d800e113c0024d2b800e11340024d29800e112c0024d27800e11240024d25800e111c0024d23800e11140024d218006110c0004d1f800611040004d1d800610fc0004d1b800610f40004d19800610ec0004d17800610e40004d15886a0022689c4310011344621780089a1f10340044d0d88160022685c409001134261e480089a0f0f1c0044d05878a0022681c33300113406113800499ff08940024cfd8446001267dc221000933e610f800499ef08740024cf584360012679c1f5001133c60f9800899df050c0024ced82820012675c13f000933a609e800499cf04ec0024ce582720012671c1370009338609a800499bf04cc0024cdd823a000266dc11b0001336608c800099af045c0004cd5822a0002669c09b0009334604c8004999f025c0024ccd812a0012665c093000933260488004998f023c0024cc580da0002661c06b000133060348000997f019c0004cbd80ca000265dc061000932e602f8004996f01740024cb580b60012659c059000932c602b8004995f01540024cad804a0002655c023000132a60028021000d329e002801f000d3296002801d000d328e002801b000d32860028019000d327e0028017000d327600080150005326e00080130005326600080110005325e000800f00053256000800d0005) (q (ReplayFast.packedGroup 6 0x1ed4409820b06bd3e8617b887f05e13a8e40c8ea3104a1ea43d04f9f872e22041c74f9d84160fbc1af4f9b877a0e627cccf991f3607c44044f9b8ca620127ccc80f03ce07ac40686551009379640781cf0382389e0c981911b41378e1938329100a379e25b851a9ba7097c4084de1866e0e841af4ddf9b5211826f5c80b0bbe22dc2ed4e2390161ebc712c55d0bad371e406856d0bf617c26eac6bf0d76368a6e4c8051bf6211c07d4dcd85920b144114f939f2637346e48dd51c5e27d46e38e251c4637ac6ef8de11ba627544e189d71302379c6f18983130227144e1895312aa032427a88029bc7256c4b78de3130626044e289c312c6259407385051009378e4be896b12f626444d28de31375388e711898b1c4e37a44d04e259c4e37a471289a5137a37ac4eb4dcd942628727c9ca31145e3e4c50f8dcd14413e4e71789f11c6e38fc6edca13143538be7178ddb1bb226f47c98e25134d376e4e98dd9136e26b44d789d1138a217c4e14dd99f26268c4d08de71f2f38844c34f939c42388c4c64e219c423e4c7cb8dd91bb63e546f24f979a6225627c9cf8112d13e567ca8f93100a249c23a89289f2b20444048929009e249a7c9c9271e8224a27c8cae31b722b927c7cb1d1b6e2c7a7c6cb2b046e2cb27c5cf8b100a2f5c1988bd49f172f547628bd69e4f30c47938c329d5b3ab462983f118a13ab675688189c3b31cc6e08c749f1331ec6e18c7c9c4b388c4c88e251f0237844b64e239c463e246988e1c9f133e044b54d3192a6202c4aa8d311d02200a6fccb111bf2205410c8b0e9f0f066c4064f8590161ebc2b185d69f0720240b980411ce53a8640c8ea11d121e6a7c0c9631b8a25927bfc9c3138a150429d8da69efb2d745b78b7116c62d945ab888716993dee409827b03fe0ab27bcc80902ca33840b34f779b4e3dd66d98da49ee720643d785b30f453dc6109823b03f13dbe1f8878f07c93db62ee880a9ed7158c2ee4f698ef21d8a7b3cc1706f230627b2c6a91b4d3d8e362849509213d864028f4b1ebf134c26a8da29ebb12646d586c509523ad27adcd811afa204c7ac88cb0dd13d6637188129eaf17544054f5584e609ac6d24f53810236927a8c8190f36232c3d14e01851e38027a7c1a510193d361f0881899ef0aec67b82be9e97201428e8f371e93149c6d34f4784a632d41b3835f19fe33a46d24f45817a109c17a4f438a02200a7a0c04d10113cfe1d1833906bd3cf61b983751b493cee05480ad1b413ce61a483471b413cde402851d1a9e146a79ace4b04993cce37288129e630fbc19b83e69e5f14f429f88249e5b1dac3b387650ed2369c29b853910493cae60b876d18313ca638187051b4d3c9e1d288169e4b0cf41c84f23953206c454d4cf58b46169c4124ecb9012204476583bd1d62096c0b28cf519c23692744c6d51d113c8640785810b9218a278fc7c70f96205473f880c9e3b31642038c5a9d5b31446298ead0f66204a78dc80f0c9a170c3164f198c7a18a278bc86502d13c560dc862c9e271dbc3b988249e233a743cd4f0f84ba2042786ca4d14c53c2e294852b1d813c26399871e9def20542b78ef69e0f22942914f0581f22012781c81706820ecc7754f018dd6204a77fc3b51dd53a8e3e08ea29dfb07044074efb86fe208a77cc8091d36219c7394ef7902a1f247348ef58eba23143b04ef3900a07a407d4ef18b02156c2a94eef902e0e3c44983929ddb141c2878e649dd70e3c40b4ee9988236f46214ee790d60702772cba7059a2ea2771cc1718321de43bd8da69dc320140f680fa9dbf09f41f04edd8f3e230c3d24edb85ea222c1784dc5811637144024ed997022e4a76bcbe11b762f8a764cc5d1d913b563998ed385220bc2768c5f710193b3e19b83dc9d9b203c27187e70c593b2e40883bd04b936fe6df8c669d9336fc6324eb39d66204a763c7670eca2092762c739065a2042761c4d909f93b063e187bf10493afe3af88149d7b200c31e84d709f93aee3e4856d0eb13ae63f287c30ca21fc275bc8150eb623543af4eb589a61242759c2a910f20aaa758c809077a39ca757cc1706ee3062756cc5107f2314a755c701104936fe6308dbf18c53aa62e585c91b453a9e734879a9d3b1b4474e4ea58c56230c3184ea38f8a2092750c5c70b8a368a74bce9710053a7e44682f29d3b1b3c6d14e9b82da202274ccd571ada369a74bc4fb115e13e26fbcdf710293a561b1887906c93a4e54c81a915353a4613c82f89d1f070c4074e8d902a39a47044e8b837e203a6bdcd7b1b453a263698da29d0f36fc2074e85866e0cf470488189d070f7c40c4e8180f212844094e7f901204b41da8df09cc708e47314e6180e639843d888129cfb36b42df85590aa539ee3d8879c9cf3048c73a4e77838e21bc0e14e7585960b1c6d24e7382ce2022738c8190f521efc7354e6f8d3e23143514e6d8f621ed41524e6b90321e8c467879e9cd31d2c3a68da29ccf13fc4014e658a06200a731c2311b41398603a85d69cbf03f407f8da49cbb0ffc1ed4e5b8d6a1ae46d14e5985320a5c6d04e578d4220426c3c8130dca361c3734e5587e6175a729c28705063682728c803062201cc0704e4f8466380a726c28d05163682725c26104ce3692659cdab100a01bc0388da5196632e407d4e499906324a6facdf515f9391e6fa8afa9c8b) (ReplayFast.packedGroup 6 0x2dca86acb6116e5434e5af8b74a1a32d845ba50cf9c562d226facac11be943365618df4a1972a5c55550c9952a2aaa863ca97155943165358a7e9f273e4c52d50c39f262962710c9b31c7138be7178e21131138be4c2899e9c9331ac7244e2d98d2392271bcc6b18dd38fe6348c6ea18343045214ddba18229027c9d0c11f26291271dce3b145143068608ddb1c7e38dc7168e2f13e5430671d8a2ca17f38ec5154e4998da39226dfcc5f1b7d3ab66278eac9fb331347ec4ee9985e3ba285ecc2d1dd138666158e189f1730a470c4dcf97a6373a70dcbd11c353b5e5e78ed71f162f6a76bced717cd3f065a88df99f1a2cea715cb0d1c5538ce5858e329c6b2c2471a4f8f960a38f27c6ce411f1a3e3c5818df916253e3e7c78b209f1b3e345974df595a637d2723cad11c8d39165678e449f232b2c7214e41a17639047c88ac91f822b627c8cf9115cd42ee55990b9953a42de54390b594e242ce53090b1949638a651b8e319f2a288a71cc9c91f013e567938f951c7238c44f589c71c513e565098a149e4f26c470ec9851335387e48c8e1e9f13245c70f4e499c923e2470e8c789f133e246404e499c923c9c70e8c769e4f3e2463f4ee99dd230fc7938c369dd33ba46234e199c3230f47938c349c333ba46224dcf9b9e3e2c5ef4dcf9dae2faa70dce1b1f162f7270dced717d134c66988f8b17b134c676b8be49c5738ac6988df9163534c67c78b289c573e3459b4e339c6638ac6fc8b189c573e3c5934e339f1a2cd271ace351c6637e458b4e339f1e2c9271acf8d166538f671e8e351bf22c5271acf8f164538f67c68b309beb37d471e8fc115c138f67c88aee9c8f391c71e8fc115bd38f67c88aec9c8b391471e8fc115b938f67c88aea9c87390c71e8fc115b538f67c88ae89c7738ec71e8e2d13de38d271dca1314313e067c08e3b1c6638ac4f64f819426285a70fce1f1f0234c470d8dcf1c323e52857c469006e200a856cc391f7230ea855cbcb06122f22762cec506622012854cdad0252047a7b4c8150cea3da2853cdaf0d2619e433550a5852a0c8c7d04fb38f5e1ed43d88fb306cd3dc66d78f70a14736ac04f808300dd3e8e3d78fa29ec736ac7b150a19b56134c7b1509f817a06140f1842703913cb66d5808700dd3cbe3b287671e5e3cb276acec51da93ae66d58eb49d0b0cd47424dc39b863ae284ecf990cad3e7e7cf8816a1370ee46e18325083a10da84ccccf198e0af284bc2c3108e0af284ac80309fa22a47324cff9016177c45585dc99f733ec67f83629d4b3a9440750939b660272848c3e31031423e1ed8818a11b0f9440c508b86de2052844c5f51019421e2ed880aa10b176440550838bbe202a840c5f3101941fe2ce8806a0fb0a94409507b9b5e19aa83ccdbd0f1541de3ad8814a0eb1d8c40a50739b6e1a42838c759102941be3b08814a0db1a6c4084dc19b8210ca835c4fb100541a627e8802a0cf18b440750658c52203a831cdb309a141866d781f8a0bf371440084baa0bb1b9c4094dbb9b761cfa737ce6f1021416e3528810a0b31a7440850578d3e204282acdad023d414e1518812a0a30a9c409504f8552204a826c2ad1025412e1558812a09336d42bf50479b5601ba822c0e51005410e0708802a083038c401503f9b52009a81ec169101140ee1b88814a07336d40a2503782b2201a81ac153100d40ce6d88062a0630554403502f82ae201a816c397102d40ae1c88816a0530e5440b50278726205a812cdad0aa5408e0cf880ca0430684406501f833a20326dccdb903ed40760d1880ca037166c403501984b6204280bc79f103140563d18818a0271e6c40c50118c5e203a807c5d7101540363d28818a0171e8440c50098f3a2062803c0f3100940160788804a0070f7440c5001838a203a73bce77101d3ffe28f88049ffb36ac2484ffb8a4620127fcc51b10093fd629088049fef18c44074f978a3a20126eec62b101d3f5e313880e9c5b38b47eb89cd139e27144e18de91bba3f5c4e68de9138627144e7852d100a26bc4d9899d1f2e26046eb89829bbb200c08289ad136626747cb8dd9930202cc4c14fd79fae37644d789ad1bba37644d68ff71fae3fd47cb899f130a387c7c08d311c36373c7ca8e19122e20ec48c4ff79bb226b47eb8803133226747fa8f969bbb265c4ce8ddd1f2d3fd64c080a713053fce407863d1e413fc60a888069fdf20643e485c31ea13fb605d80b71b413fae4018639093a399a7f4c809025237c27f3c809024e05bc74d4fe58fd21f9c1784fe3900a07b402280f09fc309e473a82ae9fbf0cec6d04fdd81ee20127edc817072e22141ca4f959f2a24aa6eccdd9136d3ab67568c569fb33ab462a4fd79bb226e2698cd3112ad3e067c089669fab203404481ed1f0d3f4e40585fd0bb53f465b1826916c93f3e54c860115353f3640585fb0abe177a7e5c80b104a3e9c2ff85da9f932e9c37e8ba89f8f092c67d824c9f8b394c18182f89f8736dc6d24fc195ae3e6456a4fbf954e2aa454c8a9b151a21c45424fbd85e2214417d4fbb9006038442680de9f730efc4088783076e20527dbc2531072093a7dac20b05493ece10588129e833d0423a88049f630ed47cf4faf902639d47d6c81304f20c041564fab901620643d085e70bb53ea60b588089f4f1eac3d488249f4b09e417b4fa38f62))) (q (ReplayFast.packedGroup 6 0x20447e88b6e9d230c0c74851dfa15a30448ef90f11dd23e2c912cdbf1fb23b2490e4f938b6a202a90dc233060e3a7e74f82f4a44718dc40550c39c3e430c9118a331f12486c7c952239bb63e4a7c4d1c3143d37ce40b8bed067a2fba70fc9e713d2387c6f9880a9c3f049440350ada15a205a910d2211c3e42bc7c45221900e3e2401c8e1ea43f47fc401521d98e2392290dce3b2181420605891a09a9b202c40685fd1fa63534840513f82de44fa90cc31905f9485e8e2916d1b4948564e28105138547e68fc906ea427011402488050e662042908c30305f9372e6e5849d2095483e4539068a31f2034255918ea41b14a429588249e6712747994e139b9612747595205a40a229c7094f4b900a369c2388f4aa417201429284ab1ffd4826014803f207d481e1da83989d7312c475c4e13901617ec7095205901617ec2b08f6ca407200c294863f1cc948063228e8e9adb403c6b69086a31b202c320918ca3ff0c4c3968812a3fb00bc81f51fb8cf2368a8fccd8320e147de1fd83e907cd47d640781cf1d1d47ce40b91f1874640aa8f7c23d23db0c7c7de51eb88e220240f48804a3d337341fa904ca33f2df45c88b9f233d47968f2880ca3cf1d0480b51e58f9245ca8f1c80f03c23a2a8f0cc1121e246648efcc1f18423abc6048c0ca3bb08d411791b4a3b709cc12451d9948e060c52451d79532180c54d51d5946a42e28e9c3a923a13a1e1fa8e86a3a30fdc6e051cf97163e065cd8bac9bd3202c84288b5210d38be7178de91f01473603b9130a3972dac8e4cb4116ad471e52385a114914716409807705963aca8e1ca4702ee29228e0cba705ba2ea28dfc8071b4a44c4018916ea37b2ff460651bb900a022480251b994de29da8dbca990c0a2a6a794cba71e522ea28dac185030e36828d9c5591b4546c66b48d711d6d46be54c8609153546b62aa9024a33f438c82090e51782439c70d919ea34f17e48d35173901a17ec8b951ab938a270c08881131b4935be6b78f6ca35320140f49004a34f17fc41251a5973e2ec28d1caff041a2c028a0c049228134166828822a3430c0c179519fa1d62fd48cc919d9802466e6078c1ea33342f47c58dbf1fb238fc7648e2ca32f17f46d3519585ee220c179519394ee2a328c8c817076a3baa8c7c5fd210146362af900ea317124c7fe51899ae235ac844518790061274320906aa30b1ef41fc88129aa7403c6a98f6ca3071abc3558824a303200c29284971ccd3b46768880ca2ff02ac0578da0a2fb18dc8b18632a2f73ee481351798e421c9c7634f659eca182430591789ecb181c305860d0c123d9441251798d5a369a8bbcfb9077a41b2810c3a7006a092a811d02310ca40828bac18f031a44828a1d1431f5145ce2b69088a2e33ee4813514787de451a8b7c807206a218481b516d90260824163904ca2d70cf481551699fae22ec83351678646029417e51659e6e3e5c6a391529deb3bd440a51638b0616046d15161849a21dc128515f9b6a39d2896cfed225945766a88d571ffd384e2b09084a29b204c8a68e12a0bb1d0c3a28da29ab7204c24d90871ab641728adc3a120553b4625585fd1da222e4840515987f20fbc8055129816244a28abc3ff080e404a8aac17902fe39d2854c1852151454e3b4876b1b4d45463d79008a29f0f3c8a3514d80f2452e6e58802a2933e640f090669e9f204c105835f06ce33a47d7501d901a40744258f4e9e2f202478b8e72a28f0fe48045145846602bc8914fdf86723f7a8a1c1df03de208a8a0c02b015e40fa89fc123205d394631d8639100602ac728513d831e06346d0513b805e44aa89cc20320c144de324863520cd44d60b781731ce944ce0949054a26305bc0b98da4a25f02f4896c32305f944ae10583ad049544a60f081cf0391449e403803302e640c2892c3a11e49448e016903ea24309041218da0a23f1d1c3a48da2a23b16cc405511b8e4a0c4c409504197622ecc7728b9b170a2e2a822c803208a210c8205119874208ac814511797f6302a698cbf1179a34c288acbab1775444e5c48b9ca2232e245cc510f96ce2dea7c6cf8d16a5443659e8b529f1f2cf45ac4f919f223e3a885ca9f156937be54f8abaa16742c454450bb94e62a22721ca73151d38a67148a629f2b3e5451f4e41944a28fa71ecf95147142e65128a389f8337e47e08b689bf33e346fc8b549f1b3e3485c8e3d1c822c1a7c6cf8d167d42e685c8e4321762b3285cd0b721722ada85bd0b5216e2a8285ad0b1216a2a2a858d0b1216629d2858ce2921622992714ce311c52293a718cf951c6228ea726cdab193639346f74f959c723e5451351099b5602a4039818700dd3dde13986a70d6209ac7bb4eb58da2124c6d585c109663ad277bcd1d1a323bda778cdad0e92172477851078cbe12fa882c73b08d9440e39d8480a2031e1423f50ff8fb21f5a87ec7d90b9d43ee3ec84bca1f31fb432c50f78fda16aa87ac7ed08f543ce3f585689d5b1fac2a24e1d8fd61292793c3c30079388621682769c5f38bc7104f819c5e26cc7c08f27139538e67178e391c3a26d2774cee91d5942f685e8eaca1e3305461250ef98263092876cc15184543ae6098c22a1d32fdc60350e797ee3012872cbc51b9d438e5d28bb6a1c32e8c5db50df974a2ed286ecba31769436e5c08b94a1b32e0c5c950d796be) (q (ReplayFast.packedGroup 6 0x497e7198b449daf3b5c92f4e1b9786386a97fc0c125fd4cc66eb84db10094cbe6eb84ef10094cb6996880b0c8a0764401532d900e190c4054ecb9bae13b440252a3a5463b2a7c9c8191f2649ba6adcd5b10154a7635e929ca5674acc40b52a5a30a4a9295dd185257544fe89f8806a6570c7c11482f8a45f48bc40b51e7a3ce2062924d24910314816902880aa40318e49004f9789ae19242948f96a26f44dc407532990321eb43a0879ca233446440b51238472448a8adc8170466456a726cc951c994c9e3538f550d624782949c38325253dc619c827b04063dc2787cf0f101d474e18791d2a2d345a440753258b6e15642c090249c2f083470b4e41a17e3902991d00b0856205a990c80500fa3f7298fc1e310194c763e3900ca6371ec480553198f96402a98bc5bb20114c5606182f2a53b1f9c94e531390321ec42df8e6aa6231564807530f90321adc3e391e6a61b202c24e930b8c823e12984c8171cc64c1e1d0902aa60b2f0470d5303809240fa980c3af1b814bfe0618da0a5fb42bc12552fb8aba4092969c80b25a6403a97cc32705f94bde0609046a5eb02d405c8da09baf02cc6eb8802a5e720147ee883f1e094bc687290e6a5df3cac40a4f419e822022976cbad25d7497c5de8ed6a5d3291c67a8a48a5cf041c2968804a047408c40652e59006399c4518f42a5c70ed440a52e1994e32944e289c32356041c401923b100937766ee88c120c94b7e7578ee310294b765b1827116c934c65b1888716c9445688a8d30a1232064801888f21213fe640287331ff14b6e39987230e3d40de4039037107a40ba96cc80f1fae22c480852d7820a14ec4015185a30a202a96ac5b1096a462a967c4df092616c496752d3917a3d5a81dccfd1b4933e64068a831f9e489e5468aa2a42b200c4cc9214a33b49748ce4f7d9efa489a749c17302b53cce3d88f329e473c8c7498822a117422c67c903aa5a31b243668da2a59f1b3425a8ffca593325411c802d25914b36016824a9f7f2aa47df8a8315194b2e13e83ff1e613c3e800884f1d15374e4088dd310f63c3a964cda11e7640fa8dbc4651bbd475e8eb91b71b4d4b1e88d919e9df7305c60c8f671df54b1654c925315354b0e40381cf20694b06127887504993ed688d87231f6a204a95fc1250aca201a95ec09f01423682949c377070220546d2877925254aee3d892a4a5732ec460f8bc1181e386c95bd25d18014ad643a904ea5670ef488c52b1902a0ed481d52af89e613c46d152ada00a213480352ab901e13cc94f50979bee425a954c2bf10f60af2953c813209a210c82852a59026082c9524f19901e458c78c52a590260c44826529f9a36345c94f880ea517202494592a39022202402183bd1e1e32ec75852a18c72452e24e906a9d033a048a55297900e0e9c94b529f8c6e458c832529d8b761ec43d3529b8b861f243d352999b620b5c6d25297806a3fc279ac22b1e694a563d8900ea52736c46d3529184163d1a947c7af0f4d4a361de8810a07b202481e883f1f514a2e0258ecaa5130c4481052878622499a93cd27910154a162758804a5071d043e387a6a503419c7cc8e9aa4ff201c0929030a4fb18dc31d9034a4f7022480352798b763e126fdcdfb1992401293bc4f31d1149b69368caf19ee369293acb4d16da49ce59c910ca32b0c0c1449194a4e33e4c0c5880ca4df1f24809526d900a03f403f8fdca3eb203c21380b123e9397640c81891cb949ae13c80b1063e48427a4c5251e9149a61058e6ca4cf082c1d0824aa4cb20147cb88ad1fe942de0808103104534066808da49d9f20641f78ece9e83013c7a088109c77200c26d8e669d4f20643e48ea6a42b38bc71c92151359467e124888104a137ce4099053111241f28f0cdb51b4d3a4674888851f4942b685691e0a15742b48558df316e22dfc5b5919e9c3f387c51a8809100e28848e18e3b147a29428ccd0ad2331439685590e49a6337cc8558d309daf42ac76b50bf9c3e42fa7c8d1a31f2138d68d18e34a443387c91090b7157538ce8d18e32a19f468c8674ddb9c3e376a931ce1f1c753e569108e1f1f29430670f90c09bf3387c8d192211bf13e369108e1f23463e32859ce1f244242ca85ace1f244242d27e0d2211c3e468c7e08b7a9c7b488470f8e3ca4c3488470f90b7156938a670f92211c5138c670f92211c6138e670f92211c7138be70f92211c5d42c670f922121622a3a862d0c3218942f685690bc9dd342b47744e19a15a38627c5d0ad1f1543a66f990e8a1cf37cc8734e1ba156386a6e7d0ab178e373a92fcdf317e549766f98bf4a4b713742708da2a4b3204c105830104f241f292bc80f102e109c1d082331dfa40ac06080c31fbd49567df8a6d14ed494e30586091b4d494618f82f0a49f20546d391530cea3afa6fbc2191bed493636186c51b45492e1da812b1be149263e491e78f5a479a923c81304f239d4759524596c63ddc5b24f338e463cca921c2d105b2208a740ce811015490611782351b4148fe40c85c30f96404a7d2c3031f4948f640983031d6548ee4e2852d138537664c089831bb2136c401523990262e1c77291cea46f109c7275235901e170c4078f1b0c9a22ec3135233901e07848005231a442387c51a8e28a45f0e9c8158897204d48b61318265104548ae40b83a7205148a60968fa8a44f) (ReplayFast.packedGroup 6 0x500c7144e2f9bb238ba786d4031e1942c6a018dd921614316a0190c4a187500c8618a6b150136fe78e8dbe9d933c74764543da6c62df2a1dd40314d150e6a018a66a86f4d8c5bf53e9a7d2094aa14c6391fd650a484a54358ade41c29bbcdeb26ed50ce33d9074a0072064846886d200550c66c39404a85f0bcc42b82faa7d347fc9f451978bf6465aa16c07d200d50ae24e863909ae3d247328feb28534fb4a13d1ff049541560909054a6ef421c67f918526ed5096017939ca8474afc8074ed386463b4a682c3631a0a50861af8d0b06c53f0618390209bf3500c9b18dd91bf2443ca058fc0a44b3c747749224a25346d4894541f84fa4daaa0ece75102537be6f79364a837201c01a9416a83320643d79316a82f201c0909415875a3fc2a09d3990d7a412aa08ccd1197240eaa07c3ad0491503640c86bd2635502e5a68d31169d3c7678e940b102a31643e88c5a9e3b3c74406540b98b2101462d4fbf95263efaa04cf99036e419a715d1551c5637326b7c3ef103246148a388d5201535c66b88d6ea80f18040d7880ca36711948d95405a01e3a648435133824244caa01ca5d24e2297aa00c817074e40aa92ac80d150a2a4492a53ff81620c1c17953cd90320a441ff8819279a423a9a3cbad268d3cd60198f34a7fb3f7c81553fb864620129fcd2b7181d4fde34986951b454fd69f6824aa59b0c4496653f3841637829f8d10d27df442c7c853eb84164faa9f6d0af0072201a884c08704fe44228e9c1d123a54fae1f78366a7d300e483553e783a237329f2cce319de40729f1c20b04a54f867ef902aa22b444488a53df8582212c1615215901e109c90a53dd953206b454d53db85f2221417b53d9901e109c91953d7824640c29eac327014a0bd29e9c0a505f141ee40b83370842456a968cda325a241ea9a8c3ff1fa9406640883bd047a40626ebc33b1fd9485640780bd23c538c66ec8805135a48ec7184e399bb238e490a4dd99302260c6ec8dd710094de653c8a8d26f149c69389351101d3b7e1ff8edea7a3497c5ad53cf87de0cdc767886d21194f3644a8f4ca79716dc2dc8da2a793205c21193c49c7338e4717923b135d4f1e25b86f6a78b0e9c81353c3a65a183c86353c185f6216c17c51079d7e231c8374d519aa217ac6ca905f0fa6441c3ed53bf841a082c79953bd9e86399c9728039265a3fc29ddc80700563fc28f0c2d70e064782822c80301fe41129dcd2bf21053d565b18f5516c94ede9b28aa315714ed65b193b3a64e2d929d8c27b1b413ade6e88eb69f0f336c7c35347a5d62ff2806d00d2025391e91c92ea9e673ccc4094e4582420d7a667d07d199e41329b2d3651c8937d69b290cb152637d455390cf157a435c7238ed924be43745ad92f116de43ac5bf934723313e469b28f90a75f4d9472350cda6ca43329d6d3651be937e69b28df89f1b4d947c64fc1a6ca3f02806c8bf20194b6e26c92daa757204c6d28e75040a412a8f0d1e11b493ff67408ffd0b82202a9d4c3a1102d4e9e9d392530bf640729d3cda724a617f480e53a5841e41829d1c2bf057a3b146fb905aa4273d04024921320ad4e866708cdf205d42b660488152346303c85690f117fa46645fc8f2b183d4c46405849d26214e7e40781e11d154e7605d8045207d4736826904f040a47329cdc3ed1b814116401803120894e6614086c110254e5e40b8335272b0e8c8144cc3998633147c35393860209e417e5391902a1f242b791f8a71f20643d886b7202d4e3611e919d877a3bba86ccb4116ba3df48688b7f21b22e3c86e8b9f25e22ec48759305233a46627becb5d1ef94e2e2ac927e9cf7206435e8e7aa71320643f386cb202548765c58ba121c64bc487590bd1b7e48747648fd91f16307c60792b7260a4e1e5d890411f922e5a8dccaa71f7e3f3c8dc5385867a205a9c1d25310154e0640b83a7205548ce4079233109e478a9bfca470b4a29229bed1af10154dee5b186b116c94de65528a6d217541de40a907111a241da9b0cc1718321dec9b0537786be4afe95f880aa6eb37841d0937399d20d9a9b8d32d201d4a6e3f3929aa6df16fc2e08da2a6db15bc812536b852a404a9b4d18507de40529b3c5370a7a3b8a9b2cac7265a2b12860d0c1146a28f29b1cb79052a2dda9b0cc17252630629afc80b0f5e403a9aec80b0b761ec424e92bf0c72403a9adc28523414d6629785351b4d4d5e26b88049a97352c6b18da2a6ab46141e59014a6a70e84100824a9f77200c18880351f75393695e8e4ca6a316f4405534f89ce13a46d1534d9022012c1939018a69705d40b88822995f20141918caea6930c041058cb4a623202c3d886410b7e4c429a3cb8f183e2e7c6078bb1260a4ada99dc279063e4cea9a2c80f0162073c773c80f1dce3a3a99dc22926753ffe32684d71ffd4d0e26b8632a6832eb45d78fc9172e4442755c6ff1d554cfe7408e64a67b393c409533b86020bea99cc0b124354cde1a1834525fd4cd660d8e189c5705ec0c08e74a18f203c77e88552001432e86590c715322a6c5488a8510e22a0a874c80b0f5e354a71ac0b124bb3b2c832514390120b24162913522854396872925c9b9f373c92e50e79b9e439a722ce451c69376e6ed8a54a183430452b525da4ba43a28d1d25d18053b5e76b8bab177d38ce71991a31c562d2a999ce33168d)))) (q (q (ReplayFast.packedGroup 6 0x205a7ffcfff1009453e9c2914e9a9749c42e65503aa06203a899c33f226553c620994f0a91b1d14a4654478926511a9e1d271278550267659408a20f441c40a524ba49620227cbcf97100938367a08e0c9c2b4afc70a50d9a1b248e269dcd3b1a95541ea838f90a35705848b754f7806a0c1ca7b5359938a270c9ac91aaa897512c60c4dbb9e5e36ec763550da65a073c8325425846a5092a38c80d100a0c8c04494711fc644f2712ce25101551c64028323101a20140f6808928e24d428edc03323b549869308f90a7d34fa4401550b86fa0dec6d25493a926305aa16c80525ce50b281cc1a7207134161828d04a6cb16b431953e9a7d2093aa7dd4fb26f148869109364a5434a8440154c3973e530aa84cf1320e9466e875919a9e1b3c34721550794da4982a82c6ed0dde41da7c0cf811c3540be81788372061387e70f9438a87b2db4a1e550389ae1934a6655019f324042a7fc291084a52daa0dc807039e506aa7ecb4129a953eea758aa29a1b0c1c12a4d119a22343441154f984f20c0417c54f79c960952920d24123f953d61b3886106c153c61d583eb29e153ce0f481c8a9e30c2c0eb8dc0a9df270ca4fc10d293d53b68cb85e70bc647e28b9ced122e6369a703ce07100953ae7e78a84a39f473c8564f75982e3064771838307023dd29accdb726b139de4078f0f1cee02b47135489a91220126c1c8150cea360c83a54878cea521aa74d46117593d9654c8f651535539e8c18e56a9cb2a6454d9463835a518a9e9c32327a54ab604481ed2559493e6968d271a56493a8e7d1cf25d5528e54c8a9b258a06bc0d68fc29e57303c8ef90f117fa2fe479594a2a9c7357c80754e1a60a4adc8ef548f82e2523aa6fd1a3181d537676584d727f63e82a6dd3ed20d538467a08e10a68f2d8c3558b64a43b48745c59041182e30645cd930507061dec95b9299268e477aa46c5af291951165b18b6526f65112a6cc47124c9535e699906a9a8b351483552938ef64a4a93ac803093a14a431f944ea98b28844038809146a470ca624d31a87a34c493a54d596ae531a85bd0b71009534e5d38ba905a60b6c4115415900e00d4a0a4d839b16360aa68cabd275d533e19180bd1c023e82a66c5ad0c72419a783d20b1e923c1aa65c035290953265289438a98f2daca1e52c3806a4b0a703c1ed1c0d37f66fe9152a98b42e47865493a92630629d9c3231fda3e829b1cb5b21a23b6459c8b9716824d8c5ab8ba7175242ac38293b316c5530e5d89495a5e24c14a4a53b396b6434476c8b39172e2d049b18b5723824ecc85552b9972e491494c8b6f21ba50dc9788b8f21d62e7c95c54c19e1a29e2a5fc805135a48ec85854bd9e1a42eaa5dc279297339d47a951e1974e2ea48e091e0a96f0c8c05e8fa09deb15b43bd8ef49ff712ac7fd53f1a7e2443a885d10b1f2252d688693b5221d52ce5a18b56a3c31c148f054b184f24f02a57d0bb27dd52b65cd94ab96d650f45c552b9a57246627bfcdb71efd3d4e16182bf04223d4aa54cab926c9529e4cb8803100a26b491d90b2a94b2e7c871904125e24c1487592b7181e528e60f8f8b2449528640c936f1cf5527e0878822a93b02247f1549b80f6411a8e5d1cb28795266129883d04a1525e05b80852009525687592b72337466c8cc549387020e0c6d25491814a486a86ccb8d17364d0486c8bac9bb3201c1f48dd92696523e0ea9034a91b15bc97d5123808a0284891548ba69e368c2398ddea10b421c842932d289144ce0c69132a91302249564f01a21a443a6becd811afa3c02a43c6a71cad5216183824aa90719b43a8531790321ec498b53cf90320a149e74d5b9532501c54d531f901e49c42d9931f1d1546364058641231a356c6d35465a8da2234a32548196c6460c5b2547f88ce149c84a547d85220c1c8b3547b819a092aa39d45b28e551e61809290a8470d9c1b19185284551de33a86a720b13d666c28f58a16f42dc6e45475a4e20624832545d91725172a39d45d241535166a28e66a8e3058c802546f893a38963dd8e24a3972d3c4088b391fa2472aa36d1ff0e460bcaa35c72320d551a601791fd02c240c27f8c0dd01b63fc2a33cec50646482aa32d1ff0e460bd299ad0eb256e4cd2a31d4071b4951868e08da528bf2e9c16b8ba8a8bb349c6959458a417482c7a55335981e2ff460f8c0d266a489294ccba71752470494c8f28a8b7349469494589d73125475c4d839b06395a7fdcd2b1a523d247fd88a52415516640a915320ea3bd433a856d1b4d515e7a48e66a8ab361c7a44db39b66369aa29c7b11015341617f8d04a8a309e4727544fa12a4fb4a13d4271ccd494614a86bd24a1513640781cb03b64002a1fd43f221d512e3b887771049512695f902e9caf204472b88a520b5511e2d88eb8a88b1a9c6d35443901e072ca20c1dd1d1d43667728b849e3b1dc48d34f8d8c82461c764c599201d3f667ec8ec89bb30fa41f588229e8b0c8c7a25403a80637644cb8803100a26b491d8f8ca6c74d8c78e90d8a43b3c7490e50ad9e3a42b26fad3631e3a37d28efcf1d23bd42ae9b18f1d215548c6a018dd92461466678e9198a21f4d8c88752219bb2500c91050dba6c6436a76cd3631db13e566ec8f94a87f3764a018f8ca1673764a0190b2a16b3764a0190b49c7b376471e52619bb2500c9304e299bb2) (q (ReplayFast.packedGroup 6 0x203440a88190f92202c2d987b1202e4e148ad53239012205c407880d102a20643e4880b0b661af43d893232aa549ce9f78fcf10153df65a18f7d16ae50dc93994a4a21f202c859910ea4e749cca1e510f9f9e4fba9e1c80f102e109c4048a35102e0ef41dd83b527862fe488793631012202c40b83b5102a203483d88190f9216cc3d89017270a456a9b1cab1100e470c5109263147a53244068a83218229f454891b929a2202c5368a7719f252a49998817101e0e8ca9d8bb92186432c8668b4d10223024613907b046654cc40c8c4906761adc14a92ff1c9e3e84a2182f3170a0c641828efb26c5443e88786bd20f62062887c80d20f6206440585b31012205c83d95539032201c1d1880d076a20543e487b1202e08cc79253c3900e203440b880b278616cc40c83372a654f0e9e195531016202440b83b5100e28d41de910f1f3247d44cb8e39298a201c40688171f3247d4401849d0f762044613880f240a389c403880d102e47d440187bb240a127440a8811184e203c35b82950e8251749bc8c492a6638b4a014e279032312c14d95331c5a4e141a38e8b240251747138e2526f236a472d510faaa64f0c8878819102e201c19b9532a6f3201c8e18a21101a3f3c408880f074e52dc9bc937b2a41443e4048817076a20541de8811184e2034361874128ba443c6248817100e203c6b188071012203440b83bd10220ed440a874128ba47943e4880f03d220148b991eb26725534119953310063b541eb849d1ec23bf49968e229ac75534a019532a21f1adc1da881523ca20343e48295146a0ef440391c3144252bc8fa89971c7253144068fcf1022205440794b7100a4de49bd9172a8070f5c74554af901a3f3c40391c3144228d41de8811076a205440781e9100a26b47688e2f288a53149bcd263147a53244068a83218229f454891b92186432c55894d1219a2d3486b937929524ccc5ad8b6f286e2e5c5dc880f14da52bc5a18b57298e54445cf90e320824c1499c8dcf2806443c8565553a786202440b83bd10220ed440a8807101a1aec35f86bd1192554c9388d631a7637542c393f71a6634dc2c4858b218e43dc87e88051a961ccc82b906d24ca19d47fc8d47100e05dc6c98d770b513fe67fc8f9923113fe6402873324ca351c45e8ff91e6e45942f690491b4d554e9e195531f321af440c8807101e202c40b833723e608e41188e271bca40047458803265a4cbc24e94d6aaa74f0c40486bd1032232435f86c1100e203440b83bd10220ed440a880f066e202c3dd95531a6e375482e8d6128ba423c40587bb100e0e8c1de8811101a057c8f59197210a4b0ca755553900e203c35e8819102e0cdc40587bb074640ac11b95531016201c1d183bd10220ed440a880d03d2057c4028ed10e66415c8368d7f2586200c9029550aaa7203c35e8819102e0cdc40583a32056554c40781cf046239daaa9c803093a08e41188e2720023a2c996932f29af3894a6b555189b23d2a9e1c809102e0ed440a93c3101946268008f0f265a200c24e94d6a5874b0c4034d4da2de49fc9b854d79192535c6ea508f902e0e9c407880b102a203481582390462389c8008f0f1d16423c9968803265e1f446a6849d1a8a46228a5c33b25fd4f0e83d9249103216cc40550c79016203c93890c72786073c8a58802a85750ac401554f866e4c22aa6c4231c59552e119947caa9336b47f655479a463ca2995c3072655551640b8e63270139267248816a4a34bfc92854d590222d3c7e894d4aa87170c80b5541903216cc9c7553f84f20c0ca9ec323014a4f6a8c4d06f23f246246d353fda43608cc05580af27f9514e40c85c30f92514c805553b84820ce481554af950652bc4064e4984664e026dfcdbf1c9154e67a09176a44306a46dc4f3b9cd24a6aa0dc18f031a4c226f2c80f100e3794a0d8f3aa9d7127440154c3a1ba530aa96d52d10154dde24e863926ed53bea7789c49a1b0e9c6864def9bde53ac9104d0d806a3432a9bc6391bd53c262758f08aa6b2eb470d54f3814653caa99c23328014be605292f8aa634ccc5ad552f94ee37d2851c18f214554b624e86391ad954ae0eb939aaa53390ca7d4fc184663f02a93c5ad232e1782a92ccbf1b4138b611980c101863ce49c05433902a1f1ca194e3f9c7e38b2a91d27f201d517640a945d249d54868cb924502de4212a8fccf9295151be40585b70c7251baa79c1cf29e5547671790b8aa372dbca1d5519850a545e180942ea9fb53f45c55515a98e50f49bd910d258a4fbaa57c80b14da3f3ca5755138842205a86dc7412535443e975910f21b138ce40a87cf0cf641daa52d5112949393604492f29fc73fb47f150498ac24122a34d469100d4736409831123993fee7fd8804993b326c64e8e4ca673109c99c52c99932325c96450cda19a38ca9d6d3ad1c65433e86690ce9c6f4eb48674dbf9b7e38da71fcdbf1c7d50dea1b90daaa2350dc5c8543ba86e2e3a6edcddb28754306860943aa75f2afc9d7543994a650e2a87c405102a1f44203880c9bb30fac6ec518d9b0e4632783cf071009513ea278802a7c34f8440b54dd89c60a44a6e4d839b062042763c4e329b942166f49084a7474aa49d154cda99a203aa43d4871021525ea4b8804a8ff51fc401531f8b764c7a9a8d35110193b7e76f88189f234f1440b538da71a) (ReplayFast.packedGroup 6 0x3a0493c558f8fce53bc99d4d89900a0cac80353e387424f8a6ffc811063e37fa6c0cd811b124162ac6cba121c64bc487590bd1b7e3f647c5958b983e303c95b93051dca2ec2ac4c81304f607fc8255003a30a1ebc8015587a12a39948348e81243e41f2735d271031239aaac2cdf70cf60af2ac1c8190b661f247355581900a040c18e8fdcaaff42c4a54557d8c6e4a52abdcbaf25d555e60938fa919d64072abbc80d0112408aabace812446403a947c5bb251d4dd6105937499cb337c6728e9aa52b4a544054f859f0a202a79bc6bd1026082479b5573900a4af46d080451b914fa67db93e89e6b0e9c64f8ca11e69429e27984f1214d4e869d08e74a14f39a46d18e89214d55c689a91ccaadf05bcab7522b877a08ac9154f3390261af4799556f824e3ea28a1c809228639d2ab6c3a31c8955ae3d7911f0f4d37860908de09f0b16ec31b8f8499d3021482354f5a9ea0e8c1af8ce91ce955a683e824b1d02536aab3cccf1e8d55961de9394a5071ebc9415143824e450a941c6cb2505558e40786350c8e419a6a3c809077a351aab0c3b524553f56402880d011207b47ea926c9ae3354c6b88da69fd320241de804b1fd147b618a91ec9993334466482bea56b204c95a9050a3ab42fc4048a35147a4752aafca7724aa2a4c8dc555d994a327c03f8e75057d334e6698ccd20a1424e165807f01fa424aaadc2f11f7a4cc4401555984160abaa7dc8051b423fb40238dfaa16338e485f8a3d299229e485894fb1015555e1a2834322fd523ea478806aaab0a54052830721f934161228d049cef307c912cf8b2449554621484211ea135fe40c87e70d7a402297cc30325f153ae40b83b1073a409a961c3b1204d37be85a8deea11f2a14930544ba896305aa6bc735095a1bda817d02f100d4cbe9c28337202d4de640b8335076a40b2912cee9244a3f64a778e3ea43f0c3490f51d9948e292440491d926f140066e28515200933be6778ce3203d3f5640681271fa949be40c85c324dd40f666f8ce5207937961809266a3e71f24a87880d011233da824c5c3202544b613c912ca2cb45fc181827905e54e2640c87c727113cde14a82c7254d462673a92a6a23b49c49cf911d101935de15f8ec520d9364e6708ceb203d351e0b980431e2d3fe640792ff236a4e7a9ebc8071cea44d49eb5251902e0eec7ef8fdaa3db0eac8e84d638836107c4114d4b850a4daaaa7d54f102d43f635e832327b547ae11591ea9e771ec479d536589d64d928f5d1eb21fa206440585bb1a964e1419c833b262e1b146b191ed1006135c9284d4b877a44628f6c6c323da1b1478cd1631ef9358e19c8d62a4a31b0c9288f18a80720647349402a1fb0cdc9595373a6e60d7a9b6ce6926d954068d49500a1ef157ca9351ed884e47b29b2c64d26c9431e3a08814a68719342e193429bab3d249724d3b80fe401a7b0ced921b93b560938da4aa9b45fc1794fe983da3fa28f5d4ef271945ce2b793249ac720140259385066a0cec40a8fed1fde381c4064e7b903216ec3f38e7aaa43109c8135251884e494272dc8190b76513e3d88cf8a85b2014a16944ea8071f1c7a853438c7a4d0a98cc8190b864c62716c42707314de60be8da49c4f53bc8ad531b903216ec98d54ada5d652b45d651f5a2fe0be2a80d501200952be8bf830705f9516e6718ced207947568ea948d9f1253229e1c805009607b49e15363984e3e2a6fec7650ece37f29e5c63727964192913d22729513e6e1d38f9aa3ab39048ea94389bcf19346f351ad8ad646b29e1c80506565222a29c04922893c7618f82fc9efb16ec31b9420a3db1af414a91ecaa5329b453b9529101533e680588d520114dde40280a5100a07b4044832324d9508683288b3202149760de925ca8e320147f694709a2b18e42719064a3af20643a08feea6f72d3440890d721a62d8c5b2937b16b61a9c92f91d72aa72a8c9d754ef8852205aa85c9c51386042ca8555139c5e38e44d79503133154b6a9695130842205aa85d2e12a1653baa89c8092a260ef440b5513969a544c40c86b7172e1af45dc86c30d8a20347dc95530b863124a968d15100e20248e18a831442498c86090c3102e309c1da83b1084e0e141c38429082e20546048aaf1fde1d043a68e6917f22ce47e08803132e4d7471c836328423904a648a7d1522432c8dc8e3729a2497c5ad90d1132e38e472094c91006496c5578b4d150620344058a6d26ee18e4a8194cd14ee419440289af146a193c67c8d3329de4984a5492a11efa1cac3948f1d1831544ea968fb92aa620244069513102e0ed440a842928a5542669285612a4d513e0858da4aa5b41eca965377a6ee202aa96c817101a202c40c87b11f72554c2e1880710120ed41de83a7102a20443e49323046654cc8928fef202e1f943f082950466205440593fd2a760cec40193b31d8e54b431c849d100a49d4a27852b1e9219d4a84532390321f9ca064fb99f72205aaa9c8092aa60ed440b4fc9a60a3f245d85553a0f6203caa98427102d554e4068819101616ccaa986b7052a4c8c40a87c918924f0c4038809101e205c613938d10224d8c3a0948d28ba516c92694af23ea200c24e8817074654eca998233296e0cec40292ff1e921354900944ea6c72fe440b83bb271a28d49b154a596de50daa57cf99295d554e4078817084e))) (q (q (ReplayFast.packedGroup 6 0x527491b8ecb208a108c90d549da9ba200a91bc4eb09c620144019123208a108c1d384eb100a138c40194f30322064c79c8e632055411621383a3208a08cc7925045a08a109c7659237100a135c90d8802a46f3b2c2139237101607848228625293a072484f818722420c8c76d955b10260a5472d549d839e200c26b8ecb084e48dc191949d2126073c40190451d961384213880b0c4a34846ff94511025424e92d8dad1c023b1a91bd0451032187c7658625101a1f247f7936b246e204a82acda11fbe4152822c80b0746187c278881909e639a49c484eb100a109c271880329e6073c3088ecb0c32188c3128e7b1026411484984f1103213cc7348e7b1026187c2718803039e13ac40286110c4a50647448fbb1c45424e8f690931006073c4028813208a07a440c93991d1236b479b8dad1026200c0e7880503d2543c3c687c9101a02248849581204a35747dd900ea04b409473e9449257e44fc9dd913524da3f7c6d0832f1d2a080c685934a9e6f40549b48f37211215bc40691092ae6080c19c94f4a1273a9c6b7880d2212061484991231b41424e409827b0406424c73c92a6a9eb53d49535573900a55cc6d093191cbd424e1018f3ea113204c8128e7d257e174489f93bb237e42248da90930406334a685cd0b254d3eee7408fbaa893409473e94489c1346141e69014a4930a5413c924910254c6640481ed008a3f9a6efc46f1bbd34d63e386cb0e5e19ec34a8d352632205c38f842904661f9c4078809224a38241d088169c1354848bd9177077a0ed482d94331c123d04697846f08e6362c6b588051b4e0c8c05e8d592352371437b5199ab92491298cc70f2631562e5c58ba121c64bc4875958b23314c6698c8d352be6205c119867b0e5e4e14af88dfb1e8211cc404880522b63f5c17782e9101a07b40449004a63341ec98c55f3abe61cbc33d880f2bea34dc34a8817084e0e848b8906d271a2022afac233102d57ce34a88170b06201c1d388090d9634dc33d872f22ee08cc81384211fb64e14af7880a9bf734d434a8ddf27da203c40b82330f8e1b2c6f2881320f64c6c40553198d9657bc4054fd78466203c3e386cb0b863f5c7cc880522360e8483d9013247e4c649c2918522b60bbc1748dfb20024a4437b86df102557c62139124abdf1f1c98e88bf202557b6a6395150d4e2d8a69ac4f3101e1cbc40b842704661a5433d88091a6a45dc1d09026abd712bc75586f6abd33b945d64d55901e46d49194d599ab21bec6aa88131e8609e490855e799923692af2cdd126a1578e2dd86392291578640b93c523d6201aaefc817068a3baa97cc28525f1370e3c08dc2abbb08cc9e255db84664d226e1c7371b8548a640483b524514f6e1198de4a7f73b2c26b93fb27b557669f68e64ab37135c9fd959aabaf08e489d55d587fe455c7448818a553201c091816f205d37fe40c924d262d5696ad28dfea83b329464f82950d7a50749545279a0ce20247cc804b1be140f670093b2a7eb08ac9fa545ba8b640f41ae52bda57a4bd468a8802a6db10847984efda65a18e477e4ddb9bb6291c86092631442287c4348a48a163543c3ea4e0b90064cc406250af900e42bc7054e0fa7da383a682c2471a0950a6a1488029e2f3c5c4044def9bde202aa16c52d28594ff69fe8816a84f509c40154fba9f62012aced59d101d38a671490b09a3334649b6557f9c5255faa84cd2d2a11488e9119278a3e71f1c8f94ebb9d762052ab0d561102d5596ab28816aadf55bc40450fd852a43f29cbc3b5272d4e569ca8816aa43548440b4f7d9efa203a6f3cde71009345668a880ea78b4f1440b4f9b84563e6aa95c3152a5534361198d0caa7754ec40b5533aa66205aa3bd4771021574e1d38816aba3206480a88cd20113b7676e8818a1470a34851509380ee424a8f6c1d723d948ae9158816a0033e648004ddd9bba203a8a0c23f22814976a77925ca843508440755cf860244ea98ed31d1031546621082332a313c4668d8d2110321f1c78855cd8842205aae5cca3193e4762ae4cca9194a4762ae3c80f0b7618e4a1055c58466205aae1c6d523155276a4e88049c9b393440255c1901e46d48f1528583da4a148a455bf88020ff49a553df9cea4f7aabec5592af932be4028089195d3a8640c87c91d413dbea878f6eab7b0e8465a55bb902e0ce48ad4eff902e0e849f04cf99032205c67c9009102a4e1477f55b9a30a41f27c3ccdd1f0d41268248818ab6f202c2b1936f0c824d7aadaccf9103156ce19c9308a75308dc9d4902aab6308dca0053cb901e458c9e553a583f64e92a7dc32729f54d164078427268956be16f934a9feb34ac7fa55ad883a0c9417d55ab902219cc82c86a704a53fd64028f491b4e12b47fa5081884e4202ad4c5bb0f5e4052ad3c427266e481aad2c23d10213f4e7e9880aa69b204411e934cab47010c739534d877a4d32ad0c805064e012c6fd50438292051c821559f90260c0c039907c9fa7125c7e9559d83c646d47454ed584060d8278bcf171f52010c76a4cb19f5232c46f8559b9d96138c17c523fa47e2062accc80f0fce16ec95593caab2f20643f386cb247f4c64469923ea617412c740930b101556562dd95938f5e405a6bfc7ad1afd564640b83a1066e40aa874c80b0b76202c2b1863721d1428e03990a2aa8720643e49542a4f3) (ReplayFast.packedGroup 6 0x10541d7939aa1a3434486a940b16b5581e40981fd2c0d42e671c90b8aa1318e424e87bb2a11581e6548ca32312204a7ded1211f79581651e94c8ac070d3460b560190263734953506184624182affd5c522cd57f611c92cca34f193c8d355fb9b4e1ac49f155f9817a4c7c405546ba8d6200a761c8031e923b0aafbd3850e8239729a9c30726a545c640b8427245d50be213942e9fff202440a8335076a0e847ed52899f1e4a22a8aca91154d4a2694495149b674dfc6d953df84f24f7a90fc1ff204154de40585bb2a6d4f169e28816a5cb200c31e92e52bb2487c126541d810250729e2c3bd04564f1283ad3851f720db483a4dc59b8a02047ff880cabeb543c1ff90149e6f049c0b78f369faf124c8074dfb806605cc81a55efabde20626a1cd4320b557c640b83b32be13c0e40b823d1e0557c611e8eeaa633202c2dd8f6ca7933d047dc8df0a51b08dc9fb928d27914e269c29389263137be5368deeabe74fb4ac354bb863e52eaa03c6db25414d56a87935499db4f749ac513f900e0eb489f4fc3a7ba3f0c962555baab6205c19c833b25fd44fe89f8806a563204c73a92b49963202473a8cb100820eec845ce2b1d35556eaad8233102d44fe89f91351cea00cc8b752299d02491a99bcfb920593dfe97091c71efe4762a0cc3a1240d33c68c283ef2ba146a6188803522553c5e7158f16a28f0fbc13e83ff07cd509eaec9426a8f70c44a3d55a3901205ccad15219902609e48b64cd39cd257baaadc1bd260d519e18f946710213a4e0198e92a60f4c1c40b4d69a7ee1cbc8364d679ace35a47b65571aae240d2accc6d30daa203c8b19598a62f20340949350a72f204c8c2820b1be555ce7348e7ca9cf08cca739573272e4c5a944d40b298d4e5e404880f0fce202c36a86d31e32201c1d38295102613ac10593972512205440195e30c720b8c38c8de526921c2c9f193ed1d2e41a47408e13248e36d4093956f1e92556c7dc9486a62f55cc40993171012539c938880f0fce13ac4058cd3253e201c1d3921904164e5c40a8d6f228e4e1417191a92521334e98b880b24e2203c3f384eb1012539c669880722d248d431b8f9919e21ebca0c93bb0ac6402c99b9385102a3db4a878385025a48a484592b1196233b46d294070102407a678ccd32ae6204c938931729ce203c3f38809100e0e8499b82e3041632d48c284eb22d23e6467851a985da333a6acd38910294c6619a881499e3204c10583a11012107420b8faf1f5a3d3c0938e2b070e3ea2669d57310264c5c404880b24e2203c3f384eb29ce48641059289100618e48338cd3228f1f9c9388813228e33c4171931899e3204c10583a705c632d47a753199026082c98c4cd384164a24401863909d64e14ab088151cd20b8c8c5849319a6499a90cd41927764e1466ed5611029539ea738808a633575c6f98cc11fbd539ea73931919ba0cd440a54e79b162042662cb572bdb531caf68b6499bb55cc4099319270a202c40787e7262e49c47388cdd09d644dc1d0820b198a0e846e187e70da61a4c33c82332b6a0c049c6917b0f56539c9f14cc5998a0ce4409820b101e13ac3f38dab0daa398c6d08301229e499c89d802d1be6201c4018e8122d218dc669918a998b3c6440395c5060209e49a495cf1f825774a758fdf10060eec0438cc51982540caf182fd243241f49238eb30566049c89f8cf1203d362e115919c99a71424aec531984660e848154e7994da202c5468e43150a53d6a8994c49b63356c6d84f199e32203a98bc18d031e398c1ea9590aae708ccab986bd101e1f9c405880f1cb6205498b938510120ed41d08fdaaae70f54ac85191866a3f6a99bd0092b6a4e1440a83b5205139de60790ed1ced49b67178e392b6f26b48918996a6531af4994555b901244d479b4cd1882e47b2657c8050e6a379a92ed2bf0ab250528fec23923f9342e6858816a85f02f47024d0b8d6e1b0c14a86c50ac6342c3a0942f08521084213880f0b7618dc8b18fef24ba5544a10906520222034a8788051f3232bc044832321fa47cc7ee82bf19a2369467f901f1ba24c9492d8307100550be361942f243e0c1c4018641093a556c4028e9708ca56da67fc1ad19fd556e35e942f060e200c32082330d860a543628323296e4294aad880f017602dc2dd916321124192a17c6bd0d860a543628233285e0bcc402926d101e16ec31b916328424cdc936880f0b764c3299bc803015602bc844cfdf1c4d49b61d086bd052a08cc179902b018603047ef4d0b9a16203c35e9339100649b48448805261a1af499c880304662054361829526de1354232918728da4cdc8c88808a113342c407926d0d7a0a54a5b4d0b9a1649b440a86bd2436555c40483b51f3d342e2dd930d100549b636186c50852109c40785bb0c6e458ca10880524da5554401526d901e16ec31b85630f5e12742eb53bb90321d04a0c4db19f9e4b144068db127ba3692945d28b1021357606980cf1be54096056802d26053cde4048fa910823a6a6d9d1c71b6647626e0c1d31b814b466d1867725a1344e19194f89a1f202c3d8849d210d33c66788d0f1a26208a9ccc8130606491a91bd23710313eee88f9418a12739a49c4509f84fa402291bd11f0f5e5742822d045102a109c1d193789c5b08cc71653ff84664ffaa4ec3b10776208a822d0450846)) (q (ReplayFast.packedGroup 6 0x4a5266ed3851cd2337266bd4d127594a5694a93aca37346e4a68518994fa4952952d2a5219e46245109263218229b453d8e1f2abd4a968c48a2124c6430486190cb14da29ea8c4d189146a376a8c4d0c314da29ec8658e37219e2ac4557955f23122abc9528ab0a313462466b88192ad602c49ce9343101228d48ea85810b06205c9368e2f084e08cc4d694f3102e08cc21385831032170c31e8a490b1e202ca8a90d52b76464477f91b5102a36ac0418e611d4e0a5497b54f3a99228f49318a1f22e23c94a7988151f263fbc14a8e8926794e764d78e2f23a946264068a8515222a9c404880b23124dfca648817273a08cc2138307146a28f49318a1f22ce44a28c4c9ad1c5e475266bc817084a552c4d68e2f23a94a968ea8e2f135a4a943f39339102d4a9640c94ef2a96205a9cec02d046a4e72ab5c9991c72475294dce2f217d459e14791669f8729f453c8fbeaa2b20345418fcf2a294dfe6ad95cb26fe3f0a68cc5ad1a3a16042ac8d189f6f081c7db5277a18629f486551b994fa2a448dc52af9506203486190c921963f3c5378a7aa18f57d420190c6a9c7202cae3849d0c72538a8b9d4c7287a4914ae49506a4e742d4939502d969a2d5ca6a52d9884e53bc96c53d5847a4f526b5c3351ad63a12966c893259a3f7aa19c2791d8d35ae6b59432aa571dfc3b894329c2b4afc7d18e14a53b3ee49be54dd9d024ee2847c81304160a14ab35273a4e6423a966c20b25993cee79d880509ae200c2758ecb102e108490d4f3b902e108479d94dd10053e961918fa49e773cec409827d08424a74a8c88092246202ca95880922463cec409951909e213cc73484eb0fce0c4413e8421253a170c8168ecb22e64abc93b8daf253655ac8c292a524d245b49f98073053a0cdc1d08da126e6335c8c48e5f07ce010415982b91e0954ae40383a7006a54aca478f9b010a327403983d707a24ad416482c5293a3e7a7cdc3a7084240b479c8f9b1022429c731902aa14f13c42798e690fce170c6d69277214e4a6cab5820d230a55b279dc4211d963cec27882331da53cee94e880b08423b2c79d82331da54d0688993409e7713cc79d529da53a2022affc3032bfd4a7640b929d08423b2c1198ed2a53b40b427884f31cd24a74816881709e613c4734910d1d52203498b84e31006428c8918da0a53b204c94e880a9d5320341ff84f30fce10846d78297068e3aa41f391850f4e1af49b68812a21b138c40184f309e239a4275880d03da205c04483ff205a3b2c1eb83d107b2202c94e8813221a581c1018ee11b2637dc8304d9389e613c4734880b253a204c3f3880d19de364c093901f19ce3b5494787170e2254e2886c80d102e138c401912322793b860448e5f1dc201048c44fbd80823b82703c8050096381a816d02d10060a447638421102d40b68168fbd102e443476587c9100a3f5472c93171011396672c954f10113f563e487c72a1e3f54404502da21a0c8c4024fbd902e108488688050f9220341ec818d031e3ef481687c9101a443440b92af1b5e44f46ec88089f7b0c8c7de4dd9a2462012816c8171d961f248868805205a201ca878dd908423cc43e4880d100a33a46d68e629e633b4c2718f3119fe0f6440588d50f924c94af2880899ff1e5c40487c70f92203440281ed01122354a87880b0ab24c9431b8dd1203e33fc9bb4f31884234743e4880d0f2a1e5c3c787c32a1e204c13e8f310312202c2ac8637201e354c98c9011229a35cc25390f92139553e891880499d31e5c0c790a3053233a44098e812af940b6404881708421f2488688050f2e1e3c46a8ecb102e0e8c19b902d1b5a2034891941b2a9e00d472c93511e5a37440ae880b1d024c946a64dd99b5a203440280890b02201c4048817074607b42108337205a56041dd83b12246506c01a8e591bb20f9a886cecb09d6205c210921aaafb55f44054e03884253bc72d55299f3207848b454c5946a376c8618e1f14fa432c4cc8e39298a29e47df94d1219a435ca1b8b6f16b64ccca9494a89ca70c7c7484d31aab63b2c7525189902609f48c44ced972e48e29bec3a31fb549869f7926126fa33b2af4cb871026444caf44d7b9a9235ea6a1cd4320d93b4640685ad0c9a3b42a6ad4d51a62531a979c421259546461da9190a69b2014408934d0096381c1098fec9993201403f8cc925e5326e64d8c951ca6380aa1ed4c7287a502c8865301862e075c980561790321b4491f4eb98b8e3ae29e3c7cf278d58563e39594ac2746141f78edc9f5308cc2108398a7833b1439993c0aa73202474d95391f5158460258eb09bbf118c6ef4f3b8d7a3cea991c8191cf62354991560fa30a0fbcac18e6910313d0e4079599264a49da907d20f1e854b5e71f842b1b7d45c640b823322e14b864e289c325c24b5c9da4fdd900a0c8c7ee4d11994a327c4098301248d340e83e904b1a0634429c1cd2d27053dae40586411ed539161d688130416391418095cf1ca6559a98dc8190d6e4c6a73bd2b71ced3c961d18f249f8f00d41d3830704663f1a94ad55f29a151b640b86190c36184c24e863910321ec467c86c30d8a1af414a93ff28da4a848d99294ac1b543c1e99012a9af1beca6b547dab8a51f2b05c817278a22649154f379e6e20226fdcdfb100d55e64049579101958263a0928ea1ab0e8440b539b83a2) (ReplayFast.packedGroup 6 0x1ebc40986391bd64c647b58e81257e15748938e89275639d46d480812b1246d47c3955b293554de40c93851026138c31c820b2ab60cec19c8dcb23fa44d46d08e9b1ce60e2498c92bf2a6e461414f9583101a46d4796553790260d7467195bd1ce948ae915928ea93747f4a4d8da0a4570cdc40b528fa51e205aa6ec81304160fbc83e4f9d90260eb410583ef1f3a537483e528f9e824a3c7cc922b20f6206440984e30c720e8495a87af0e824eecac195a9101a543c7f393192a6e4afc740941d0c72204c98c855d0daa4fdc36a86d30c720e8468a8813263254dc95f855d1d02449c854948b1d1239d49d588051b52562403e92bd1b4246d4823541da24e2044a0e93aaa56b204c31c820b2632372c95f82cb058e44d48938e95256a3692915d22b2b62157c9f9855f1a2a18e47a084231cba18e4a9c4e5d9cba420c7b6880d1d0246147b7864d209e42348488dc7100a0acc0dd9000a7e720644098639263156c64088f991e8256c468a86391e82108c9f986392a714fce72e880d0c9a4fcaad8c8191a2a204c1d095b1036a18e498c92bf0ac63a547d18e931bd2384c89a92b51ce956c699b95b11032138c31c9319257e15642b18e951f4656d46f48e89092e384c6ef82cb226a369c9498e9b0cea3ada95acce31d354fce409842327e6420c7b68e81230a4ad4846909105660ae40dd9500aa73204c9f99319a1064c647409268a51f204c2718f991f7a372c10588129f7b202489a8ef89b9718e48288dcb230a421a72fcc4b1e763122651cca31942201472f80a51f793b5685d93ef16723c048cc8df899cf0a4421082faa3af41ec8eb530d8b7629b453b8809146a387c8e1930d2992266485f8a3ca0c34a6c51a8a3c9ea341ec7a84df79006265c91d8f94a2bf19d4ac2915f1e95442e78093dd1ab63d5267ecba71752470467e87050e06442a9f8cdb127e14b7e21093cea6cf4d9c96f853f2895538654694a89cef2e7c86f8bb125e24c1473b5489900a0c8ca4451139c36439c73b534197f24d0488992eb17662ff4a704d59a70a0cd46ac4d93902219e46a14ee1955e202440391c31c3e530473c94a8a0a34134953905110063a048ff863920d5581e40383a325513eee7dd8818a06705cc0219032a047408c404536d9b9e391c7955317902e0ef477550318fce489a66fd0b9297a4fbc5a688111e024b846fc508f90260fbc180908e9dfb200c7408cc11dfa3a5a882d3ef26fe541a707ce0f0b0a44142c6510d84660c1c886512d860244b2af4c311272d4d069a095e8a76309fc9d84ce199c2337c8184ea9902e40a444c9026a21b1084aa652e3a70a1d047cf92e3102d45468a88818a14f45fc90d4c9da88a3f444084f9b846646a2a6dd4a5281650daa1dd51b2876502ea058b56a253109c89452c187424f8c960911b29b53c166d08fdf2ad944a66c588089f6f09847db5167a8722022743c1ab06fa3a1a7e4d2f12156466c5cb8fc9256d4cf62338e96a7e74afc2b183ef27e53e4e9c29564a5ef4fb474b5439902e109c9c64e399c7250e451a90b89cc3203c05e81e91d1552a6536880b276e52a47e78a85297949f693e95229f17201c1d68d4ca21736c48854f4da30a1ebc7a654839b4e454ca4155cd8e82573440c5209a41239d26dfcbb91dca435c76c90dd25e243ac85e8dbf1fb23e2c60f8c0f256e4c145d88b9f2a3654c49db8301151a29dca648a3d253642fc4d6953d132d56864028327100a204440495a125153c5e78b88089dff4764a5e54f3a5d63caa936c805135a48ec71e5343a9923e247174f2ba3463caa9cece9d2bdd55ae18f8ca304224f7a78bc2cb058e3c5ab04c31f045253e27d3cfa71d8240526cfd4bd1f1242ea93dc80503da49ea90bc81304f2485a9a5d131059e0b549a54d999bde49526cdc237045620443978d42a44f203c2758f1a9a03204c13c924722da332c6d253eba7d64dcc68055c99672546ca1d924516ae57249ee8b412982489a6cec7e51b3a366c6cc8d9f1d82582294ac817066e08cc9834e2f9c5e50e451a951ca18b431494a4cd79c8637bc865925519ad538ea71880e9f2b4a6c7ca543b96e250eaa88cb712a2150de5b89436a1a32dbca885333a66643427e1d33316b9497e92f90d0a75f2a949d754a9954a52a26edcddb14f553d66ed8a7ca187376c86150c1a18229ea6f7d0c114f9390e86090c2a46348c472150bba46242ea720d23114f138e671c8e40a17f38e485f4e2f9c5e3902a24c5bf289132b61c38fdf195a39ca714ce291bdd462689288169ad74e146b54cd399a62062849d0931031506619a9418a5a34fdc96853fb89c64fea8dcd1b9101d54aea958814aafb1724abe537da6fa205ab08d611101146468c88816a33b467440b55f9884e57e29a9c24126a557fe13c95fe9b8b01fc6e24ef59dea20526bfcd7f10315076365941cab5356a440c53978f624e5a6c5cd8b102d49261489248abbb577440b5025845a4092994d32910315656aca8818aaef543cabb4d51aa1e3542806d00d10313ae63628eb8a41f483c401539b861e4e6a9c1cd252705552e210954aa54b2ce495251b989c24a7a8eac3a120514eb6ac18814aa271d04ac152af955e28d46ed880d15064abca8993ad23aa46e293bca351bb6387c93b8aaf275a53448c494f51f854ab619192aca5ab1b4496a5295a196))))) (q (q (q (ReplayFast.packedGroup 6 0x403c95f8cc7261647347329101102d331e31c907d1d02574c8279185201e4afc40982a11a2a4e6c40c84e31f323d041d6955b198e44c46db93a11cca00d4a8680d12352092492e8dc910fa33ec408919f229d47367408f991e8247328cfc4731d11574e68a863920fa4e6c27188191f323d047398fb92ba63a6c6e88ef9102a3a0440b8eb107620eec408919f0e82493c9af519f9f323d0474d8e731d02204caad919f230a0fdc1fa900f257e551401a950d02b55516732850b100a527c6e4519faab6204c1058f991e824144672820b102e3a047cc8f411cea00cc65a919f07120e2ca08956d1d2a5512663ce811e8247146638ccb1cca142c7794ce599ca338c1ae4e959b9201cc2858e64a0fb204c83e91351d6541f69cd8819272e312440984e3146a3e6431c8f4120fa34dc30a8ef91ce62abc40a8c092b6a1b5436595991d1239a470f8d5f102e309cac194f524aa0e9c75883bb0762203454294d11fce3a5473c91131d6541f640b939b10323e647a08d151ce63ee4ae993971df22054ada8e9b1ba24a3c4098eb107760ec4408907d28921d0497d924f2b52560c744880d1b5211bc2398fe724a62014abb8089236a06ec779823103fe5624a089498a0fb204c105907ca0172064ad4900b0daa447a889ce7506b2449a73ccb4d102249dc70f8a21172e2abc4098ee5170e470c51a8bf91d6644fc1fb8a6d1aa60b2c1628dcd1e4629dc9b093b503aa39e486b8997276e3b6485c953121ba52f4a8d93ef173e2d0c8168bb119da444a74ac813041641f2a24c8190daa3d0477c88151d36204c759955b07ee37340e59449270a39a423988051b92042473a8ce519c63a52a24cf411d36374477c88151032560ca24880d1d123f9c0d484731cea36e40848804a7374e6c40b4e559d0235cc8358e650e4235042858d571caa3a629cdd39b251e35cc4098de11c660fbc8274e3389c63e6431c8f411d623a6c77c8e731022374440a8fb90e5e19ec719950520ee203437987cd0dea04a48c595f71a6e4174883924f22f21c7c11984210d2e4fdca008dbb1abe0d1c3dc8d7108e251c2afbc8151a2a4bec21195f7251a441c8bc871e9cab38446db847922623ab46658542a203036494b539b90264e6c1f7904ea39b350428594051b6e44c4665955b1b91413e4099135251e35cc2718f990c723d04827904d239a3a04102906b1cca44c43908d410a16355c9738dc90a86556c2a38d15220234dc708539b9bc20e9c9478d731026138c7cc86391e823ac474d8ef91ce620446e888151f720eec1d8939b1a6e53747408e5520063dec89e93850e821d1482e8dab22d610447418d37257e164c93f93eb205e1614aec8d270b12142c7de4e839d0619342f385fd0bf6201483b8675212e369c1fd8d411cca032c85b4e839d0220546e88f41101a0ffc0948e831b42403c0ca91fd0f6e561406590771cca365c28590b0a27b204c31c84e3074e37847a08f991d62204474d8dd11d02395494790031ef639cc7dc8ef91ae6493c9f5913d0c9a41a4402513d88423a0440683ff227a3d3480750b1a13a42c487f865aa27b3a0440a8dd1227a06548fe9585019641dc75f906b1b2e45e2801c63909c6204c1d38de11e823e6475888111d363a0472a8d371ce60ec41dd8fb91df22054165829d20061d04468905d1b5645ac208838b1b9a32d4129824b204251d473a95d920d637ec7f38d8f1aae1c9c2cb8591101a469c9939078a007204c14e863909c60e9c6f08f411f323ac44088e9b1ba23a0472a8e7307620eec7dc8ef9249e4fac801838b196a408473a906f2569400e409829d059218e47408f991e8239cc7dc8e9b1ba23be46f083a720063e647a0864d20de032c98090b6a00720348078fe7200639d41c48cb4a2d74e148b5909119b2398a834d54b20df20546b984e30c72193c2f394ed20de35048bc90689cab34dc72a92bf0b26157493f93eb205e5764693850b1c2243d42c48584a8eb35cc67981d520d639943908d410a16355c2a18e112202151a9cdcf991e8239cc1d883bb1f723be440a8e9b1ba23ac44088de1074e4a3c40984e30c7234549cd842329ba3a04a3a829f1caa32cc9f5880d2bee493aa3ace810846204c9cd8f991e8239cc1d883bb1f723be440a8e9b1ba23ac440883a728ea3a04211881327360e9c1648dcd03964dd46fd547599662034afb94751dbe493c9afd3eb26bd32ce40a8f991e8219342f3880520ee19d484b91972ab60fec6a090b71cc94fae95f8563116e49fc81795d927433504a024dfb9bf64e8297dc74525f54dd67cc8f8526ea20343268601100a36e4080949f1cc94dd6a3a8ede9bc30e9c40984e31f3218e410583ef29ba0cdc828916d1bc2333c9ba8e812ace4fac7318033197e01cc6608cbd281e39942858cb2a457357c7444fbda1ea3842947c8171e8218e47cc84e3251e34dc7de8815245637ac409881927763a246af93189bd73d047cc928f1a6e138c7de8815245618e46f58e8129b948ae1d3881309c618e41058dcb1f3a4e1419b88192632206495f85931abe449c7448e7524de4ad67f3880c9f3b0e9c40986391f3a206498c859325693ef64098f991df244d41058dcaa51f4a3c40a8f411f32204c2718fbd0416372a947d28f2456205c40c93851a2a3e647a083a12a6e4eecad4950f0f923e647a0880d1fce) (q (ReplayFast.packedGroup 6 0x34e42718fbb0a22570c7cc88171e8219344068e7f102a3be440385170a164f2c38c8d391cd24efa9e5c81709c61f9c4068e7f102a39a411b86391e4256649e593f72baa35e440894e71e660ef41808f791ba6392c6e29023199a4e5c804842128354efe3f38817046e138c31c93bf22522044349907b294256d44099185060237cc9338e8101ae57627ddd3790e323eec9258d512646204c3f3881726f234e411b8ef9100e138c7cc86391e8256d49dd9185277e0e84aad8dc90602499c9cb92fd1aba3a046658e651e8e35d46a093851c2249bc80991031b2e42727ddd24b1aa2205c27187e726f234e477c88070c725664ada83a11f7649bc75393850926462c7d185e5257e420a7ddcef9100e138cacc8f412496205c3f38fbb277e3544ada91850c723c849918813100a4de411b8f99101a02246c483a1277e461469c823709c618e49fb83010926462c933939725fa035c83594270e4235d46a08d4f1c2211e423e8ead21f6150c82f8ccb27123d1a6c4c811077a0cac6c48f791ba64a8ca088ccb0602414a6a8c81726f208dc40a83b5102e0cd41d09028a4974de440b8421046e5642751c7270e423a8a9bccf9920f6205c7a093790c9a203473f88150a16492c4098ef9100e35448b3881108e211cc75e827920093af640b83a1041608cc18092fd1d7a4b248848fdf2001401639087270c9a203440988071f3239fc40a8d5122ce204430a86490ca220643f38639200a1b547448e691cfa15647388fa71ba21dfc74d83a11026082c40391ff0e4e1c8467a907f1bda13dc97e9487047208c48da93a721054006213915aa00b0e84409820b09c608cc1808d6f24ce4bf480292589aa30e8410588190fce138c31c9599046656d41808d6f24ce4bf49cb8279200b035cac35379902e4de421390049f7720643d785630fce138c7cc8639253e566480595b51f76365c78f8493231635442f050059df241ec40c880709c656643f38f41253e2014191900505de4de2676c3a1066a0ed46769028a00b205c1d088051f3246ec8029001101a02148c58ea7102a0cd41da8ced20514de6925881304f24de440b924b102642cc4025379902e0e8483d88190fce138c9bc88151df2492c40988071f323d04acc95b504f220642719599102e0e849bc88151026082c73982e51cda32fc8ad833b1fbe398ca794e7390321f9c40283232376456c406938524dd53ce6559266a3ab287c71791d4a16708cc180912eabdb2ce44d78805143e201ca6395ed16c62d9497090b304d61a9c6d951d594da29da94acb39135e38bc402943b2a362d049708e412a3d3ec640b83411f613c260938e9aa4971c8c77c8807102e47ac408924b1e12205c21092949e1320643f386bd1e11492e40b8f991e82201483d93231cf60c8c40a9385292e0ed4925912123a947c640b833723e13ce62108f389df3205c77c8f991e8253cc326880d1cfe2054991842125293ce64028323284a525c79c9532a9e7201477c8f991e820c8ca79881526465094a4b84211e7254caa79c80506460e9c7cc8f41076a5094a4b8fdf1fb533b69258e629df3204c13c8ef89e0b082caeb8f049df3204c1808ef8a597205c19b9564a9fb4edca7e54358daa20543e48e891cd250d29d2d3a51b41506e19b941b2595472e8e58bb119da4c14a794d3f9a7e3992a00ce6328013be677c87e71032204c73991351a5d39ce77c94ef0fce3e647a08e731d36206440b881329ba3b3cac88cd920f94a3e40c87412b51427632e909c9df3205c4098ef9226a4a3c40c8d2f9026082c1f7904ca51f18e49478d2f10263be489a8d730f5e204c1058e13209a403c1f78e230e9e3a248a84d73874e204c77c913502de4a3c9f68d2f09c618e47a0820b1d66384c826918507de403c8438d6d257e16646b991011f5620549158d6f1a2a1b543658e89239a39a46d693bd284e4d549b493f5281e1c9c39087091cc620447bb8ec1197a1dfc9d14faba01e4afc0b98f99076a39fc19a8df1101a0d8c7d58f3d06d60da436590989df3205c94793ed1a5e204c7cc8f41074e3a6c77c8dd1102a41ec40c957327761ebc3a08e89264a338493e8e810416412c8898df2aae741ec62488191f323d0473983b107763be460488151d620e9c94793ed1a5e204c51a8639041655cc30a8595155e387c93f94f5263229b4aaf94d12a463a0424985d31be6424cb07880d150a309c73c5523aae64a3c2ca93ed074e18e44098f991e823a6c670820b2a4646148b68ccf1b4a0e9caed55739026082c83d88191f323d0473983b107763be440a8e9b1ba23ac440883a7251e4fb469786391a2a55cc74093971be656d4a248e8927163db2ab9cd151026082c1d883bb074e4fb4ab99185209a4f9c1d3823325f94f9e9f39034aae72064ada927d0daa55cc74453e783964f9a83ec38b1cc63304767528fa51e138c31c907d1d02574c69b939b209e461480792bf0b2639548808816a737574c69b907d1d024e6c40c8f990c723d0477c881519ca4eec7118e8899cb3d047cc95d31df2205474d8e731a6e18e483e939b1032204c271922b102e204c10583ad1f323d048288ce504160eb47408f991e8200cc65a8249071232e4ab68e63197e3a52672cce51ce948ae74091851ade48ac80755d3a0fa3a049cd88191026138c31c8d152ba644d482791850542) (ReplayFast.packedGroup 6 0x20545cb8b87275e546c5468b9f2116472a895c8191cd234649ce4e8d902a20646698e8d1ac23a7298bc23d262d5686408823d2b413ed6180820b2c0634bc81dd3492076526299fd33f1f694ebe5368a769f772a145468fbb275d57ce142830104160fbc8d495f32255580e10583ef199d422e9db937f2951464e54291931019466659c9198a14f2d04a7a5007950a203459c93d12b9250ec8e394a916813dfea608f7f1c8146668cc8cc5238e52f28cccb3916ae3314a6391992979423e19b83a10466423aa70d4c129c134fea608f0c9a83350469f55e1877a5782665cd6f19e2359474e4ca5900a0c8c652807f1996401a680c81304f245b440283231f063de46808da49997327c6659246a997532ca14558b970e52a45a094f5198a562a784c80500fe4b9c8035379970e2d045ab94f52b1653548b991c72a0d53d67e1943a9a733fcc850554d902e553419d902aa32729b48c98d38a9ff205c1d093fca18728d486194ff0a3226b494d8a3d268653d4865864d1b322a14406850b247622cc3248651184e205c9bc8bb91f3218e47a08b3904660e8483d90cf1032312478494ef0c361f8471395bb155e4e1419d833529a2429c40a8c0924be265c71e908b23863f9c9e295dd298248a44088b4d151a50a49e8820b06aa580c5c28bf91db23c7c5cb92b9235e4edc5a08b5721562d94a4086990f7e1dd483a508b874208cc5dc8a350c72201c8458997135a4a6c51e93432476287c7208a8d100e0cd46048815074208cc59c94f5218618e424e8feb285247aca3f92e50e520834103820b06aa580c4088b4d170a2fe49e88ed9258a34b469586750d4e3c4c7948c9d20e61be46fa508b902609e4180820b2bb60bec97e94270642561c7408e1307ee422c9234f09a6f241ec40c881729fe193440685110a1622cc28c8f990c723d0473f88151e123f9c91487b11bca556cae38d3729c642826f2c63926f2205ca7f88b30a163d0428c85111e123e64326880d1fce48a473f881520f620643d88de5084e571c69b94e321413c7e40c8f1f271d37d65cb92b927ba37d2962c997135a4b146d993b7294e541c5a0928928762e2c5d090e3270f4e1ca4a547b9bca51444095229874208cc40983012352082caed9229284d3796119921b28ca3faa784cf990c9a203440b8e7f102a41ec40c83a1046622cc31c88071e12556c8dc8ff32142204c13c83010416576c6f292fd28f632aca139587215e3a0424991851e4e491c73480c7024e57d46618e0aa14320649268e5a9e133e64326880d102e39fc40a907b074208cc45986391e12206440b82332142396c3618f19084e51b2784c81329f209e4180820b28a2576c6f28321082e3c2440991c501ae4eac8458eb29e13509c7408e13248e38ac784508b824e422a680cd011a753b4e2108ed2a2eb22148ba91469d0f29b453b549f90260434085949f1b9a0ff474383f51a0153fe7a08f99100a0c8ca4b881729fe201ca129089146a26bc94d8a3d268653d4a7f8a212a3a201c8e194c11f7e3e649bc88171e823ce46248819074e2014a1282330646525c6138bb90c724f2c7ef92512aca4e5440a8c0922b620445a683b1084e105c557927729a23fbc8328d371a06206440383a7100a0c8c3d88e0326ba35e4a018ef9052a449c734880d2aa249ecafa8fe723e6579a681c813170e3b946898301041602944cb8d03101a2a0ca8f8fcf0f924ccca98928f1db22fe453694bd27de2d0ca1d902d21be2e2c9788ba12b1a4d0460b8c192a160e0c3bd9245287d340e409827910322014191863924f63f9c6818e81284e508ca1691f3251d340e4098279248e04246815423a84e508ca16837b293d3fbe40c880506463b2c27084dd237653e4734880d1fde204aa7fd379102e08cc7a08f99100a0c8ca4b863929fe3d146e2901926f22014a7f8dc50c723d047cc93792372201483d93bf1e42205c8328c49155e08cc51a89af253628f49a194f50646525c1d08ced102a30249578817100a0c8ca4b8ced102a0e841198639011246eca44927b01763f7c9288fdb22b60ec4175841705c237fc2498d791026082ca13810d23d2527a6ffcced102a0e848b18e691b5e3c446ff8da1102604a41058e9b25fa38acaea9050a55f203495795150f9253449478bf91fda124c6bc88131a26082c13c83010176029497e94271fbe35049598fdb284638445a68fb908f243cc70a91d50b263e7496985e50f22462a8eac805102e08cc4098d13014a265c5c383a1135e4754a8f93332a623b6450f8a83184e205c5dc8b392bb64a545a08f752b1a2d5caf68b8a9c2b20543e490151dea53b470a90829fdb1f2494783a104660c8c8b18e691df236bc9b5901510264614689820b06023eb405d8fed05f63f7c20b8fa326e633546585019a37241ec4089019277e0ef493c8213251653ec66d92b29e8b41ec40c54ff902e08cca7f8f45084e02f4180946d102537169bc88171e823e644028323292e53bc30b8dd32111545e13c95169ba708cc1919123017640fca7c82f527da204c8ff91869e673fb46894d798d8a396aaead355057d4efe40b8233100a0c8c76584dd237653e440688131df220549e5c8170742464277cce691fdd554e5428a8d101a554c9d7937f1f7729b4a5e4d39a9524dfc9db558b90262e1cac55379a6f241ec40c5379a6f2))) (q (ReplayFast.packedGroup 6 0x355c3f08473241a46c43be9482aaa7201c5109127238647ec71c955323c2528c40289ad1b324f44864923b0a4a433c8698a351db238a486e8b41214e2d5c5cf8bb1260a373c85692eb175a2e6c5c594c71ada3272ae4c639279a41ec40c85bb102e4e5c40a92e510263fdc68494ff132e42fc72182331dde3ee4983833b093a35041d095bb2bc22d344088b971892309c5c28bb916723024ae491c326ba47ec40289ad247611cc4528df7146a532471e8def1b32472c7fd90cb219e4f4492f8ed92986265c85f91c3100a26b46fb94c91bde205440c8dc31c86203431c85bb272e08cc89288131fee1ec4624849d170a2ee460491b125723ca469086c32142405ca2a87e10f7e556c6988aaf0b2616542f08e65240645749b394811be9530e51091271c5247847ba94c2ab9318e49e6907b103216ec40b9397102a4b944098ff71a1253fc4cb90bf1c8608cc7778fb9260e0cec24e8d412b762a1440695e1169a20448928b970f6231246138b8517722ce47a08807143e38e46f78d992196433c6e98805135a554c718923b08e64f4492f8a351db246c479490dd25e24ae436194552ab62abc96c95c916822e7c5ab8bb122e64c148e754c3a14e530a8fdd425207951561198813093a5194a2a947aa5734c446d151b18b7620542af85e123624ae440a91ad23f646c26e9cdd320793fde40c87b10d6e1f1c72d8edd270a389aa2ccfb928b146ee40281ed2375538654294e09ff739047c494c09df30cdc98352d99c722a144068f7f2115554e4d68e2f100a48ec718929ba53636648e591c3100e287c7209552a5cb342440a93cd25ca137496c881704663be483d881926764b544088b4d172e545c40289ad1ff611c494d8ee3146a28f49a19472a5b34b9426e85b91a2e342459c8815279a18e44068a85102e08cc9cb92d9172e4ceca8b9451102220144d6847124764a6caad8a35155e419c7fb8a3d268637bc92a8cd729a2497c83d88191b861f84797958aa5b318e49e692e50b72137440b93971a1241ec40c8eb525b220129cbd4ef084e419a96cc8170466545a972c3011a1220549e692e5102e08cc83d92d910222d349cb8d09102e08cc69b8ecb09ae344c4024d37902e08cc97293cd1df24494972881520f620643e49541102e4f342d68d0925b2204433d82330c720e848bd90710ade34dcaad94509a6f3fdc69b8e9d2c2609e418088170466499c9f6820b1a120bec15b9050a72f2e5c13c93fb1df2545c40289ad1ff611c494d8a351dc628f49a19473902e08cc180827927f63be4a8b89ad253637bc72782fb1d8a556c5578e431ff6206440a91251dca1f246248c271f9e2ee459c8c0922b656ec93383a127fa0cec9f68cab22f63684a398cbf17f24e5caa19407170e344453693b52a5d3be6a77842729994b6640c87c9102e08cc2d68301279a4cec1de94ef084e4b6494795031a6e20147538e691df2082c9b493e30742516c14a8ccf1c954b9668493cd0c72205c119907b103216ec97294ef084e419c76584d71a262012972d433102a342483d933b101a4b9440c85bb102e08cc5428b39279a18e4a289517100a26b491d847108e6370c94d955b146a28f45578ea520ce4d0c66b87e11bde4954a68925f2ab241ec40c88171a125144180823304f20bec40a85bb224a0adc3e3938f102e08cc180915b2b76499c759833b19565492aaccb972b163cbe1808817046609e417d8ec52a2e2014a28863929fe082c8ad95bb24ce4f8cade835106764fb465595871b4214947978087197e4964aac8fe125420b2c16682b31b6a1b84993915f20e63d2aac5cb39169a4f4440b82332a2e26b494d8a3d26865144180955b155e20147728819102a44946248c27177230245fc94ff0416456cadd926727c60e84ade8997067632ac7ba94a31c7a368465f93972b16265c71e93d1253628f49a188190b76312460488150b024de450f91c329822a349db8b4129b62d5c86e90ab25e22d949a3919b0d5e4adc9828bb1173e50ec5c3924d24ea3b0480b5379932e4f446248819181220547208a8d276e2d04a6d8b5726f242ac926927516ca4d1c80b86af1d81562e4038a2123863904a538e292a0e2a345a08f8f205a536ca8890dd2b162e7c9c35075a0ea409a972c8190b76205c9e6863910224ceca77842720ce3b2c26b880503da56826b3cd671aa6369aaf0d5e1102d3426684907b103134269e686390b763b346848427102d342631c93cd0b76138c3f38633102a41ec7a08d371a121f2486a932310263b3413c92e5209220542dd907b2646204c3f393cd0c723b3427186331a6e3d04684830104f2082c91582cb2ab6435497291492b8a46bc9a4825327263c748978e7505660ad44028ffb024e3f9c8af93272792201c82d94350b02511c9fb5049a3ca41243898e89102e35946b08233216645ec8fc920aa09341249c2915a9a1316ec99187e70c723b342718633101a452440695c5102609e418087e70b764354105934924560b141648e75024e3de474d8d0919d6455440b8d63203a52740d991d0a5cb16ec31c8ecd28722042915d22b102546be7628733237548ae759922b209956de71795b71c714ae633c9162a50716ec3f392829e3f26b4a8e8a6d2979472ea608fbaa79b205c86185bb103216b4406927108424f32845ca8d21154ebe4088fd11812) (q (ReplayFast.packedGroup 6 0x362c9c2833b2c1a3ac4a73957924ce099c7d7526786024f8a758c81723d6204c1158e071d624ec465582e524cd3ac61de880500960cac0f68f791d6249ec65b94b8ab47205c19b83bd22315846210938cac17582c40c85bb2646201cb088817077a200c31c8ecd1f32568c4068f370fce138c4098e75077a200c13c823d271a52ecab5937d1f260b8c1779157248e384c385807120d63f7c9f69302ac23205c40188072c160ef440c85bb0c723b347cc95a32646204c3f384e31e361f24402804b065658447bc9135256608ac9e2820b270a4dac70492b1209a3a0488d8e6725823c24725560bac16201a820cb9720814346868921c9f6f201c1d68fb7255200d48198e4b237e03548b05041a08243445cf540b972e438486e8b9f1dca2e1485350d1a1a2502ca884e0da76e39de99995291db239da9f8ca85169a20445cb94e1297a2d046628b572a222e7c8204cfd96722d344088ba71752517c67e870316c64fc27f1c80501120c8c7f1519b98122e5c5c5904117364c1495b90ad23364bac60b8c19175a1dec1c192989a5f0c1c9e9521d972e2e7c87092f1170a48744095603950620345a688111942531c970910eabc73ed440950d5845200cc13383010416435412a535783da4d5caf150339c9640cc6d24fb585220a5472d55f38a4a125ca135349900a0c0410582532b9e4d2413c881107de57cc7da96031a5e48642928fe72ade0b149938e0d1a0e09d47108052ab0b56144084ca99952049c80f9463210d5616ac28d76a4d70c04409509f8512427a650cb4316ae5352ab5d56b1b4953de114881304f20c1c40383ad238a4aa410594f6aae3204c40380352ae14e0e54d93831531329e6548ca71ea934966918d251939327e64f8ca11ea943de1aa83512b3d585640c87412c29577683d881910065774403881721ee0c7c8f5823d102649ac13c921123de3b2cacc914ca1ef41ec7a090f72bba201c4088803255a11c42398e35102e53fc40c8d0b10260c0c2b18637255a1ebc2dd87e72b8a4a1438c8e89201639fc77888150eaa359ca4393e29c6b4534a7f8802a29b20643f395c5229957769e295dd29fe200aa94cb39214d57767a090f710064ab4408847320f620642dd87e72b8a13ac8a686bd0da61b5474488131b5a0c0caee86372a52488c8b18ef11c6a410aaeec8190fce57148a695dd2b8a200ca75881707761af401a83a7291e47b28a6c8190f5e16ec67c4e1d9c2211e470e90e9229a3e12821d0431ba147b64098311052a47b410596011b9a504c1a88073280143de83d8803101a43dc6d590db10321ebc2dd9249100e3d041e088172b4a08f48f58eeb10264d94aab8edaa1b741ec40c881121ee11c440190db20f636ac408881721ee203440183b526ca4c5a86dd0db29fd4c5e7cf955724354d9640c8807102e11cc31b87af0b761f9c9b285811d1208cc67c4dab9b56203483d88190f5e16ec40192491b560c7c401914120f620642dd83c1102e08f498b95df2aae380490882f11afe204a924c8150e82560c92491ef102d36ae4018dab102e345c87b881108e22034326907b103216ec97187930f32463ca2c52e3a0f620643d7880d1006345c40b881925c6481caa18814a8b3577490394589b57205c68b880d20f6200c77b8815240f0e9c119921b2aae481a68bd0f7102211c483d881921b6205c1da95dca46f20642dd9617246d43de401880521ee205c052921aa1ef41ec40c85bb1afe204c13c88050646200c052830305fa08cc40b4d7f90324b8c6bf4ef790321f249475401a802205aa46d48d1c7144564098b871dca44528a9c3592829578640b822b2bc1366e33d8d9aa4c3266485c8803297a498283ad0752055436e3d7880d102a436c2398ed11d12454c77b4df1832e06646f84d2d9a4a34b487b4f639f624b929c7c8190f8e4e3a8fdc81722b60cec8fd52ada55a20129ebc8170746204c105915b06a20d5c92c8fad224e32fc9eb802f1fbd35e611995169db70c7c11e8eda9e1b3c34a5455c9a87a2e2a74dc6211e22458a6e8cf411ba23a6a972c81520f6206497288132b921b142dd87b10c724f3440b84dd272e08cc89290170f7e550c542880d2bc22d344088d790fca1f847b18d171b5634747fb8b971892309c24e8b851a122ee460494ff260e0e8484489971a8246ec40289ad24763d742838eed1bee28d4771947b285238ec9a18e3d2ab634c410383550e524a6c7fd8aaf17f22a3497485951c1d4ba64cb90bf1c8637bc8658b391b32433c92f8ed927a226b4402923b1c7a2a144038a1f25d24b648039507258a2d045cf8f8f1a5a438c64e8fc8a3773d0419180bb0a2646eaae4c81525ca204c83d88190f6216ec40b8d091e82572476584d709c220147348323237620343e495432aa24292ae4d5c920f6206440a8639279a16ec40b93970466449497288130f62550c14a95e11022127468495bb29fe4c1c7778d4106763ee49d9880508e6229492693912416155ca9355c9950a203440b823325ca204c31c93cd20f620642dd93972bc22d3440a8ff7172e1ec46248c27093a2e146848bb9167256eca7f93071dde0e844cb8d4106763ee485f8e432b922fe41aa8357284e554c40b823325ca204c31c93cd20f620642dd93972bc2204440a91250f6212746848f410ac6342c6e985e123ce396c6ce88051b2a) (ReplayFast.packedGroup 6 0x3cecabe54c1902e0e844028323102a3ed49e687b11006127411985bb100e4d7489394c126ae02247038ecb1e76138426e8ec727f6393466e90a1083a105c7a895f523e60afc664934b1b4a353481b956f19e60e1ca378d049c0f2ce4401960b279a205440394c11c0e2d345578997217e288471c925b1b3253449e88e431bde432c71b925f150a205c31c85bb07423fa4402808926ae4d7489391c30f6212746048bb9172e28d485c94e11682536c5ab940b19524f6ca8c93ed280e396a654cb852a52309c83d8c4925c241045c5921d260a2e6c5fc8dcf1e56431c9758ca929d134e640193cd0b7646e440a907b1a714b864d7880519424b84a63525b90064f3440a94c10b7618e43e48f510e9a1d2c92d94cd0bd2343aa60caaf1672265c85f8e43144238e46f790cb1c6e201c8e189af100a4f34b0588170466302440a85bb17722034a8a87c923ae53447a88c2720f62fe492f93851f2631249be8811169a54b451a93d1041642e45c294c11db24a54a8f921d16822d5cb01508ba17e28f4a468e3d1ff6422a86ac813041608cc86a8f371a8e3ebc7c993549c8f2d0c8168e46a4ef2abc4cb90bf279a16ec40186392c16205c119881304f20c0451a8a3d291a37bc40391c3144242e4a608fbf29a249dc402832329f2545c20b841d281254646248ee5170e26bc40a8bb9172e3f3c77b8bf914da3b849998ed921ba4bc4a7a88150f9249aaa7ad4f5216a52f44e289c31506039c074949f1fce50b41d88df119ed53d64098ee5170e302440a93ef168653d45cf8bb1260a40b491c92eb184e3caa6a3c279063e351c79b94b8ab432014408804b110a201419195a125460b84652557daafa4282703c817074620140f68323077a012c703949701763f7c7ed4fe9900a20447f4934c9eff204c7728b97170e42fc7218def219638dc86b8ed921ba4bc44d788051812205485c8f7f1f7e5344a8d4fe5a9de3f946eb902aaa374f44a8d8b9f17624c1495b8f2b181e4bac8789239244a531c60f8b57182e3d9c5a0950b2afd49ae40b88850852201440385bb077a3e4c0258e0924d634029e6d07b1031582e40b960b102a0cd41da83a11fb53b36a8f8e76ac17200c2718639102e582c408907b10321f9c2dd8ecd26464f34409960f2b323fccada93bb230a1eac3d483a104165264740913728b6205a89bc8050e66370c89b82332582509c8c185091cde570c9fb560fa0f620642dd932310263b945cb960b170e2abc4cb90bf100628d451e948d1bde201c8e18a21217253047df94d12c1e53843f3927726663b6486e86391d9a4f346248d151d02125c70d8d112775386e5a688110fce2ce440b8b971c35516e409820b074209e411983012bb6559c7d783390676516c1c3912ca933461492c4d118e26204c10588112b8a0c0492c8d11293235bc99387191cdd345683d88190b76200cb0787e70c723b347cc8d1509c649a4699906b1cea1c2c9dd4e75a3fe20642dd93231026138c13c88190b764c8c409820b100e1f9c40b870b1ade414473a913ea4d341ec40c85bb100618e43f392692776388c7445269900641ec40c88072c1e16ec991881304161f9c31c8ecd1f32345440b84e304f249a48ff922b1cea44fa934d06b27da4f6a970d2e12a0d3cfe40b88030c7241ac9f693da9ceb082c1d1881927b6576c385814b1cea56d46b78f3f06ba49a47828cc127c9583e5cb88172c1620445a6907b189220643f388030b764c8c4cb8a35144242e455790bf147a52346f78807238653047df94d11dee583c74084971672204c7728b8724ee497c76c90dd1c3734449b093b517f2204c7728b8727a2546c5cf8bb121ce309c40383a317f2464460490eb244a307c60792b71c3648e4a638b571dc22d02b07d07b10321f9c40184e30c7216ec68a8ecd2c162044b0785ef0bd2570cab193f71abe420aab1c80320f620642dd84e30c723b34b0785ef2b8617a4557960b0fce345478d95632646204c7728b97170e49dc4cb90bf146a28f4a468def100e470c51090b929823efca688b3924be3b6486e8f830c9e4f3440b944b1a6641ac40888032b8a1c2c38392c11d461abc82b544b90323a9c7448d5f2105583e83d88190b764c8c4098ee5172e2e1c3f3880324ee2abc4cb90bf146a28f4a468def100e470c51090b929823efca688b3924be3b6486e960b169a4f4440b8ef70746138c31c8f1b135e20145fc95631d9a193c68a8c491022547c94a8b41173e2d5c5d8960321ce48e470d92b72c1e200c2718d3320d6309c3908727289643b49128c1f23223024607560fac1e347468f95c30daa3a842f295b5270a4ee47d1560f903216ec99188130fce082c40184e30c723a9cb0782952ad30c04119870b2ad13e0e40c85bb2646204c3f38ef70416201c4028bf9146a3e6440184e30c72265c5cb8fb91f0609e48ef85ef0bd255bcae18e751b9634cc7538e891abe420a8efc811184e42fc51e948d1bde201c8e18a21217253047df94d1169a2ce49e889af100a3f3c4098ee5170e3124541951f252a2d045cf8b571762580c87392391c364adc8ef8bfd1dae44445368cde9b97200c31c906b23fe372a9b6d30526d947ae2f29082ac17205c1de880309c618e4b0591eb1026568c40c87e70b763b34acc8f992b6a4614b0688190fce49bc9c29118ac1b2034959822b0416)))) (q (q (ReplayFast.packedGroup 6 0x37bc401923b279a4f5c51a8e3d1ff63efc72190cb155e534486682791c9e50cc1808ee5170e309c3f087e5181220545dc8639172e0e84713907b04163124af992fd2116200cb05881704665304a778eb9102650cca8b8805074218e410595f3279a41ec4cb89ad1bee523413c830105f63b14ac78b4d10221f843f292e5102a2e5c326926526ce51ca845c80d150a422cac38e7717f20d4492c93db197e32ac84455879006305c9b3834b2b0d4f5e4cb90bf2c16205c11994c129de3ae44099517100a26b46fb948d1bde200c91d8a211c823efc72190cb155e53448668e31100e0e9c8e182791c9e50cc9e68ee5170e309c3f087e5181220545dc8639172e41ec9eb820b18922fe4af994e11006582c40b8233298253bc75c88132866545c4028807074e18e410595f304f24f3483d8997135a37dca46830105f63b14ac78b4d10221f843f292e5102a2e5c326926526ce51caa70d4e11cee305c60c9367070648a275cd3cd2982582c5578eb923f628d4aa18b3929de57845a68997217e28f4a468d9929a24f4466b925f1006135c31c947f150a203491d88110f62127461387e10fca205c11992e5102a16ec5dc8b970742389c83d95bb06764e14624903d135a422c5a094db16ae502cacd8e27102e0e8440184d729de578440887b1093a1f8411985bb0c7209e418093db04164bdc17d93e32bb24cbc7628f0b0efe51dc2eb855f2855566e5c290a7173e566c5fc83551a16158ca1495f3265e37f4785877d2906167c3bf90790d5e4fa412793ed2035566e40a92f12b36466c64f94c6a07b40f40228dd2a3f72abc4cb90bf1d72288471c8d9929a2335cb05881704665304a7793cd2bc2204440a8807074e54cc8e18a851006550c26b8b4d0f62127461392e50b762ee431c8b9720f656ec9ae8c4923f62ce48938e3124be4f44a708b4129b62d5ca0591e1046653bcaf083a722f6200c26b827906024f6c17d93e32bb23b14a3b8527280947865c290a7173e566c5fc83552852149c8f08bb1260a373c85692eb175a2e6c5c58cc5146a529a75cc8032c164f34a60954309ae1ec440b88150b7618e43e48eb90c9a3a94a5f91631c4e1b0c99754bf932e42fc7218a211c7237bc865960b102e08cca6094ef279a5784408881510062abcaa185bb100e0e9c8bd9533238644943e4923b169a1ec424e8c27177218e45cb907b2b764d749978c4923f6449c4d68e41146a2ce497b8fbf297e55fc71b8b8529a24dec5a090a71db22d5c5cf940b2b362fe4a84945d06aa50aaacdcc09102a2e5c978919b298e34947ba91e11ced550e3d88817102a3f96402832329de08cc1d08e2720f656ec9c2833b1fca40f414a8fe32a862032a60d4c110263b945cb8b87155e2ce44cb90bf1c864f342dd88030c72582c40b823304f20c04acd8a35147a52346f790cb1c6e568478d8d9929a2497c76c90dd150a203491d90671f32302440a8bb90742576c9f1927720f6309c6248fc310263b945cb8b87167242fc7218a35147a52346f790cb1c6e497c76c90dd1f3216ec5dc881721aa3f9c4088b4d135a38f48458b41214e2e7c5d893051b9e3cac975923914da46627e1ca1f21723f0c409820b0742419c18082790466200c28695171a26509c20e841701de3a0470992471c56049c9404fc3935a422c5a090a71f862e7c5d893051b9e3cac9d792eb247245cc1de831f04ae09647bc93dea2e72d345ab8cc522e6471c78f52779006205c119881304f20c04acd86391dca2e5c5c38b39132e42fc7218a35147a52346f790cb1c6e3664a68925f1db24374542880d1f3216ec60488151772201c51091c321aa42e44088b4d29c22d048538b9f17624c146e792770742204c1199519269149de6248fe7294e331491c92eb184e3caa7f3cf99102608cc2868d13245203bc7f355a1900a582ca608813102e08cc68980b70176545c20b841d2a3231241918aaf1672265c85f8e43279a16ec401863904f20c04acd8a35147a52346f790cb1c6e419c7cc90651dca2e1c40a8bb9172e0e849ed95db2b423f7c93b91b92052309c95983b1169a4b6462488150b7618e43e48ef717f23d3c8c28e091fa639a42498d2d201e51142c9858f143e29247bf52d99b32534492f8ed921ba4b640a78fa30b2605240a795f51fae39a2afac80d01124054afa91f32aba0afc6d28dcd19de049c81c5277902e582c11994c110262014a8b93cd0b76200c31c82790602566c8338f992b4254646248aaf1672265c85f8e43146a28f4a468def219638dc7728b87181220545dc8b97100e288493b91c321723a1c4068a851b3253847dd90d526662d048538b4d1db22d5c5cf90dd25c22ec491c930525d6373c6138f2aa5b32a144d788131dca2e1c59c8c09102a2e5c50f90b925b22d048538b57173e57b45d8936ca9832abc4018639279a530426b8f1b132e42fc2dd8a35147a523466b8b391b32534492f8a8520ce508440b923b093a302440a960b17722e5c1d08d39100e28848e1935d2172449ca708b411f86536ca058f8f102e08cc21091f09f1f312472d8c2725ee2e147c78e5b0742200c26b82330c721434a658feb212a08048ff8d3321fa55248504f8f935a541c7c794d520822e2c9828b9b1b9e3cac9758bad1752478436b8d44a5ef4f6c36d92f6a9834f34401849d102a16eca6091b91a72) (q (ReplayFast.packedGroup 6 0x54a473b8b9f182e3064a498bb107021de4ae593051b623c7c795cf2b27de4bac6509238ab330e8418885bb09d6566411995b51ade57a40398077259a4a42748d6070c6e487c2dd8eff102e582cac090a110263a448a4822b077a3df42c188151dde4acc19d88131ee2082c11583bd0622514c18f8279083a105c8bf8fc51e2e48aa850d607243e56047be85830b02205440b90a1084208ccac85607ac0e204cb0588071f36205ab03caaf2c1629b451095812c0e135c4cc8e3914ee3bfc40391c3102a539c90f8f3b09d2205c2758ecb243653bc8508a351c0655544d6951d1e1a503454292611686498c860955f29a23ed49958b4d2a62328482085bb0f5e517c5cb92a52666536c86e8bb9260a373c72f8c09184e3cac9758bad17362e2c5c286dd1975581e51092632c1629b48608817243e2054403960729ce1ebc01a83a723864a9477f85bb155e2e5c59c8f9b1f823f1c9a98b8506aa0d6c7139415224e387c86391d7261a3ed499681d728c25394aaf8a85229253445468a3524be4edc76c940b214e2d045cf8bb126ba426c7db535d90222d349ae8817243e2054a73960b100e3f041aa8e270b764ca4210948ea6bb2ee49ae9305297a373c6628b8b173643649758dad226644326d6cc09102a31246138f2a9977201cb0588170416343490f87af0b7600d47c58cbb04660c1cb0383a71b5a38949968e51252e454c1ab8fe11fb601dc0b09131228a4e92a73d60b29ce487cb058817100e3e6c4098b391442498c53690c12c0e2fe48e192a51812205477f85bb155e53bc210841d082e387c7da8c49264629dcaaf8bb929a228d49ae8f0d1f6e309c90e54e7a9fe523eb058817100e3e6c409803526a608cc1d3948f2b02205477f921f0b761f9ca7393231f6a0cdc89994f11f5247dca57831929393ede403803504660c1c1d3824d2c0e523c7db8f35063e0994916924307fa3d4a979c813060609e419b83ef25e645d40c68ce722ca44e410182b1254d3a462758e90a8bf581c5d491c128be4a6436c91bf0ac24dc29aec807074628849ae4e919d96394a9aed51d217226b44cc935d2a79560640a921f2c16205c4029581014a0c8c7488813292255547015581ab023bfcb0593c3102a487ca3e907b255551f690f85bb2c16201440a881728fa487c3f385bb2b02582c40b881528364c8c6518efea8fb204c991842128f94aae3f385bb25561d0499493bb251e566436a8f4309c61c4438b87570eaa350c70e906c994709e4651541b9dfe506c40b4ca384160e8440291230112328c9fe8d6f1e9e567c7ef541b8842506aac0c805102a3bfcb0588172b02582c4028817102a487c2dd8fdd2c16201c77f921f0b76205c40a90a32bfe20127eec8132aaa4c8c701947cab035604a488279052a380c40950a3ac16201440b91231dfe487c2dd93232266428aac0c80503da022405295811fba201cb03953d26ee0c2c06a80d32b7e45baaffd5ff100e0e8cb038805011207b4181827905d20bbc65184172732485c9bb8e4d2b023a0406791852b7e35329fec71b2b313bfe77f94c1102d5036a7784211ded3bfe406921f2c16205c77f940d27fa18dc818921b1d9602bc055908924694ff677f921f102a205c40383a7281a582c9fe87e720f6489aa06ceff243e203440a960b102e2014a4887e7281a0e84aa59158a81b205cb058807281a204c01a93daa81b582c90f88171dfe2014a4887e70b76203440a87c92a9650329aed35d1fe13bfe6048815101a487c2dd960b155e205c5cb94ef0842312477b8bf91dfe3b44a818999217e4a949138bb9060e479468c9235146a309c27384e9147a4284753948d10262e1c14a8def1dca29b48e2951514ee4d84a688ecca3cb582c40a94ef102e487c2108eff244e0c1c1198bb9254a2034a818999217e16ec32691e51da23bdc5fc8c4918123f3c5418aaf172e288470f8def14da581ca8a8a7726b25344a8f933329ee2abc77f921f0b7653bc70f8815101a205c2108ef72c1629b453b951f2a06266485f8def2a2a534432691e5100e581c9ac91c31442489c1198bb91da232745fc8c490f9230245418e032aa2309caaa93851f2626b49be8b4d146a443ca969531298a2d0c816820b21a153de4098b8729ee3b9413c8ed92a524f4c8e290dd173e26b49b092f1176242ec98293ef1c8e4cd2913c80d102e0e8490f87c90b76582ca069159244e204c403932d062200d4a0b913f276208cc89d513f901a1f24a068813227e201c01a941704160c4482580731cc64a1a77fc81529de203440b921f0842582c4028eff0742578c8accd190c6e1f242dd940d2556204c7448311041649bcada91591d4e37cc9c28fa309e23a047fe92bf23d645a277fc80529de2054b0588172bc62054a77880d102e487c210960b100e00d43e485bb281a3bfc40988172c160e2c9434eff9dfe487c2dd88150f9253bc40b8421281a204cb05838d250d3bfe9be8806abc708cc69782792bc543665cb90d9175a4704a2f8eff19f9531ea72826d1e4548765a68b4116ae2e145cb925f214e3b6490e94c7193e3494a308f751ced3e960528fa49ec73d8caee521f902e206419b842122b5428e85183111cc6487c6d04eb99cc646a2a60c3a12321582e40b960b07424642b05c997217e582c40b8233298253bc75c88132a2e20144d68df7291a) (ReplayFast.packedGroup 6 0x506440693551f4a2014aa58eeb1029552e91b847309d232ba775c341076a08cc7754fa590263e9440693552a96565aa0cc80d0b5a4d54a0c9595101a57c4402864d26aa50643e78f6308520c0c765823d232a57749ad9615223e0a546f182fa9d974d5440695f11ec610a440882791d9609e47b18429076a08cc8d095571dd53b2eaee8caf1d96393aacac81320f64c3a9adc303050a4d6c17d8ecb1bc557c6a0c95f1101a4d542d6954b261d57c67b184291f4a204a8cac23d076a16b49aa9195068257c28cac8190f961ebc7759557270a465480b511f90323b2c27384e9232a447aa0cc815085208cca0c511fa23e56527b1c80d0e2a10a47b193552a96565a7b1d3552b2e3d8c6f34ed58e62379a8e3d1c71da9379e40284eb1bcd4a3ea778421251d4d5640b9355066a487c40b932326723ed44018fe509ae4d5440b8893243e556c75c8813093a4b9431c9323084e430c3d885bb046651948bd8feb1a8a5014a188f5b052a3e8476290591b023d627dad21f102e109c9c64fe5902e487c991842721863ae440987b1102a20147f28fb5296d4c8e8618eb9102616ec40a9355102e0cdc9914eb9902e4d544498eb9243e46dc8848fdf041657f28dbc817243e46dcaad9451102a430cab4880d1a323ae49aa8817066e4e143f3958324de3a246d48fdf00e657a275cc817243e556c8db945104f2200cab490c31d7220549aa8817066e4b9490f9129102216ec9918893236e18dc9c2914f0daa1b4c8be9163235a0c0410595c50e161c648bd9486a29f082c40887331006138c3f38893229e08cc1808ccf22da37cc8bd93e32b7a369474094771b6a3d22a43d2fd27c6521c7614f499e92509a75cc279102e487c40290b3236f205c213921eaad3487c40b9569084e09e4aad8e4eaad34d5440b921f2ad246dc884880706763ae28dbd21f100e55a40e78815218616ec8db93230fce205c9aa9385101a560c3e49185283e224cab8556984f255a4406921f102e201c8db820b26aa0ce4aad83a703c2205486185bb26461f9c9d891d320a208dc81394eb077647f40e481cb1b9a368488d8709229e41326d0c807102e4ec49aa833920a208dc19d8da12ad2205c90f9355100e4114406955b2762414411b83a7204e0ce48fe8f2d1d023cfa6d0d5cf1b4147f6aad8807036646d48fe802f2355414690f8807236e55a4406905123a620548618817208a16ec9aa93851ce2200c972912910221ccc6e1820b2ab60e9c31c93230fce39bc688911b0e421c9cacc95d723b63e5c7ef8fa72306021c6de877f27c64b1c1c493ed22865612688c8110e66460438f93db2b8a3444ae793ed1dfa3f7a9d8d21f084e205a828c817100a4d5419d8807243e556c82893b12c1642caaccd05106764ec4859560b902e109c90f5569900618e440a90c30b7646dc9919355270a1f9c90f8817100e4114ac187c924de4614a0f8893041655a28dbd355066e205a861c819102e0cdc9aa5051808a47f29aac817243e109c8ad52db8d7a4b6a6e0c39f07ee0c546e055858b7656149aa9050a2fb1b543f393f709c616ec36a86d31d1245f48618583236d38b61d08e2ca43f487ca608816a5e71084979521fa43e582c40b95990fce53bc90d80af01564222aeed2e52bb95666acc8e912142204cb039581102a487cb05881728364eec7be85830b0208cc40a87410b76204c3d7909f2446204418883a124b247148748f8506a235246bd90291e323ee433c8e57264e4f8aaccd0a11026581c90f9581102a582c40b941b2b3253fc5579607243e560451a90a12c1629b46ed8817102a204ca0d959904f208cc69789ad20c24d0caaf94d114ee0c448e28bb918920e845fc8ee5170e309c9528c09172e435c8c2921923b246a450f951d1e1a39dcaed9492a1af205490f96072b023df42c190d709ce39a440b960b2142204ca0d9599082e10745578a3514da376c13c82331a5e26b42dd90612686557ca688a77062247145dc8c4917f23b945c38c27254a302477f8b97202a1f2454295cb151a4b7286bc8172c16487c40a95812c0e42844098e912836566420b841d155e28d45368ddb04f208cc69789ad20c24d0caaf94d114ee0c448e28bb918922fe45a68ee5170e309c9528c091dfe2e5c91a8a85151a4b7486b95cb1db2461495d90dd24320b1497891d91e3e205cb05921f102a5604b0390a11026506cacc841d082e09e491a8b97155e3bfc60492a5184e2e1c7728bf918922ee418891c51efa28d45368ddb046634bc4d685bb20c24d0caaf94d114ee2a1454692dd2b964aec71582c9058a082c8c2959f0c6e45242c98d0d26324dcc1c38fdf195a55bc9045373a30a0e847d1937320520534a08922129393c7e50f951d1e3e464ca948e77173e3d9c5d88f23260a3caa96ecb6325ba327c65394c729263832ae5ca85155e581c90f9581146a4284b058a6d1bb6205c40a88131d22506cacc8279046634bc4d690612686557ca688311238a2ee46248bf9169a3b945c38c27254a30245cb90d71db2437497895cb102e582c90f88152b02581c85088131d22506cacc8417083a2abc7be8a3514da376c13c82331a5e26b42dd90612686557ca688311238a31241058bf9169a2e1c6138637254a302477f8b972386164c68695751aa648f49b082c5058e36fc791826f29c9572e50f951d2326))) (q (q (ReplayFast.packedGroup 6 0x537c877953b067642f497f8e3f05e60bc47738fd905fe0c1419081cb1c333bec86e4ee99fbe4c1a870d0e11dd238fc7ec8e1918363abc88b4ef590163da477a91971b4e125c8414e659006119c7324eaf9d5e2fe2a52c8170466108419b93069ccb149c7324fd19a7e52a2a1bcb971dca50dc7e894a4aa8f2e14aa34d239a463fd2907ca6d1c854cfe99f8802a86f2d34a1b8b39239150f65a694b32879327664e8802a67f4cfc9074c9da48a32740b784972109572640195c91dfa2e1c780872323024ed2a83d50726fe471a98ac2352629375640184d91ba9533e6508b9a9cc3203c4028c991cc20614a6751dd901e200c05e946523ba4e7a730ce611009551eaa38d292af532865a68ca0a74f203c0f080c325fe46d409493a71ead551e5c2881325da551cabdcb4d2af62042a2bc8031b0e515a99ec803267a4632a1ecb392879418e59c8efca8d751ac4014f89a17e3e244044ee998423ba29b1cc2126c538666108e18aa23307c77450dd983e4d8a870cbff181942f661390bc9db33b6487054a5a94a4372a1bd43721b950f6a1e95109dfb50f45c655b98f6256e264ad38520553c56a7784d71f323c5298ed31d1031325e64b8c949933325c64c4e09a9de3822866d0cd1df94316a6890c51df95826b048802a38f2d348e38810a32320544048817074246426fcd38904664c1a885c817066a456aa83cb4d2a0e442c6fc51c7a38e37e264dc0c11935564e40c85b32b25573e11a95ceac1311948c34e2f9c5e20227cfc817076a0cd47cf533ba676216cb044fcba2f635ac8154eab892e17f42578eab1f9614e48315273900e20248e18a351006201491d89ad14422ac44cb8a6d24e552d6a5a880e9e332e5c77291a49fe7203c26b8ff2a177265c4018805135a48ec85d4d9f946a202440188052476367a88acb9722293fce40c8eb51fe63c6494f874b273951ae24e946aaa2720643d79512a9b353644024f81972e3b947c054b5a6aa20226cfc997135a49b46cf51c186724c1a800d001102d536629394d8a9630c04a5852efa9de362a754c81704560e841de8ea8a63b1adc98e4e43a182390a936c99724da200a650cca1171542ce13c84272165468e5ff91a29bf32ce46fc4eaf9d5e4bbaabdd2ed2af64704a5a91109ea316cc3e48f50a5af3f6496b5441839a510273dc80f030a4e7a7ffd08f101e205c21195910466205a961c81707364b0a7c4cf891c71423e84793551ffe205c359907b103239ec3f393851cb620541d08233076a40a2847d08f1ffe4d547d28fdb0d96204c3f385bb1ade082c18888171ab20e84119929100ee37ca7edc8151ffe4d5484785bb102e35641d083b51fb53e267c496049c5f38bc7c48f94a11f20647d2908f102d3ffe7ff9355102e532496f85bb0f8e1adc3d88e03265e456a96fd07b10315326a648fff102e4d54409830325be16ec3e3953f047a3e4c40982790c6e205ca9f823d28720ef4a64881325be16ec1818ff71ffe4d54ad68f110e961d349a78e530da21e6478c4e53a71a394c20b94ef28123c6478b84b31c813e4e4038f9325960e8c8ce91412aca334420e94ef06760ce47ef936b19e247d4039959f06363acc1048353205e56bc8984f11aa7e205ca64881325be16ec7fb8fff26aa4e34a1c87c7102e53bc2108f112c221b4478c5611902e5844809553f902e204ca9f8f9b100d54fe9aa8ff710221cd47ff867b102e532440992df0f8e16ec18186372a7e4e143a5874d269e389c74e8ffd1b4554fe9aa881729923fdca9f92f310264b7c13c90812bde1b443678f1929de46840558fe2abdf204c13c93551ffe205caf794ef234202ac7f14ffd896609e47fe4e27902e160c8ad8e27084e5082a9fc233102d3ff637b8ffd059a3aca7fbd07b1ffe3fdc40988172a7e20129eacfdf22b553267ff881726aa2034a64842729de10849ea88131efa48d47cd88069efb205ca648421101a4d54a7793d5102654fc4025235903248d47be90ed09ce1d2c74d54c99ffe532483d8ff6a993532440b881304f2468405580af1fbe456aa64c233102d39067fe8eb29fc74b3471352419fb238fa77ecb3924bd3ffe7ff8816a1db18dc78d84e71e313b5e5d68ed6a22f445c60e51a3a346304295bd2b721d940fe5d08bb2a1c32e7c87050cb973e2eca721ce43219542f662490bc9dd331247744fd998923f62909d17b242640fa74dc61d1d3532fe65f8efc9fef3fdc9aa4c95992a49029ced39d1031326664c8fe2a983530440b5193a326202a6acc3371ab1370620c8dc0a5bf4b7c40c5231a46238e47204e2d866a0ed47164d439a86360c6d34fa59f4a205a7cacf9529913e967d29355084220642dd84290f5e5744ae694c110293e967d2935522b60cdc19a8819102a16ec9874fa59f4a204c181915b28324d5419b834f06724f3cb0a9283052a43dc121954c9f4b456c19a88149ad335a440850f7a1ee3f7aa0cd355101a50647d28421110a109c40c8ef7246e585c3e588151a3656a49c295611f4a1084a0c9355101a4f544098303247e0a54acb953caac3201478c9561100d3e969aa880d28323e9483d93d590321f2c98d4fa5a83220349aa88131f4a08f49ea88050c9a5774406935510263e948ca8f032b2d577640a95dd1dee3b549ad53d5847a0c0c9ea92f92b2d3e96a0c880d1f4a41ec77b4fa59022) (ReplayFast.packedGroup 6 0x44949c795411dba49c440691e3018603049ea8816a1cf439c9fc92b721b94d56405880926aa203c969938d102147068e0833b25e947068e08816a5a7202c969880f26aa2022969d2d3271b205c213938d10114b4e40592d3101e4d5440452d3902e4b4c73090b3100939869698e6110164644a528c9b0416205c1d08733100613648068807101220642d987c90c8208cc2138279060242cc716917b224a4bf4a6c9583230a56e499f8e810a4a3f3474b8da70e1a360a64dc81725a608cc21382790602326c98a83a127c1398696988171cc242cc40250dda1ba544496b4e619006398426c923b132e42fc53690c1201a287c71c955f101620249aa8ab1218a2d34a688807146a42e48c9953125a650dc40b8a85101a3b94a528b97084e42cc7cf89ad21763024882943d1e3252cc5cd8f811b9e537c76b91111016200c320881728d64fb49ed5111970e444459c9506a9672d34a59880309b248ec405864114da265c8318b39238e356cae44e97902e08cc18090b325fa3a5c4024e61a5a6205c2138ee8a5a7204c9698817084e202c4049355101a39846c38805193202f4add959ca5a7403440388031016529440c87b1093a190496985b323221f2440b8233084e449480b86c50d8650bc8d988051d2e456cadd914b28c9361e40994a510321af440587b1100612743918d87101a4d5480688072622190496d84d91ada4cf46ea94ef1cca58246d192710abe36bc9d391e29cc3203440b880910164d54a52881910261ec4401849d201a201c3208233084e398476c942f23ba02f498f933c9db34034403880b10124d544068817084e398459c880324762ee45cb8997217e29b48608a1f1c72557c55890c5170a534451a90b9232654a476c8a85294a26b46cf91051f3e3024650500d9016403440488171e4a109c40b822b23394036407935510113c964058f251026205c4049355101e42cca528819201a53bc7928b87172e204c7728997217e29b48608a351f12557c405880926aa2ac48628f6129a2205c8e18b39169a52d42d991910f9220149368fd12a523c648e48d3f119e3924a778813102e0e9c8c283010e1e4f6ca9d925927da32fc7824e49a65e392269fcf25170e2e5c4098ee5132e42fc53690c1146a3e24aaf880b10124d5455890c51ec253448e1926d1fa254a478c8b4d16724034a7791c917f2439c4078d3f102e52d47e78bb91c5a30249db51c994da265c51a8f89101620249aa8ab1238649b47e891c9100a203c40b94a5103252d42d991910f923c944098ee5170e0e9c5cb88030e821ebc90295132b262ee4a28829504660c0498293312b4e45eca5893c11b9e3024a2e946729b253b464e8f6b295649cc5cd8f0125da44548d1500d9e4a204c405880926aa203c40b90b3101620249aa880f201a4e14800500d9e4a202c4049355100a203c40b94a5103252d42d991910f92403480a8f73192a109c8c28813102e0e9c11993db2b9e1c2c92c93e127da32fa9dbcb4d1dca52945cb93b72a523c6498294df27f24bb48778b9b217a49149204c959026205c1d38233084e573c64a8c9b26d23f7c72254b5902e52d4405880926aa109c4075245a322305c60c83830ef21dec1c092451b6253f2a5ac80b296a20249aa880d1e4a204c40b83a72b9e54ecae051a3a3464382ae0d5c11ff204a482a4ff9ab9e3fe2870d0ef21c13c96a5288191e4a53bc64b9215101616cc8c887c90f62509440793551011509640b8233074e2064a178c95202d48564068c971e4a53bc405881710124d5490a94252b7646d44074c979016325c40793551011325ea5288191016325c2d991910f92202479294ef23864d5440b88050f620e9c40182332a6654848b88c9525860eec6049583202e2ee414a86c32b760cec77492ff170a510ca3282f305fe0c1477d94d31c864c447af8f8c9c872e5c4cb90bf14da390c86089ad1006201491d8e2f2abe202c9aa8ab129a243347b094a5144238c491894a92a52469498290e521d642f471f8fd921ba4fe45fc835706aa51a4ae0952c992f202440681e110164d5440b8805294a206479294ef0f62200c24e83a7046654cca9095bb06764bfc7fc94652402478c0178c971d2e49c40b08ec91f153e36401880b093a3e32650cb8519422e6c81f930521ca551ca6fd4df21de42f471f8fd921ba4d8c75791bc9dd3205c1198c9b28a2030c7744d6d90161ec4401849d0b821b142698d6d28ad3c9640594a510321ec4792880926aa203c40c8817232208ccafc942f2b693c9640594a51032205c8c88997100620144d6923b1c5e4b6c119880926aa470c40784271e4a3d4459c93c5239628d49364ee99dd2205a82ac0c3018246d482a51cb932e42fc53690c12abe472c5a693d1102e109c7248e43219e497c69f8a85297a20345dc880b294a20643d88b9723222ac4a5493f123924c149ee8b851dce54a414a828f1db256d46e792712706205c213944d22e230247248233294a537c877833b24ae42f497f81d11c7e3a7c7458fd905fe079470c4ee797724c145a691c915622e5c5c295291db2373c9c191711812205c2138e4904660e9ca528ee6a7bb205c2138233193651440618fdea707551c9f7938327ba356c7aa92992959551e5c28ca11736551a96dc8190f62464440186bd25b656d434a869326dd490686e92409dcf)) (q (ReplayFast.packedGroup 6 0x51444098d1326aa38144019591266237e440b82331da6344a9aad45110264d5440b919129de109c210880f10321f1c98d4e05903238143d8907b23224d5440c87c7100613742708e68a0f741ec4074e699cd23b72689c8032b22201426b907b101d5146401959128a237e440b82332662344aa28c8032b224cc440b8df9100a135c407842728a15646ac8907b101d564640b93552322564440c87c70b76545c35b87b11c064cbc8ad5517aa2e53044045517ab2220648c893550f8e200c31c88172a2e20346ac905929de109c9478ddd10124b9494e93551006564440c92d50b76464494f912aa53b201c94e8df91026205c119833b06723cca94ed29d1d1a35ba82cd517101a356482c88129ab335644088caf1011545eac888190b7646449aa87c7100618e440b951729de109c947906510124b9479088071a5253bc40186392b22206440b8f21100e204c8c893550f8e082c1d085bb272e3e641808233270a0e1c6a58e092ade333c81d904c9a534a747468d6eaa2f545c40b881304160e849aa8d591022201439a88030602564440c8233232219ec40492e51a5245ec7e54e8d9ab220649aa9191102219ec3688e8d1a7a1bc48364d6f902e46444099591103216ec1198d6f1c893c8640988172b2220648c893550f8e4a3c10583a10b7653bc4018639084e41949cb8f99060208cc94f8f211fe64e7466593851cd2124ca1394792ace4b9c17582e72641545e4098df9102e08cca8b5059902e37e411995169f973f2c82c95ab2bf5564640b823308425642694d355100a1cd46944df9a0f635644089355102e46446fc94ef25061084a2752839bf2203c9aa9191102e4a0c7d88df8a507206411982e305da4a0a7d8c421102d37e64078df91012203c7d88d591022205c19b93550e5e4ea41d091910cf64cdc8364df9a6aa205c40c85bb1bf13ec64018fb125c935666ac8ea9101134a69aa88031a52348a6acd19126aa206440b8d592bc2423c40b822b1ee22024ac78d59103216ec4049355102e4e24959558f9e660cec95955e190261adc70195e11011356683d880ea11f46449aa88190f8e205c4018805211e356431c85bb09ae563c98d820b10120ef46c592b31e2a4e149c4936926763eb420e84171e363c5c4064d59a0f6203a847d19126aa206440b88130d6e423c70195e11011423e83d880e9fff3ffc407908f10114a0e40985bb0fce4a0c365820b074235646b795669fff20248478fff1032205c6e088130f62486c406842701624f6488e8e7b030e448467c921b101a423c8c48817084e02c473d93d9030e44841d0915b24660d54016948499f333e435e829527fd46267ff8819102e109c90d880d211e02c473d93d9030e44848c492c3204a20445369345143e498c860920f03c23a3c0e98807223a51045428dc110261ec45c28ab117f20e84885923322463bbc40a8c09005a4b24adb89ad07764e3c7a0816124aa2e5c51a8a4729a2433499c94d31ec2547435e87df0fc61c3c38a871d1cd6484c8c994bd22ee54a46be87531eca30649f794cf2195409640b84272436203484780b11cf64f640c391212049513e40c86bd289e34d466950cb902e432ca9a5025860e02c48128e011e39486e7ff88191b82204c3d88817084e02c48ad921b270a0cd49d64dc1902e370471688149b83370440b908f27b2061c40b8233259a4002919c817246635540c281872b65370640b9339102e109c40b880d1ffe370440c908f041602c413c900104664e149c992c32b060c848c287b128825802891c8172246028c0f48f0f030e3f7aa27c8190d7a513a7efc8171fbe39ec9844cd38b82334a83dc817084e41ec6c58808aa6b54d4873507ba0f62064774954110164d5440b9191100620441d0820b1df216cc75a880903d23e7c6bc92cf0d9634d4a898ea71cd21f8c3ef958320560ce419d92f5240208cc8c893551006202c96788111a6a39a439785b3102e0e8433d87c720ea45ec7e590710ade368c9fb8d6925a2364c82d8d851c2e36446d386711d56125c87a8537284e1364708502ba3224d54401880b259e34d4734872f0d9616cc33d87c7102e40ac99b8fb31f46366c75d8f692a564afc6d38ef50c7e57aa6bcceb5102e35e4aa04eb5a0f620644058ef90b66205c8c893551022200c4028eb52b761b2c69a8ea70fc61f7c11994d8ab7756ecaa054d9900620449aa88050e6a1364a6c91910cf61b2c9e384b7102e0e843e3902b20ea45ec7e58e851b1a3c1c2b78da70c964fdcaf58d9120b53be677c95412166205a77cc8170466203483d88191df220149aa880310163ad4983880903c2205c8c888111a6a39a43658cd309b21cd41d0867b0f8e40ac8bd8fcb06720cec38e870f25fe350c9009180a60f5504addc817200256ec19d92ff28a13be67cf8808995f4d5440192e5195d3ba640b8427102e08cc774880b1df2205c98391c1263d3be640b82331df13ba677488030e46202caa08817100a13649389381100e461c9f693daa7034d54402880310323ad43d891910f8e205c11993811f2248bc8928fb9263a4c4c6b592ef101135ae8c893550f8e1cc43598817102219ec9fb8d6b29ae350a938c81704663be677c88169dd33ba4aa0531f90324d5440b9191224a4c7c9c755419016202483d93551026206435b87b123221f1c40b8233084e) (ReplayFast.packedGroup 0 0x4058fff102e200c11995912662))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000001000000040000000000000000020088020000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000001000000040000000000000000020088020000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000001000000040000000000000000020088020000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 77, 87, 91, 101, 174, 204, 234] 0x40000001000000040000000000000000020088020000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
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
