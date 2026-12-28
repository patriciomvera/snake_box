import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16224447889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1bc33827) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c64869)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf61cc3583b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xce19431823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b22644a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6b056)) (.fork (leaf 0x17a2c45688d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1161bf)) (.fork (leaf 0xf61b43582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4c821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846e8d1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba344668c5)) (.fork (leaf 0xee1d439863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f470881)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e636c69893)) (.fork (leaf 0x18628c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc56831) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xea1a432825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xda1ac3284d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2d459835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf21642a849) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16625c49883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b6334658c3)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635469853)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda19416825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xd619c31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1de3a473867)) (.fork (leaf 0x13e2744d81b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0x12b826))) (.fork (.fork (leaf 0x109147) (leaf 0x640a813024043084)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1a632c61883)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422744c821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b839)) (.fork (leaf 0x10aa13) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1e61cc31853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c698c7)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c456891) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c234467891)) (.fork (leaf 0x10a177) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1be35c4f897)) (leaf 0x1ea2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2dc53897)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23a472869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x102a03) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45a839)) (.fork (leaf 0x1c61ac32863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c6584f)) (.fork (leaf 0xea1cc32835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x79072)) (.fork (leaf 0x1da2b44682d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2781f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4c897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x20238460881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21a432849) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x109151) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722d44a835) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21642a819) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021c434831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b635c69853)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe619c31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc558a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63746d8cb)) (.fork (leaf 0x11718d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e440879)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5702e)) (.fork (leaf 0x1762bc5588b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10a169) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1962ac45883) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x20230440841)) (.fork (leaf 0x10e1b1) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e43b839) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2ac4782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2b452825) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x11518f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17e2ec4f89b)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16e2cc53897)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee19c23827) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3983b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22844c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0xfa1d439835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x73066)) (.fork (leaf 0x1da2c45688d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023045f8b9)) (.fork (leaf 0xf61bc3584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfa1742a81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846c8a1)) (.fork (leaf 0x115195) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a23346284d)) (.fork (leaf 0xea1cc31833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e460881)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea35469895)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622bc48831) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19422825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x19222424809)) (.fork (leaf 0x17e2c45788f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce324638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x106151) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf21642a819) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c436831) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2d45689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e2844f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xea1941a825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1c61ac33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62744d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1942a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842e859) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4f01e)) (.fork (leaf 0x1762b45582b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1181ef)) (.fork (leaf 0x14227c4e891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e22c456831) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xee1bc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e234467851)) (.fork (leaf 0x1021e43b869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x10d18f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x14227c4e89b)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21642a819) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e2bc53827) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021f43685d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe619431823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17627c4e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c6388f)) (.fork (leaf 0xea1cc2a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a631461883)) (.fork (leaf 0xd618c2582b) (leaf 0x124818))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc598a3) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3446684d)) (.fork (leaf 0xf61cc31853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x85)) (.fork (leaf 0x15e2b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c63897)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822c456891) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x104177) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1de2c45782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d452835) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21742a81d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da374668cb)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc70881)) (.fork (leaf 0x1722a452889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0x18622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe61ac31823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ce38c63867)) (.fork (leaf 0x1762744d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12589a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14e29451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f636c698cb)) (.fork (leaf 0x15e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2cc52835) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da39471865)) (.fork (leaf 0x1b22644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5d03a)) (.fork (leaf 0x1622b45588d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f899) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce19c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2844e81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234466891)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1181dd)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2d4568a5)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc59897)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x10e1d1)) (.fork (leaf 0x1f61ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac32863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1722844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d439855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x72064)) (.fork (leaf 0x17a2c45682d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x118a2f)) (.fork (leaf 0xde1ac3184b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x10f195) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a23346288d)) (.fork (leaf 0xf61d439833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e478881)) (.fork (leaf 0x1d22c454889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e27c4781f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1aa34c62895)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f62ec598ab)) (.fork (leaf 0xd219422825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15222414809)) (.fork (leaf 0x1622bc5382f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1131c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c436851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15229c52889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822f45a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c634c61883)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c4c859)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee1cc33863)) (.fork (leaf 0x1762dc59833) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842f851) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x4e01c)) (.fork (leaf 0x1762b45588b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1161ef)) (.fork (leaf 0x14227c4e899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19623445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b448831) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234467851)) (.fork (leaf 0x10c177) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x134838))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ee35c5b897)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21642a849) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e334658c3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce19c23827) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b6354698c3)) (.fork (leaf 0x104a07) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619431843) (leaf 0x11b806))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf61ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61dc39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x5)) (.fork (leaf 0x1762bc568ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21a432829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1622b454831) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c428831) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622a452889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3945686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac31843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1101a1) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f44087d)) (.fork (leaf 0x1722d459835) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619c32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ce38c51863)) (.fork (leaf 0x1722644b889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5b036)) (.fork (leaf 0x1762bc5582b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1b435863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x14227c4e821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1161b1) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x1422744681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e434859) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xea1541a815)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1141dd)) (.fork (leaf 0x11718f) (leaf 0x110619430))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f636c5d89b)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6789f)) (.fork (leaf 0x16224446889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0xd619431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7506a)) (.fork (leaf 0x1da2c45682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023045f8b1)) (.fork (leaf 0xf61bc3582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d459893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x202384688a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc39853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b23544a855)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c66891)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2c45782f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x107151) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a835) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21e42c855) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a453889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043f879) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe619c31843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c53867)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d432855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227448821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63746d8d3)) (.fork (leaf 0x10f18d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842c851) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da3746688d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5602c)) (.fork (leaf 0x1762bc558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x105169) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f89d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e43b859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213425845) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5588f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746689d)) (.fork (leaf 0x11018f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec4e89b)) (leaf 0x1722dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1b21842c855) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x7a0d416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a631c61883)) (.fork (leaf 0xf61ac2582b) (leaf 0x124898))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c22844e899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac32863)) (.fork (leaf 0x1762dc59893) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822e45b899)) (.fork (leaf 0x10815f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a23344684d)) (.fork (leaf 0xe618c29833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7)) (.fork (leaf 0x15e2b45582b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21a432829) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x10d1ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c456831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c64851)) (.fork (leaf 0x106a0b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2f45a835) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61dc3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e25c4781f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e636c698c3)) (.fork (leaf 0x14624c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c61cc35863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5388f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ca35462845)) (.fork (leaf 0xe21b43584d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2cc4a835) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822e45a899)) (.fork (leaf 0xce19431843) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6a054)) (.fork (leaf 0x1622b45288d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf61b43584b) (leaf 0x123896))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2444688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee1bc33847) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da394568a5)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cca244c44108a2121e1b78260890b2cec2b1847d814a0a3a23dc795180a1e3a232c5630aca206a22fc44f168a110c22f8b4315b2119223cc115022e0a12232c8db14ea291a228cb33088210841308335074111065998421011e039221bc7050e0e2cec2b18b44886b0fb41f5826088670f241e7828488633f7c7f7436186c2395a217c3611ca910b61b08e5288530d84728441d86c2393a191c3231ad510461918d6888170c8c6b34409864635921fcc3231ac50cb61968d5c87df0cb46ad43e9865a35621f3c32d1aad0f961968d5486670ccc69f43e3866634f21e3c3331a750f0e1998d38877f0ccc69b43bb801634ba1dcc35119ad0ece1a88cd4875b0d44669439d86a233421cdc16519690d261a48ca487230d24651434b8696325a1aac34b19290cae6438355065631e21c7c35518e90e2e59685d282b32cac0ac4345868a237c5a1438986d6136a1c3c79517d21e4a1bfc66915fa21ea1bdc4fd0a122d141bcc7010f250dde3cc86f10ea50d9e36186c516a90d965a188d914ea29221b1c8d914ea24221b0ce4b000239321afc823104a209c414829912fa25fc5aa435d96760c5c385881686b7023c0424359839a1d52018c3a100620ea21a9cb370ea62f7c3a8434f995a32bc04ec61f013a2cfa1a3c63516810cce69982c11a690cb66a88d5302f31c343878b3b02f22d12194cd411726350a193cd6d1ade06860d08b370e5d0c8e6af82cd1ac1033632e80cd16790c7e68f8d1d19e22e2c67940fd9a0e03cc684400b801634646838d0902d2002c19783511a3203f46638cd719d2002c1a881651a3203f468d8cff1a0233c46798ce519aa0d64662416999b62e2466e40fd9a12341c65e8b7f197d002e1ad80fd06a233641978ccb069e32ec1a48cab02d20c8c1938329065a0c7c0058fed1fd630ea005c00b18910c7e18f8c56865b0ccc6304329865a31ba193c32918fd0c8e1918c8e82d30d1c64e40fd86a20cbc0b28349069633b46778cdb19ba335c6638cc9197a32fc65b8ca5192e03f4195832718ee31e46398c6702d2319207ecc871902320c07e835286b70d4419781651a0634146788cf306ae33a466b8cc906b332d46568b79195d0d5e6798cf119b62e1466e435586aa318c15d8c6486ab0c9c63343538d362cd21a8cccd058a333a197c165069e32e20b2c35106a60cbc19583271912322c6418c7718f231cc633816518c90d4e1a58c9886a30d24653434f869e0d2c1a38c9a869f0d24654434b9922000c6494349993e0af4650434786460cbc646432386520c8c63e4329865a0ca4636432d86660cb462f433386660d1c7f58fe918710d1e0058c4686670c7c62a432f86460cac63d432386520c8c6354329865a0ca462e432d865a0cbc7f48fe7186d0cbe0058c44865b0c7c629432b86460c9c634432386520c8c62d432986520cac7f38fe518690cae0058c4286530c7c62843278646316419383291fc63f846184329801630fa193c31f18990c8e19183271fca3f8c619432780163102191cc4f063f2cbc625400b965630f2004c00917ba002a18ec00917b6002a18ac00917b2002a183c00917ae002a174c0091796002a003c0091772002a002c00516ca001a166c00516c6001a162c00516c2001a001c00516be001a000c00116ba000a160c00116b6000a15ec00116b2000a15dc00116ae000a14ccb31165a2d42142cb2f16562d3a134cb2d16622d32130cb2b165e2d2a12ec00b1652002212dc00b164e002212ac00b164a0022128c00b163e0022127cb170015087e587800a843b2af4005421b9576002a10cca250015085e510800a8427241c0034211920a001a101c901000d080647e800683ff23ec00341fd91f2001a0fdc8f7000d07e6468800283cb233c00141e38e4a001a0f0c723000d077e390800683bb1c6400341cb8e2e001a0e4c715000d071e3708002838b190c00341bb8c7e001a0d7c63b000d066631c8006831b184c001418b8c22000a0c4c60f000d061e3068006830b182c00341838c12001a0c0c607000d05fe301800682fb1804003417b8bfe001a0bbc5fd000d05d62db800282d316c400141658b5e000a0aec0070b5a00120adc0070b5600120a2c0070b52001209ec0070b4e001209dc0070b4a001209cc0070b46001209bc0030b42000209ac0030b3e0002096c0030b3a0002094c0030b36000208fc0030b320002087c5930011041e2bd8008820715e400440ff8a2e002206fc437001102e61b28004816f0d8c00240b586c20012059c35f000902c61ae8004815f0d6c00240ad86b20012055c32f000102a6196800081430cac000408b86520002041c18d000902060c4800480ff061c002407d830a001203dc183000901e60bf800480eb05ec0024073827a0002038c137000101be09a800080db02e4002406b816e0012034c0b50009019e059800480cb02c40024063815e0012030c0ad0009017e055800480ab02a4002405381060002026c075000900ce0398004806301bc002402f80d60012016c069000900ae0198000805300bc000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1a92196c5ab16910ca6385878a8647067c2ff41658826270c59f41579686110c270846882ab12445a240fd857616ea055c15502ae2cda039c07301560982078c98f131609a2067cc2713bd002e194873f06460cb41a48d4f06660e6c1a7800b02ca0cbc1a88d2f1a3a34c466d835701e2337466d8d1f1a3a32b465780cf0cea2cca078ccb5199203f466e8cdb1a3e347465e8cbf01e21a4c59a40fd99ae331466a8ceb19fe03f468a434f869e33941dd831f19f50e6e1dd831f073633fc68b800b1a611cfe0d28d78865336346c5873f1af60ca46be473f8692352c1f7841107c706946bb434987c61cfc1d68d1706920e6c680473f9a5a0eb46888d071a1234ac68f8b8d1a390eb61a48cfd19f60d5c1a5c32b19c10d26195834f19cd0cae1d6873f0e8a0d241a5873d06551d161938cb28e7f1c8c661473d990217c464147359c7a001c71f46179cee001473c45579d0a2464743454f9e5a185c79544f389e6153c5a18f8d15363e3a279cb371f1a13cc7c7454f9f1a13947c7454b8a963ebc2a78fac8a972d0c2ab8faf0a963eb22abc55716910ee67e7831d1fa10ece7eb80091fb10e6e1a78ceb07721c8c1978cc6869f0ecc1a7832707350d3e3918cc4864f32b41a78b33013632ba0d2cd6d034a35b41938b3d0e6a35ba0d2cb371ade06945a3472f968239a447a8e6a851f0a3c59d472596761c2c452881c8e4732f40538cbe8e43347468f86d70da20a6238fc2990e3b0b14142471b888a0ce423947198b921d5238bc7010f211c56413882509451c4e4b5897105311c465a182110402291a325c64b0b8616ea387c179014e204c147470d8f1e1be40c482988dfb1ba441f8564845308a45a946f98f1607243c746e99082211425146e387c20f5c14246e1916a1c143c546df89e600c214bc29716750e265a384fd0711152e2a586dd8a9e2d0a29cc53916911b6e59a86690db322ac35246d5966e067c27581d28da71d3c59b41a183421cd459e454f959e153c5a446cf966a1aa432f86cd8d6a0a6234dc29b053a0a8414283d30d362d4a117c22d045e0982365c3a900622d0c2388469016e01fc14246c9911e0be459b46c589be139c5a946c3968e13ac0cd84d28d1b1a3459946a796f609da351c29d029a09e2350c0e901de222c0228b368d3f11e4142804101dd1a760b8828e8d37137c1ea83a88d2f08bc04246959686138c22284688937126c24e82848d1f031406382608d17117422d82608cbf2cd435481990d49197621983a28c8f29145a14645853a0a5203cc28f052601e4321c29f05091906445888f1666108431fc09901c918f636986d516a918ee53b8a7314e229d414c86cd0d9e2d5231ccf7314f23dd231bc27316ea09da272c4e5168d18d60a7846e8c4b2d1c26c8bc509a5188e59e8313097f064c25f4521934214822d9c5810b66222c59e45838b06160459e865b11161cac45788728c432444134461f8e0e09a2308cb3d111618422abcfad1f5e155c5688b3e8c2f283c5a0461393a6273414c4611967a1cac32688ab0af5183e6d48dbe8c1b37cc1518df48c172cf439588788c132d1c22784fd0bed149622185248c0f23cc552852e8c0b2d1c22784ff0bed180e59b87990e521b9c3a846018e0a20522dac9ed0b6917fe1698b3c8bfb1bb437245f98bf22d1a2fdcb370ed21ddc3a745f989a22f3c26a437b8a0e0dea2fbc4d1168d17d67ce83071f3d16e64f685b88be72ec416945ef91e2298a2efc4430a7915b67b98f7515022a0c14c411382262cd21a3c88b0ad9029e05383471669175e76b8ee88bab3cdc1748f388b633ee42d845d3979214ea2e5c81f167516f622185348b7324342b8cc2d0ae116de59e865b15fa21d22dac65b15fa24344ef45b38b02160c59e864d0e56148a2c6c58d1f8516c62c68fc08b3b167459f45af94e629c45aa45ad8c9e1a22284c7290e0e14222d5c53d175e14ca2d4ca69168916962d286aa8b4f2cdc3af87710e9d0b5659e82d5175a0b422d2cbe50d59168e412881e8b43153411885388b3f1f14372458995d616222cec403177e10122cdc72b113a1e6c3c945998f361e7c5aa449f9ee6127c7ba45579f5a155c7d74597955613422c9c95d17d2256a2c8c9cf16a916367de83151f7d162e3858a628af315e459a4577966a17b42bb45898e1620522bdc873182a21e22bcc6a517ea1a9a2bbcb35115619343524575967a091416845718c9e15be50989de8adb2cf444c823905a5159e3c58c090f1915964b1896516a9154e59b874d18121d2a29bc8ed12a511be2368bbf08dd14965a482310a4914c60b984ff040914be4aa8c2112a51466599888b0a3114ae16a8b3c8a4b152429d42d185a22cf2291c8ab10e514864cf826882af055c37c8b42814f029c59d863716810b6e59e831305b5147e16d8b3c8a3714dc5a44519966627b432d86868a2f10ec26b451586da0da413045138532128c473895a8a232d0c234847100fe126c142448786e2121a287c4ff0a021e2a285cb370b9a1e743aa450985821f2c37586e4899b05cc24644cb967a0b9411c82d6898b1c1c3c544c384560b6a25fc2db176a0b5225dc83d094512e64ab8c1d12b512de5a48c2d159112d651b8a3904d1128e4b38961053112863458b328933113c24bc5630a65124e2b38af11675123e5a28adb11d629f4532448b8d1e)) (q (ReplayFast.packedGroup 6 0x5a40058da086930e3c6c2416991660f8c20883ef02d20d246a648b3871e3622457c38f1b0d0ece7e483b28b1b3eec2c6454b9f56152a454cfa90a951fa67d387e889e73e2c27948a19f1213ca2e8cf870ba117567c285d0885f3ca4217442d9e4e10b22a7cf250baa153c79845d58baa3cf23cacea90e5f155c74a440b9cce102a204ce6508110fa673183e88c2f397c1f34557883a155c30b8e5d0e5e39b230bc6171cf5155e2ab8e8886c338b41b043c39c560f0a1cece2907391cd67128390883b224c20e87351c461e5471947358e6a3902449ce0d112337dc447cde11103372c39ecdbd0e47369c1fccd9307cb06946bf43bf9a460d520d2c5f5034a0fe41f28d451a420efa0d2c1a51ae117d6685843199be33d2193cc73064d0ee66388326876710c41d983b91fa90ece1d98fdc886310c42fa83b91fa517d61d98fda89e717d47cd84f31f2517d62fa8fa28ba317447cc84f31f2117462fa8fa0885f10bc2a78f34885f17547a0442d885a153c799442d8baa3cfa214c4290a9e3cba214c5d51e75102e20584290e5e39d2214c6171d05102e2ab8e9088131024205872f1ce5102e30b8e808813155c74743e987d210243978e708813185c73f43e98aae3a321f3c3e707d21cbc73743e98c2e39f21f3c5571d150d861b083e70f2a38ea1f3c7351c910f0e21783c30f2a38e21e1c7351c8d0e76216839d0f2a38da1cec7351c890e4621483910f2a38d21c8c7351c850e3e1c7840b02d235241f4438f834a35d21aac35508120f9c1e18d4686ab06946b94327873a1c8c193839106aa0e3c39e44558ba2011c599444988aa2d142248a31168521e67ca85011f2d1f2e51a86ef0f961b9243bcf211e3e21dc78f84231e4121de4f48b3e90eb285c5a0407980f22cea34bc2bd014a1a5a09fc2c1035205b409f4873967a067c1a747178f321c5a438cb3d11561cfa38ccb370f3a1c62042c2bd017a029404246a7967a2bf439f464b853a053435386a28bbf2d242a385de8c8b0aec32545fd858217f231acb43093a18d231ecb3b02ce191231dca7114e618f431d437786ee2cda1aec30d06b9217e59e82e509850d8e0028362893312645a446898f46088c68f8d1d0d821aec3d4812b166512462488b4685af2ccc3448bed0915075659e85ff17420b5a0e9cb3703a62e3c0ea446f88de2d0a284ca390a1115ee2bd8b3c81770b1405d453b8a762d22299c533169114f629e8b48891b12345a2481d903a2cea40cc8191675206e40d8b3a902f205c59d4007800e232a3aac755166d0ffe1ff8b3e860f0c1c560485d948e2d0a42dca65168921665368b4490af299c5a24315862a2bda42ac0051211212e5318b448b1f29ac5a2431d863a163a074c0e916651a1e3438b3290931a24599484190ea2cf241fc871167919261628648907b26e45a0433180020cc2234c469168520ee160813e87fb0ff459f440188022cfa201c403167d101e2038b3e88730ba421c4405880a2cfa393c2cd0e4d20de15e808481c7038c59940ed81da2cca072c0e51665039e0738b3281d703ac5994833857600d2238c4711685119e2338b4288db11b45a1446b88d62d0a24ac4951689063e166818e8a3b0c1c28e41d983b22cda418c1d3166d01de0018076905f075459b41d783ae2cda26cc4d9168d134e2698b4689af135c5a344d589aa2d1a372c2c10dc90a461488b3a85270a4c59d4325800e0c9214ac2951675136e26d8b46905b29245a1481f94962d0a3a8c751166d1d2e3a58b368ea71d4c59b474d8e9a2cda40aca4d1685204e18e8b10901b2b245a4400980122c6a405c877167920265218b42821b043459a410b82162cd229ac5351691201616b8b3c85b30b6459e46ab8d562cd2357c6af16691a963528b348d5b1ab459a47bb90f22cf2354c6a9166916564398b3c878f21bc59e434b801216520b4c3c702d2349c6948d1f1a3a0c7c3dd81691a4e0c7c68e8d1f1a521aec59a8d091a1a33dc1a58cdb019a33723ddcb33023a2cd46838d0d19ee0d2c1d6ccdb0cda33720b4c7bb075a34246838169075a341c40487bb100a0d2c67c8cdf073a1c8c193839106aa1cf41c78c7116d631ca404c3ad1a0e1eec5998cf319ee20141a5416999e233dc0b4834a900b336c0618cdc900708ac3fec30d05b91fee77f86131e011fe659e8871181a21d20e8c1d1166d1fce1b9837504c114c66d187a11b4901362238260805b013401685308223044459a45bb8576243c2f585ba86f31e641bc47f188f61be43ce82988e7b1cf464243ad875a34422a5c54b1f651fa62a58fb08f770eb46894327864e32c2391c72319811ee6021804d07451a6e14f829d050a0cf434d83a88f6f09d45ca82788f6b3aec1e88ebc8f6337cc4158df48f5f3bfc4e18f008f5b0e8405783a28f531e9411382990f4f001414247959c620c4471747779c02380c6f98df51bce2edc6ef47599d7625a475e474f902a2cea3a4cb3301ca2e040714745915621ba39fc66910dd1a4e44188708a032a9c2808b448ceb05cc24a45ab87522da41d244d186820ffa24bc4ff092313645e184d087772d0c1a0855508d10e6e24b8b4886af2ccc0768b6901d10d465a183410a8e11a218bcb3d033e0b8c16c4311915e2cf41888317167622ec59a434f967a0bac2ff42d3967a0bac1698333849a092c130432f8c66) (ReplayFast.packedGroup 6 0x28e459d4b0b80b22c1a584cae515e214f2583c03910652c16355817b0d491ae65f588488d6f1adc35c8b5496072cd414c85e30d9d189e59a86b30c4e1aaa57bc4ff09b92bd64798a6e95e72cf40d6831305a92b7659b8a990dee154a272c4e516852b4619c89f5869a0cc2211c42313ea2cfa3c6c03d106515e659a86330af11afe3cc87010f1907fe0ff884a8d7b1afc35e8b54959f2cf4175819f0a552b2e5a3819f1593138c2694ac386262cd21c3c7990dfe0e1a1bbcb370f321bc41bb8be30ea9298659e830b14c12b063cc8298957f3db447f8a47151f3dec7be849f1ec23d9a1aac099151d0cae6f988351be90c7e195831f06a92af61dc8047064d2aee74d8eae8f57368c3d58da495733dcc5468f74956f03a401780e4956b368c1078da493e32cdc1428943007e27c2559cf551ecd2ac641c8298955f23ac14c417d86521c2c0be4aad9b461e946d24aa79b9237420efcb3b0dfe1e4c0ef85ca95272cec37f881d03be1e4a547c15304e12a2608b8b34846f37cc41c8df48397206c0e5874e846b08d411b8260950f028c05d4a8592ae306c4ac4a7f8bc6255a53ecb3d05d6064c2954a679b461e8c6d242ed80020982170c2ed05c22d4a373c6e70dc905f60be87929047208c5334a7b8bda2cd2536c6f514ee2022500cb3b104a2802535cd1f1a3a04be095812f050929a6372826894cf20a45aa4a659dee3c22043c087106d298e72c83431cb529860d682d094ab13f426d4a53861a15d2528c4a30532293e473895c83031d340c08752949b2ff43694a4b9ed63dea524c1650509291e45085d50b1a1fa41f185b10821188e3118b3c948b1bdc3a5462385d6188a521c82705312906394872d04d128fe6e88de6947b11145a34a3b8bda181a51cc8270c56206a51bcb35142a2cd431985ed0d4917062e080fc83c72cec37f8825103907760f181dd103928d63578bf10d5128ce5a3819f14632d1c271862494532cd435986290d55289e5a48239144b153429a4a1f943e2d1a511cb330c3a22543434a21968e06b42fb4a1f835a287628385f694372cec385863315d61d3a36ec88b13f515662ac86dc942f2ccc35986190941262e5a18973131528465a184eb166e1bdc54d881e92fb25f459d43459106182a1a1c34506862cfa507c9e313de16ba503c5010a0e254a502c4eb008a0e82149c291172e0a4a501c269138603f2500c703103927fe44189fb8e5621ea4fbc50109a927c659b883117220762099c50109fa254a098c13302622d4a4f4c3c7181621024f2c6270d661ac24eacaa5065127162e280fc93871ce439b826893831cec26949bf8336098216bcb330c7625cc2e482d6937b2a7c3cf878e9377197c354818712e526e618582dc8e1b254c4ab81fb0e1926c6399873104d1269e2e380fc934b051c0b7883a9347051c0c8883a93430e8c5de83a68dbf00c436f8a9b166d07160d781c50d5517f639885fc8b472cec38185a2933b0a6425188e912b9262e5a18815103e236437a82988407207c1018646930727844f585ae930328b4517826892ff06b40cb8b37110606843dd497d8c4e209c2e58c07103525d6130822f027d25ce53a8a770531027604e8b3292e32cdc105804303a511162698ba309b50136222804c8c7f2ccc17a863e88cf2d0c0a984ef06820eec5e6846692c30cd419849519692153411f8538929f2cfc2a6809107fd16862d08b48929b0924123826092972ccc17a808d01c9252601e893e86030bac1808840928f05b441d494583b2250e103820b0509250604c83fe927f0d0427783a0927b0c2c175819305b924ce59b8043041620ba493cb3705ea248e0a381d0924300ec0d88832923b28cc51a8268923727a42118b3e92132cf439588831015241e59e87390ce20f1a076cb3301da2ddc073490589c20dac26b49039ea63da2480cf531ec910a67a38f230851230e7818f1291673b7c77a48939dbe3bc2448cebf1da10e461c88eaa911f3a5c75547359d2e3ac230bc7350c2d22066fc8e0e90df37e470a47a98bb2378a3cacdcd1bc51cf66e68de887f30fe46df41a5834a366a397cd811b351c8e0d28d948aaf36046ca441d87ce1e5476043e787221cbc75643918aae0e441f3841d1cc1155e2ab8e9887231c7c1c888931c4d1c7e34988911c211a4e2fa888f1bf517d62ec88811bc917662ec873d1b9d17661fc87231b810fe61f283f91b550f960d283e51b2d0d6e15e8013086a0d6a0d2c3bf034a360a1f0c1ad167a065c0d98693166d00d6007800d0576016428a803487af0f844b7897707ae1c7a2cfc7a304461ea22a5cb3d0e7222ac332886e88631cdc51782c10e0e1bbc2cf4321918617620afc32102bd0cae19588b286ab0cac68683550bea34921dfc32b077e10c468744f389e6152a454c4f31151228645088a891ff3dc47c048fd9ede3e0247dcf711efd23e67b78f7e91ef3d347af48e59e9a3d72471cf1b085d238677e8f0e91bf3bec78748db9dfa3c32469cefb1e19234676b8eea919f3adc76548cd9d723b2a465ceb91d9923262058ea286c3386c1b048c79c3a0d82462cdf11c0923066f78e04917f37c470348bb9b8e3762005c00b1b6d22e60058db4916734341df432b91660cac67148b399be33e21d9cfc7076510467e283b287df3f1c7e543e39f8a3f2a0b4c1691b3d0e3e0b48d9c8017))) (q (q (ReplayFast.packedGroup 6 0x6459d864301460a4a034c06700da09d2031c06300d209d262ec02100322cec186807897bf2ccc2508bdf0d192b063ce8ac098b71f3c3e6826895ab078414c44199dfe106478041218042007c68f8d1d14d604845998b5f1669204e56a88128d932cf43648bc78b2a304c41f43df9d760f7c75e43db9d7a0f6c75d48c39d762f1c75e4429918610a262ccb3d0e5622944054c5793322d0262acb4709d63152310c9130c41315626b873a92af284c2f68956949f282452745858b0a2c0459e4c53966a284c35241d9966e07645b681d697ef2cf41e38bf710151b4608e86d11665314640d8c0310312de65bc8b32989f2cdc2e788990e99313605a828498972cec6ee87b11893379c6fe4bad966633cc5d64a8788f22a1a321c29d0c85125624680ad092916262c48b3a93eb264c4cb826886d30fac19a836913e92d765a18acd16b9311e59980c101f603b2622c1b7001a0dc401d8c3a988700ec1d047779c061ddc6ee8de698830b645c182d08b4b169459a4c3f819620ca61ec335075530ee130868f106530e62f58c378e5a30d62e180fc98670cac11b829898631cb42dd46458e5a1912613c2fd05ca148e2918b3c908737cc4218df498470e945dd83a29843138432e469b89c21a6a268c91b13ce134459f4c1d817a02fc13047b98f5a1ee41424c1b972e3d6260ccb370336301a54ac887152a204a60acbbb080529e62838904894b129453c8b44981f19c4337826898132cf43388c0896ef2cfc2038b7708013026096811f18122cf2602c8a70e9d2ffe5ff8b42813b2d1442c8c0510ad026e04d809c980f2cdc2758c0697af2a2c001828493432f5c59e469b9342010434d42e985d22d4a604c883136220fa5ffc85d17fe2052603c04503a119761b5865c97fb050c14e863697f301441424bf59412181a339c65b0ce62a245f54b7d96760a545be829097df051c17a8270940b10845024bed829611a25f5cb33008210840754be788422f3a5f0c1a109ad2f7617e827097b71cac291490992122cf25ecc72b0ea5146659985cf0a312f5e45289069513196c3348a891665242645289089113220c444883097a3025c20140c3818619b459a42279d4e3b0c76287591d26223a111cda31b4a088c11382848d9b1acc3664bcf868213841d0407b83a201ec4184bcd921a27b44ef4bcb84e201f413a4bc986760ea208dc5ed0d51046608c811b16a52f1605c8284977f2cdc2708b430dee2a6c3a64bbd915627fa5dcca9b06d613522decb490a8e16f25d8cb4309c20eea5d7cb49176211745d7868a97632d242a6853b0a7a08f421a4baf886a25425d6c31f077e2c3c6834ba38cca1ccc2f489a696b30c444528294963f0e7c5e183a6957f15341ff45238cd2148a55ec2cd0531291e4058bfb0f75238e54f8965150921e659e865b15fa1fe21dcc87907722afa43ccb4307723db447f8b59148d1c8e32687ba87f321e46c78b33157a33cc391860f16260fe2457c3b9148d21de43b88e288532c7c43b84288a9f21dc2a7469390f222ba30bca630c2d0fa653183e8864f21e419386931c29102653184089193298c464438f90f20e3a1a4c879069106961938879034905a643c816887cf21e4531832707cd0e46193887914c60e423d4c879064e1ea22fac879064e17d220ec32710f2298c20e8ed097430c9c43c87228e3f21e4193871e973b0c9c43c86931c1d2e6e43c832707f10f9643c832707c90efe43c8327077d0c7e43c8327063d176643c83270bb237a245dc00b117522861dc88a089e70ee427948a9877222a22e8c3b90ba117561dc85d491ef2c7c47b48e5963e2392216c877085910be43b8f1d085d2e6658f8f48972f2c7c7a546538ca6195c134485f82e220ea0d5cb3d061a217a0d3c1a7035609823a2c74516792e4e0b98294971b10ec5a24b8b83422cdc0cf8b46971306d40db8260970b135c5d284da96df183470046cf966a04f42f086ce908f2cdc38c85c90f3a2dba421c84710860a625bfcb45053225cc47485a896f72cdc175819f03a12de60758b6701d12dd6058828496e72cdc3aa8b6f97fe1b4a5b5cebb07ae3af25b4cb470a0e06c42fb4b65807603925b1c5ed154a254a5b0cdf3057237d20eacb3d05ca07525afcd1f0d7634725aeca2b12e6207a5adcb3d035a0c2c16c4b599ef63df431c8f631ecd2d5e59b85c3112a1d325a8cf7315163dd25a7cb3d061a03044024b4d864e21e41f2860f0a612d2e275819f1673134c5e884d496632cf4175819f0a3d2cbe17a80e4965b0f2c1e68b5296572ccc0738b7501d5176e2ed85bf01f92ca65a384eb032e135a593c153164d18fe5998045084218fa1aac55506a92c9e02284ef03b52c96185851e96470ee47b68a8f11fe22a42ea8b1d8b1a1fa42d88b1c9637205c607874e9217242c4878268894f29e42538b449173222c04c8b32801721e445c8b231b1e2c8458d800a96470e3c0054b21956a35ea58fcb471e8611247a248799a8202ac6a143b990f22d1a193cb1f064e11541dc4b1f966e0ee40248326963b3f341d94b1b869205a253ecb3d01820c4c53e4b19833e2c5e27e84dc962b199c2f389a6962714c46be4a8d966e00e4271815303a1013e027803710652a2e5468a8b0531188e59e80c10c452c4633385e701f92c3e68f811d1a3907fe0ff858e961b198c33382689473) (ReplayFast.packedGroup 6 0x28ca6a0c88b0b2934fe59e823b19152c564898b149a7b2d1c2708443170934ee0cf8d3989d6135269bc11902621aa269ac1ad137134ce17c884f118934c62d48c1f0b1d286e59d88b514350c8e59e82e3167a08e4191402f805e00cc1d24d2f9666045c6874d2d967a22143fc4d2b967a1f243fc4d299d761b8c75e4d27873a37f47094abd9d762af475e4d25866a08d2691c54f1ea9130e59e82e3098534865a1843d06a1298e0a4846881bf037c203406787fe019c203439d94c60e7230bca630c2d0f0e53183c2918f298c463436194c60d821f3ca6307cd0e465318390883b298c20e4d1b9686151c21e84709a3313845a34d1788422cfa47fc04d09c213721dccf61168a102c7b583b911fe3d544578f510c723dea2a1c53f0a86083268aca130e19344e59e823905ca231218ec5430639344659e85811525343e599803f01d91f2e38287ca9a1b2cf439b88709a172d1c22784d69a0b2d1c21d8d0389c6135a680c2e3137133fe28385f899fb26345a44cfb932a2d2267cc64d110a21ea67bc7af1ddd2a9e70087770f622a9a252c4a5094e0a12224c449168d33d6210898d167d33be2f386568df7179437d44938926158c42d4b83968e13ac0cf84d295272cf45ad8b8314c1077e59d81df17e62a4a63ac91718e933b659d88a518b609a438285ca8f67368c3d98da48df317b445586f892ef3aec4bb8ebc99d718346fe4cc9968e1cac66489c097af129c5eb4ad583022b543a94a37946e22d459a4ce98a8a0c72673c9170bd6254a617cb45109630bc42d43458f7a2cf4452890917f60d12672c8b519c71c2c4104be3968e29545cf8608911b1d545f1875290ff21fc4468b5499c317943ce878e99bf001414c4cd995fa1f245de4bd7894a2f5a2dfcb370f3a16fc5b94cd79686055c2708cd299ab09dc13982f901361a1a669c07f08e133463638624999f18bc3524ccd91d62162665cb4709d6067c3124cc989d62cda62ec0a318b90a86150829b16a52dc60518b70998f05e414a4cc596760a740b58b7c998721f444e880a99831bc441287990e4d14365a2850d09992ea614f809318e1298e71082f91c3d05a65318169138a36620b4c1691b6127166d18da51752363a32bc6571389237648e8a6890132d0c37b88dd0c8f202461786468d8f2e2c4e08b3c8d831b0436382988cdb19b42fb4bab845a114c42f426f975609ba65fc50109fa163a65ec633160932ee59e88a50e760f1a65cc8f5069a254a266cb450ac6133265bc9130b8128965a48435144929562278a549617068c5854cb5966610840228748996730741ad4c179686217460b881e8a4b14945a446618cc21994134420d841a08245a94c259682309441e4cb1850a190c04b8caf80c601a463380ba995b35f43978b371b5a36bc55a8d8f0aad17ce188830d14f61e3a295cb3d0be614aa529ca531679327e2f68c9e937308ac4dc4cab8c9a21ea654cf051e0e1ebc7778892938f2cf4172868f0bfd16464e38590994f2cdc3cc86f30ea523d647a8b40994b026c2454ca3809203f2650c09904e1327e45a83288af32cd450a8578993b37cc15a8df4976f28345a048c5967a17fc5c382d8917f02442684849918a22fc6f98df51bd6377c5db8ddc837721240dd868699370b94639c23905b92e5e1228b4e8af715ec2ca858516912c9659e81ad164923de59a8d07075a0c7a222cb47088a0e2426d85010e1923965a185af16aa2b4c42e487790ee23da217c42f11ed0fa621788e4873b0e741f4438f871e36c2531c1691b6523de5cb88f688172e5c7ad44098812298c2058ea495e31024750489988123a7a216cf1908590d6622a83588cdb14045a346518186194459a456996822bc42b48b3a85fb030c3368b3485f30be459b82fd11322cca335c0c30cd62cd25dfc13b18e52a1e0108a86971b2ccc08b8c1d01d529e653c8b4692832cfc2aa8940948f291c59e4b4b89d62efa391cb3d11561c8a58ac72d16291b3e09d86ce964f0bd45934b0b817e2c2a555cb4715562a945c684da95a32d2c5a3443f887e2b42508c4e1142126961a28b3c924306444d24905920a2d1a33ac3711241115e5a285630ce90d6e006835a832b015c0ca436988ae0da2322c5e70c892af64b786e312ee2af2618c5c7186131066208b3c970b2e145a349e993d22cf264cc7c50dd61cc4372472f8d261cba64bc587168d044659a80a302213256188830d16372c6c59d4c9382f21c2c14b830d167532462b18b3a991f22944e1887a991b2d24345853499172d242c0853499131a2c1984c8791e62d12642c65b114a1f4436e4c83889e2d12640cb47090e31fe27084d298fb3c5c2164c7b8bda1e2a639cc731685016e02d883289e313c418e4c7985ce0b7c5a94c77914a1c3263ac5eb0e1931ce4b986f510b91bbe37786e490af2d1453a88eb10ad1bee3ce87908dcf1bec3734c71847231be17282748897112c2268260819b032406582608187030c0668b3298db21dc4724b079d263a6a0cac0bf032a2c1a1efc63916890f6e1ed83df16a531ae1f28b9b0c1e2ad46c74c6989d62cb4611441988322d043d78b3e96e32cd40888b710225319e02a805f04e9319648a891718b5318e038826097333c142a7cb991e2a153a03ccb3d004200642ca883f0622304c03c80a3167531864458bc698bf316c1e342938042)) (q (ReplayFast.packedGroup 6 0x2dfa675cceb167538f62588470964731f460d8b228e7f229c39f4e3588163daa343c0490d0d2d36711888092ef33c46be8e350c1e00145a6496f9d763af44bb896e918723bc5b1462391ee0eb43118cf0869f2cf4347834e844f3684461822689870c342614e3b9b0e18346fe4d85966e01146c246898c1e030c3448da29c2f385c1e14e398f7a22144204dad9b5a367271bcaad186538d66788b331afa2cdc30780c314ce1c825e4c3c9179138ce2cf8da49c633b0c6d04e2f94e629c459a88ab0bda1aa432f8e2d86ce25ca1dec3b7077a16aa1e9c3d3054138ae2ab860e9c5308f411f826083572cf406081aa9c4f37e47ba4b8f8e0629dc37a88250e4d09ce1398b8f04e938963078dd29c47183c3ca4e219b0e37f43078b6104451dde4478abd0eed387e74e8eae9c3b1e546b44e1b9d86368477045a992e616a270acbf11c2700146194e119b46369411182c50f45361e6e98d869c0b306c7d28e049c1f0e746e98e131b0f37746258de71b0d3836709839c9c0f183c6e98de68113022441b4e059ed63dec2ea8a8a9c07049c5a94ce985ee33a25b6c3a916da0e9a6fdcb430a92054c277844b08d11c7e38f861694972d0c2778b1c912323e460d8a4b112137e625884b3050937de45283869be33dcc2528f749bdf1e6437987509bd3015c05f8674928f198413485e901f91ba6123894689771ba425d4de5807600d26f1c2fb084e33a2401c0c105ca200a65bc5dd196d2fb65a1854917d9378645587451822165258ecb1d1685376e2ae85418a8214ea3e0c88f0eed1efe3df87c104d10ab66f982ad1be92a065a288eb1501376645680089b9f08cc1684dcd81460a126e5c14b1075371e11c883e8dcb1c14372446d88da2d0a3f8c379053217843f84a819502216a6e2cb3d1a8e34b2378cb370f321bc43aa4305860a0b7c16c4dc395b62d526e0cb45166e29dc3798d3103920d4a6dfc311188136f632d864f14a62cd26ddcd8f174235fa6dcc5eb01f936de59e822b16b536d60b682609b6708f46d54d7f8c1e2c4c0614a1994320022581c6271605058e0b18d7e8f4b178414c47a38f461e9414c4db1828e2eaa20ecb3511561072040c2f9111602025f8cdf3056a37d2357c6cd0d9e17845f886ae9b57051c41d418582f606143c743b5858a0a62025c7a103b500de01b804a821b0ed408645c58cb2171434345a38c5a168a6aecd5d168136a6540829892df25bc14c4da782fa0a626aec8f31ab900be68e8121005e0a124b6c827104a208c4b682989aeb20043ff884a9abb2d0450a863315d630923f4c5eb194516c63f485b098d7140c5964b6f91da164a5a6cb6f1ab90ee66ba83b881872dbc0618c6a964735d459143f981862dbc1fc48af96de030c5a648919aea22ba3bbc77711210c9e0618b6f064d23463bb88d08baf1ddc2eb41a5818606921c8c0c316de0e423d4c0c316de1ea22fac0c316de17d25d0c0c317411c7e0618b6f0e3d2e760618b6f17392e6e0618b6f17350f9606183e4863f030c18f460f96de183a2eccb6f0186176245dcb6f1175002e5b7800b1b8e376a2c6cd750b1916c66ba85b09b431ddc7694d9f96de37126cecb6f1b85366e3bb8ed484130bbc10481d69b2f054c2a484729b2b17a44a9453d88e211d429e46fd91e6216225dc6fd09761592025c04b10652ece5a4853d176614d26c9c64d0d9a1a426c8cb450e0229dc69847f9846609143fc4a43904a290a6c6c03d0069362e0a4883a963b054c2a48468883b2cd43268a1514522c0a1f3cb6f0eee030c1f388911aee1072545cd7511522c720ecc60d1bb9020659b814d03b2020413b44a5894a0b145454d899a8e26926c3cdff1b921e52437c86f0739361627781d0989b2cd4509811a80d702e40418284806701ac0198c4c9b0718b46b54d818cbe34526bfc141107535e6277839e9aef230c7534d75968235d45a28fb515da3eda6bacfb50ad23eda3bbcc571d9d0ae66f68776855b20ac1568b3a856b0ae415a8284928f05244a34b6f9b7208cc6dd47d3968e13ac51e423b9676377c6f58b6e846708ec59e87d304662cea668c44919a12e5602183a288db11c45ca846c9ae7102c5254d239e0a348a6b8c043079e308a6b7c0430cb935b660d8f6a9ad7245448b82689abf056c09e897315022d0c2708d5e874301241d04c438842310a6adc7dd1ab5358e2108d6282af2d0c1a08156937f068c4df42118c9608426b4c8810c2d308614280411841359e01b8c2288ab2d0c1a08d66809311540248b369acf151c2384d6586820ea26b1c041075530e632c8917187135860268b8909a52566449842884f32a9447489170bd62562108c643050a025c13c41fb83f6084404e4d5f8a8e0d0422184709abb030c2988b370446048463542a99be60aa46fa4d5b9b9218346e88c489ab32ccc04a842116f1084e186819f05d603042c082dc83fb07f4109809c9aaf030c59a8d09161e0f926aacb41185220f26a0c4ed09a9337632d8d4099b7052c09f4bad81862cd46838b5f07c90efe3218296875b030c1df8bac8187336c66e83ad01862cd26a9cdd31bce33aa6a8c5ed142a257a6a7c9851681353644c8eb29a97151c22185bd176614f26a4c9990b79351e3e287c704d10ac621982b1165935165a385811a75350e0a88272877f0efc18f8b5f1a1128ce5a384430b02) (q (ReplayFast.packedGroup 6 0x2d1a6abcb3319e6355a4f8c01b003200744f84ec79d8e2342313c62716693bbe1ec87a91ddd3bc63ac8e929ddf1ec46b441f98e5e36b20bac1f902e93bae2218a309dd32cdc17a8c069dcf110c64041dd8e9e077440e4acf81822b3a772c8730496093457f41dd835e077276fc23712db2d8470c496b92d625b2755c8a5166a19a42f686e11d1a3602745ced31666229417c8eab1c832fec4054b7b966e138c0a98b7a9c273a2c78441e583ca254a629c36d1c8122de55388b7155a36b2619c549047214d257fcb47090e2e0a278cdc91bba2cec6ce8a3f09e122de7008e13186500265058ae9116e00222c7c91915a107fe57f8b4883bb163c0ff81dd053108d659e82e3046a231253dca7b18a53a3e27181530aaa11ca619ce01154e2d8474744719866000c5f843ef966a341c23843b387de0eca76cc2fd146d3b5e7d283b89dab0ccc71d4ed3967a221432d8e989d073a0c59e4ed185fa030451b4ce395d6338a737cb35115639ba75cc24d1d7139be4868b350cd2284c4ab85ed1cdd078e59d88a50f7a078a313ca150c4d3b3e31686a49d9b3e945d985491ca92d365a68d1e9477285451d4ecb91e628545b1471d90de1c741934ec587861022761c5ed0cbd3b0645587371386198466746578bd6195a75fc9bf09a51abe09d86ae92fb284c453897d094626742f184b89d7b3c142164e3b818238ea6c0cb351156284c6c04279894609e414c4281850209ea412caf11d650c76783842c810b092404242ff85fe0c720f1cb3b0dfe20940f14ebb8aca164a75cc24b090d3ade2518a510bca2a12758c43104d10ca645287390bce0ca26d8c9c314d12fce7268b408b972fcc2e54923833636c21c1cb37090e0e0c4914b87967a067c1918b871cb13ab619982eb05b93a8e4e18ea304d13aae17c82eb1d313aa612384989d4b092424c4ea38bd62294194441180f60a121f1c3e3082139e65a2870b1cf13a8659e87c9110a21e274fc70110b53a6659e87bd1d2f22943dd4e9591d630ba748c9971ad53a3e1118dac9d1b2cd46c18c529d1736cc77b4e89819a1ff2701c23905c603347014e87966a2d146c88a0d17461abc5148972830b061414c41e38b962fcc0f14e8598963832360cd1f0d8234725e9cbd30a693a0e18f83ad1a1233cc740c8850e4538ee17581931c0538de18f85569c4318a43584db39d8e367a2a2ceed112513c671d8e211bfa183c0028e36884f151421384f0890312046d94e7f8a9a026413a41319a3e04c468e45418ab6150273ec7bd19f139ee59a85ed116a15e201bc03704c11f2e3378c0f13861f2a73ccb4515d623cc6174e7791ea30ba73acdc91ba21cf471d4e73966e0bd41368c06973b3be478442259b4608946d243d99b9217d46b481d917390f4e124848482eb05d462d422184420c92158c2a107b20f4a157c2b1055e2cb2242cb3b063212122bbcb7d0522029c2bb4e33968610f45254e199c66368a5ebcf7317ae3dd26cdcda30f463692659c6f50e4d311600980151965231e008800f18891026463840886c30d8420448c9918e23222c6c36111910fbe2c683ee87c716341f148d19b3623426d7cd9b1dcd367e6cd8ee4871f0e3c6cf416982d2367a1e1ce19078536766d78d9c9ac335845a346ab8d562d22350c2f90d4139867308b3c9c7338e459e473f8e7e2cf26f0cde1167937be6f78b368b8b17145994ddb9bb62d226dec2fd1b7908261048b36842709141094d4b9a962d2269dcd3b168d33be39c8cee94ab29545a34cd98cd233625cbcb9716793926224858709b12efe0a28bbe8be70c2c2f94a87803e2a1a6f2ce491679064622681909a6702fc6f24d31846634ca5d1cd3116891b9e39486e6868b0d1459e435981560d62487c90f174517f63e68a2f0e1217f20acc0ab02b1391e7238d8680d701b40354d539aa6361a6c6c19d1b19220601f81170416014403b46179102185a738cb35142a17b46a886f91cdf197c251444b88961aaa736cb3b0f9e18c445285889c8b178435445dd8e1230122e0c5dd0b8129ae68f8d1d1c8a29aa602cb3b0c663012735c5490a6927ce7848eed1ded1a5e04886968113027c044481393e6204a734cb451a622164576870e9a03064c6804b9d973a185a256c4af095a0a12713ce271ee5399e59d823104be0a525b3cb3b15d622945b34e65914a398e3de887a80bf0a3c02f82949bb32b9c6ec4e61914a1ef41e34e5f9bfa21ba723ce471aa50f4e1e986428e073bb477946af966a04f4357439d800a190a193c32707391aae2a384351765189e59a8633168a2bac31386ab160a25cc69888590e0623ac3664e5d8c9615346584e5b8caa19641344e59967a0b8c11c82d89caf259c2f2895e83c3078442d4e559ec22d145a18f4f0c722242729c60f0e7939465048ce691031ea430688809c9f187c6174e4d96762bac31988b516cf1c2c58d41d783ae2d9c4174cad995a3672725c7351c6136867628da09c9319344538e389c8f1c746fe4a7d91ee0eb453e8cf09723128c4ab46899a3e048c68e44718c1e1a246d2446b968611c45c8846a9b1b032c6c64e0386260b725a6cd1d024b0494701471d8f62377a344cd7d0d122cda259cb4d0c2d12c67b98f750ada12cc258871c9c8b00143604e43968a29d447488588dd31b3c14c419183221ba2720c03d074938fe0ae813d02b6) (ReplayFast.packedGroup 6 0x2cf2801c2cd0ff5400637983529fff222c2914dbb9b7613ea16bc2d716653ff65c485f69a33246468c8a3c9ff72cf44d8883e9ff32cdc2758045084219741b5807b140a0cd44df4faf968615545a183391f5d3fde77f8b989feb0be46db4ff382b61992503c8f3140d3fc619f846a94930d0c1ff418f853a081c0c746d99e0210645244665966a1b3414c86290d59020659a85e70cca1b62036c88b010201b25e8c0490745250659f83411281118e034869e88c30cd41ff41c188c6053c2308b7700ce2f120dfc1c1037e03922a8cb3f0aa210545e84fef89d6308a7f6c6691426033a7f5c59518220f1a7f4c2fd0cb618fa08ec6a5023a1ac27f3cb3711161cac4234fe5966e1cac65343bf877e2cea7f1c995169138b62b08e2c9fc32d1c0d4845d09213f7e5a384e1088628f2644cc8904c1021604780849fbb26545a046df95321b7a4a3c9470b8614824a3cd6b133e251a6b2c4e11ac93f6e26d8b851fb32c0459e4fd788660abc7eac09704e52a6e3818f0a89cb2a6c2724fd3968e13b42694fd18ab22b345d94fcf9b5a14c46564e2b833e1cec59e46c78d8e134a5c8c90d172113ee6c78b371af614c471544f589ea13ec08c4f6f8886113c7b78b4299430b942a682391941274611c854d179527264e489d116a93f3644a86f09f97140469e4d51954a354225bcb490f862b8c25b4fc98f5e3b7203acb3b0c860a1431b807516f939d65a28aa5185d391e7238e749f8f3ea4706409b8136026428c4537941214da45ccf070a9d09c617c88b904e13f16599833506763074142847917d5321e27f8c869f872d0c1a08cd69acf121c6b382609f832ccc210803b0e910f764c28b4087ab26545a042b1853a0a7c15883d507ba0a126b7c4eb0032006c6b74fbf85ea32827dec5f112a501b64b8828480cb01940364b79812a2de27a1c7f31e85027e283836b1651021e04f80869a1f2d0c2718a6394c62d0a03bcd0f037e01da543c34516751b2e03386ca85572a1c15382ab16a53eee02387489f6f3edc59e4fb99676229c58d4fb7938621c2597c65b05fa2cbc5994fb585de09da425c50109fa212c3834fb389fe2ca27d8c2f50c86024c0a686369f5f2d0c0a986949f0b3e145a44fad95fa2d242c28afd176525ee17c8883110a32d459b4979968e16045c1435f92f625e41af44bf967a0bac25f4fab84c214540d3c1a700b5305659f8c15080101b659f806d182a3eaa6f6cdd1047637b45534e7982f21c2c1474061968a2a9473c405580aa01842004fab80da019420042e196660b840764fa9875a1a4c6cc8dad1ba6176472381d8951717545454fa7966e1cac1bb4fa38b9e2a643ab4fa18a9a2c0457e853a8e3b13e426a45f58bea1c726c3ce17078638244018d8683af075c59b4f9f966a34245878ba0845f01341174f9d968e10ec27f84d8951722a454585b116020f8a7cdc00d086a024441b422384462cdc2984f9984661f241394a8d966e0bd45464f9791e628544a94ee79dce2d1a7cac26704b223127c9c98716813e465a48581144d2d3e59e82e504562d3a1eccb3301320bd465a432799e62ccc59a8d09161e0f620ecc3ad0d2636646d685570c1e39d46e485f5064e07644374b1989d62c627c7c233047227a27c6cb8910053e2e64e8a6a9f1326fc27584dc901320245a1497b904625ec1af4f878cd2398a7c2c5630a353e0645586dc9eff26145a04f71829618da669ccd308d102261308e29183a022277ec88b1df93dbe2fe8b449ed302fc4194e63914e398a7b2c8a70fa232aa7afc2311bb93d762eb88d290272a5c4094f5b930a2d026e3c2331b8d3d6626f83cd0b55378e2be8de29e97004c00b8f4a855f0f241e782ae9ea738a4512442b914e10aa7a6cae714313d2e22e8f149e9316042bd4f47832e3d164a182049e872c2c130442b8f9e27a2159c8830dee1d4a157c2b3055d0d2e2b0842b06953d0656087969e7f26145a0426f85f209ba79ec79d0ea13cee27684da90132b644044f399676316c6024f378c662cea64cc709193120265a18a9910113cd6354865f14e1024e321809305093cce36284d699b708b466d422f84c208bc66d4cab911632aa23ec31908f92f7614e829f184109be1378bdc9e632d4c15082f104e93cbe1528b2c9e5b284c6b580ce9c8306b4720897e9a07065c6814f2b9222351a789c6690f7a229c4bf4a4783623c4a15bc883148d0ace15b82b305093ca634584dc8a83113c2a04f1f96760c6478f4921847a24825efc99704d1226e44d880a8c373e0c2ea42d785ae18ec30d8bde9827205c40c8c13167538b62ae86c4995f08cc11c87ba8127024c65745db8bb609a2539c0b10c8529c65388a731c5934e60cb8d389e4f08f411f87f29e4b0be444580e49e470be43a44f2185e203ba78fcb3b0ac605cc1474b939676158c5c9483f9106351c41f4c499ba231247064de389ce378a78ec72f1b5a14c278dc8a7065d3c3e2c080c11e1d05be0d4823d02de372a5b8cb35022a2dc278cca9b09b53c5e0d085f69e2b141c5b485f71e2706a41304f0f835a0c4c64d4f0d8886136a088cb35022a0442781c8851dfb196c41f44ad9bfa0f0a15ac83519be0ad2091cd1f1a3a048c09084ad16993bee4e18e608bbb2cec57585dc83f30eb40fc4b03966a229c5814ef5930a2d024bec90d16761ef44be45018a02))))) (q (q (q (ReplayFast.packedGroup 6 0x2cfa167cb35027a178c354895485870b0c16781fca0c32cd450688ab1d9629ec2f68917122a18bc76084c504d107f64c2905b167d07ee5a288eb03fa07ec1b1505f8086082c418505d8c9613ac6b78bc905090f162f583c4a0b726544cc8a2698bb317459d5059a0b2261459f505985860b3c4ca8999144d41068208b369b4f2d14280850710b623ac4e18da682ff05fc4ae50578532290c315882085070a0c73f41cb9676229c31981ca8b6b28242da5055968a1c0473a50519692158c2e949a382da268a802d005166d412e4b98ba2881f3bfc2078f00905b0aec5d746278f121e045d140bb967e01a404b806501750e9e1e483a685932cfc04c854d08c10b0e4ca82c3168a2d242278b4685872d1c416844920962d0c16482c30cd626545a4845b08ba1a3c0668b33166a22ac3134c01936a0272313c6af166a28345148973154a189c8288b3a905b113c67d4815902a30044165053923630a661489de8eaf1bdc3ab5051968a2a9453d88f31cd12ee62838bb8a09f26545a4486f91561aba3d4c7a90c1a21ba51aca351669412e825904f1692110c5a349c993923c02827c9951681361659b81531b09413615487a71085412e826904b167d41364c28b40a0970b24167904b132a2d02825cb490a8e315c29a4d818bda3602824cc57019e16f459f4d49930a352459f504789c22c5a822c15108e504ae095809501c5410e2108045127d15be486856ea083173c3a64c7f98fe2d1a81fc501201140f61b58cc8a03b113c80e41858df2061271ecb35115619a453d490b84d2242c32b4df989d60dac6b8446f9686151c6fc8e3d08de053c1424e3d96860cfc71e46a98cbe1aa40c382988dcb2904372503b8dee405a67fc36b19fd0e9e19d83a68a2f138428b4c0b98161d2a81cc5810b0a2cf433489e8a06f245429b4c5f914a317a493c927166d2e1e59e8581170d36c613480ab02a636c45178b428f1b068c1b8878c835f20740d7874e9e1b2d1c2708f0ca06b2cdc2e78adc9f7317843ce847a9d3f2a0c74f4dbf9f7236fc58d5033968e1fcc50f50318466091450d453b969215a4575853b048a2cea311c169071e0d243498d8f0c4635ea817cb470fe617da816cb4515d623cc42d41a7818e00ec0d3502b846218da15bc7bd056d0ed63d583b504450e6e11987c9073540a659d8705114a290c2e54d59966604546ac40038ff6000c36c5027966e065c7745025930a2d02406c80d1691408e51c84a2a03b13ac80e502189da1892572c56915ca174a80fc299148620d411c8e7e8b132cec2c4862b15d61c2c0ef817d053225cc4758a6ea03b0dac58b501b967616243158a09154a077c75b4f9d8132274248ecb49066616f2406c91d159a2032528ca3914a118d62518592893718d424d4af7968219a432d8995166a2ccc7878b4894ff13ac2438af693f308ac4fc49fd89c63e724fcc9f9169226545a049f98cd6067c2c0893d1b7a2cca282c4f90a0a2d4a3d6c261009a362a34acb4306721a521c5c919121a0c8627580450f59087e4b38a7e842f085c0c4821f12521d04340838b13f20c844fe4f379692151c21e8f8481d32ccc17280e88523029c319829097a32cd4188830b1e6e1a921e2c95312be03f41e88bd082170f141e0810a9e0f153c2a2c5451e0d2d3e59e8b4f174a06aa5e9cb4917a614e27f8cb43087a126a06bccf301ae33c224dcb43050a126c7f85019890e3f7a80bcb3713621d32639c2e318e54056452860aa02715a4575852516752da65a3837516d140465a384ff089e1362229cb4708a617da262c5ed154a13127fac31900ba08125bccb4309c618d246ecb3308f22de41424135826e04d4055815311ba2d0a7f5c37112910d5617a83549cd715fc5a94207966e053c10381d68493091c12487f295ef065c57b4dbb875a36ea457c8af01862cda576ce6b169115a62b48b4515da2d027e6c15b028a2c3c3608b349f8f183411b8b3a9f67173c44586909f532cd43278a0d0b492e9e3838e7495df09a42f38a0287430dac1d0438f871e368c0b483491afa35ec5d38da493f32cfc599842113f115ae5a28b3b15de15aa1c5cb33008e0e2a036c88500d93b367668b488beb17d40ec4e8b9d162cf21c1cbc30705380e0c98e0297372e6c7d441a78022069a7cdcb9b1f8d3c5678a8b469d833b0459a4f8191163fd27accfcd166d3d2e7d98b469e3708fc7cd4d3f8f861ef469f4271910609c2681cd03168d3c0e7a58b469dfb0dac7ac442b88562cf2754c64d1f013a9677e8b3c8a8315045a44e819e362cd273ecf03167934e62278b4682df11640b746578e72195a213ce811679109669c8b4685ff109417f42fb85f6109a6eccea5169129b65368b4299b73aa45a44c5195463762615c8a71cf9217e22c824710bd174e5a485d30a6520365a48c2b10192f1e6288b3a912f3fac59e408587da0212043c0bd010d027e04f8b468b972cec2e5881c888f111c66d4839978e2cf2409c89710250ad641c82b496170dd458546d98db23bfa78ecf1d1959403e00e801904454036011801f04451e460bc81ef0f21249e02289269987330c59e500b92e60a64475809c87772d0c0a984ef077540265a385f7173e136a562c2330ab22b1429a500789c22e12216c42d1e0a3c1c3d78edd112540164458fe49ac32d1c2708d6088c3118459f483f907e) (ReplayFast.packedGroup 6 0x5d4358426f969216143418677110a21444268aef162209bc2a68995169109be5da8099169208c424c85a104de2d1421b8db0976b2cec50d8705168a3ce42278b08973f2d1c59e8acf033e0c346988a1b0b1e2d12565cf1d075a33c418f8d070692222c59e80c115e627566c78531210d272644a888b1b92382c4bbcded1c2d253e11d8aa71bd6200c6ee4945930a266459f854d124314e45ea851a919b2d1c7468bd5013d232e00c8021196121c66dd87948dc3417c59b46c79a822d1a1e2cd6b154a23cc50483c513e91aa680186d88d4f342459a8b33161e0fe2307cb370b862dca278c8f3154a339a22cc9c91dfd0cc659f83ed129d0a1e22c892084af232c4668d771d65046e08d8b3483cb1c1479c401d803a422a045cb350cd2284c35481e51d9d007600e8b35211219a451b8b40803b422c1438d09063e32b46be8e0f166e022c55a860f1aae2d1c0cb801d01162cdc1438d09063e32b470790891afa2ad43078d57114a2d1c0cb865b211a13c200ecdc9047208c46e88e091bba379c7068dfd1be60cac12982571afa0074344833120e9095e12b813d0e4222bc8138cf089e32d1c84b8e38816738047af8dea81170a1c684831f195a383c8448d8f016635f42ab8977161e0fe45a3865b0c1e2ab48078257176a221459b908d01162d0c84b84f08a1f2d145758e9520ad022e04580b300c22d02278cb471596138c3638e98899323cc6a844c78bda2a9439b82cb13850cc659b82f517e200fc4a242cb942623bc6b58952850f022c1188233168a286c5a04155954a327a054c0a9168d02ce1188b3a8153121c84d408b811608c459d408b859635f459b808b19e20eb46568e0f0152022c67883ad211208cc16582c716661cec7048e0d1afa1cbc59b8427046213c42ab8d8f032e2d1a054cd0912ee155c6c78197168d022e05982cb211a2cdc5878b470346067c0cb8b3d1b1e1cec452815520120cc468485ed13aa17b46be83491b322cf44528e091c1a423459b82331c52022c05486a70cd2284c14387bb065a2d0431986b108ca19f43f38cf303e613c2198cd8f1afa0c7c65685571c1e183c1fc900f155a3b4c12b41f3875a155a0aacb37033e2cf40cb88a50e76363c6be82330b0a32ec5fb907d0cd233cc65685571a1235fc70740b3859635f40598d09063e32b47079089058e1cec0f98d8f0aae25dc3078b0f201e2ab41fc82571da6422a059c50110e20b2c8468d7d06922cdc1198b47033e065c2638b9f09922cf47048d8f0d8e38344558d990166109c326872304622cec2788557075a33c433e8154816721c41658b37168e065c0cf8b3d211a13242638b9f0d8e363c0d18d7d046633cc1d68cad0aae383c714860f201e2ab412b908b168217b428086e111563a4462b86331426140464f85ed0a1e05e40998d151972239c41383311c22119405941558bda1b845098d83213902ce0598154a13b17b445a89e50e1921c61658b3710e2067c5a34f27930a2cfa438cb3d059635f459b823310e208c459d8b3d211a2cdc119865b168e13f47938b9f1fb632ea438cb3319e62c3c1d68cad1c1e22bc39d8d0910e22d1c5808f2717c50b2e165823f047a121c5a342cb84720b2c118908d04662cdc18f8d0916762cf41d68cf3168e33c484e8b0109d6134a850c633213f2854358509d942617b459e88a70c9a210468686850cfa277c6c1cd830d61426e59e83ad19e60c7c6848cc9084d42664fa8b40a12b2d1c2759010859742346be8b37195a383c84490951b1e155c307900f155a095c84582cb1a1225dc58783f92132425c5a35099914a196c71c4bb5914a16145da90929c732d1c275897909a6161471c42cba112422c8468b47212e2d1c59b909905962b4284cd099160213ac2695099914a08cc4838d0d13ea2d0284bc36f06e238a284ad08d166e2d1c27f9091168e0dc45a3836f1c51424e32d8e38891b196c69642878ac60a1c246475b9afa0d24656875b1d0542465a384eb09ad423e32d8a09179917762ee89f492fb2d0c46c8a751029168e59d85a312f942368468b4308862d1a846cb47089e422c0308b40a11708c459d4ceb99d638323adc77b0eb6363c6d2908684b308e41188e991675095e6e48239046237447048b3b1bba379c7068e151bf9074612b825903a1422611c8b3c928b2cdc6f98b6104a62512843cd991b593b3e59a86611d9e09a2842c0611681420e4fa8b40a103385c11c8e08a0ff33cc1f74815902a2d0a707c23904623824707507d863e0eb46848ff18c9e33ca5edc449089e02724fdcbdb167920de45289fa87fb0dc462140af811e20da019c03308f202bc1fe45ad8042008c00e8b430a8e3fc2187cb330d9a16b2181c303061e2d4a323c647168541ee2808d3aa0f3140463d5077967a22ac305507599e222ba348ceff1e02106477089d30d21411e1b590469c97392c77050739bbe185a58dc8b50c662c6a838cdeb1c0141be3448e1499831bfc6604e1d9b763872836cb41167a2d145a48b470b02113c0fe506b96920914828432f966a22d4197506985862d027a0c72b1e81419e3458a1e876b1ecc1da4691957a38c230ec9e70c3a1a42832c91906d62d8a831c421131a2cfa79ac97314dd3a365a3850706d61092722cf35166929c62e98b3e93232cd44b98a711c891aa659a88a71d1914ce2e985331322)) (q (ReplayFast.packedGroup 6 0x3adc0d28121161e41a483183370c7e2cfc7f68f2d122e0e2c38281351286076a195cafd1eca1cc4399852083bb2d1c47b8ddd1bd6380464e8ffd065637d42c0831f0d263c747e78f8d13aa35ec4528b351c7a06b484a84eb14d617b43fb87ff10022d1483481a5154a36ac64d8cf303ba07dc7248ea891ef20dc47b4f87863e1a4a615c31f075a34246158cf2976f2edc8158f0f16922bf47c3502b9f0e21b451b8b40976f275439583490d2635ec18f83ad1a1233cc615870d19b22d22386cb010e5634240aa8b450c9a17b40cf88a5203a113c568849112322edc28081c70e193e1e441872b15ee3992592c995168120de0d682e50b0241a44dc437f91061cac41b837f19b22bf46eb8c85205520de5a488371f0e05545a28a191a9e2cfa41bcb351a1220dc109831f1bae13ec59248f793aa20dc47b8692a09b375c592502b8d4e2c966e982b893f3409c6e48ecf1d6627e41728b2506fe2d1a592cb49168e160441b8d07063e41a43498d3513a927e65a3822b05ca2d3c59a8d07063e1a4c4ea85ed164a0bf412d8b40906f3c3c10989d51af60d221bfc7bd11062bf4815837f1e3a35ec4fc883686ff1ef4441831f1a12229c1bf87310e661482815c88313aa1cac732907d0d25409e704858d1e9a37241a25017995a0d12801c169071e0d243498d8f1af635f418f83ad1a1233cc30888cd16913ff659d8ddf0c1a41c27dfcb3b1bba1ec483842ad855a403c3d9904c9f1b3c3c6c789d51b322cdc45b82131bba37aa7afc63315d633927a6cddf1676002c30688c09e37029c35d8fa89d9f002c6eb88489d9b18fc6bd4aa79bae37ac5534eb7966a342458781a49d67377459d800b118221243d88dc91ba9302e6058b369d2b1584150490b8e0e242a300c8a50c01131639b88ab098922364f6865b185111de4468b3688db2d0c21d8fdb08ee11b2371c6e31af10d5627583549d23004c78d4a9d8aca2d5454e895c871b10cc1c68cd29cab1cac39d8a31166d38e68398b3a800f22740034ce1954a33841bc82989c2326545a042c985920982707c0990a9a2fbe11e8bee9bfb11345f64c438682310a4cccfbf05ea0534142847913311e9e09086890f4e1c826fdcb3716863ebc5468260995322cc6544dbb954a3a8a3d6c9bf0f5936c62438a3c8e472d24369c435144d142e59e89c3084d05860cf8e2b0e45050e0a1816108ba20ea1bbcb3715821cac44183770532173428586d3015613b42344dab827a04e4452870b1e81104659b833b09d610426c1c66920ed35fe02380450e9926364c68b489017202c5fd87ba8a8b3b74459854487272ccc022839301c9355659a85e7115628d20bfc17f12a535464868eb696372c6c59d41bb9666173c0dd4227844e38c26a0cb490a9210f41188f849a630bf432d82d08dcb09a437586e49a2f2d1c2c08ffc99f3153450ec3d5124125062c08f8c911f38c46d08d77111d21fe04c8bca8b7316e459f479ba01e1ecc70a4663967e10844a0462d967e16e471444619a2e11822c8cb47036e1822286c73719f10f865a383e114390d365a2834d0a190cde59a86630c5a29ea12ecb3705c61b5212dcb35141a0cba12acb43002a0cdc6fd425196922d0431585911aaa15a462b89850a72153459f400784ba096c12a82510f3621fc0034c0b98161d424cec4a309722a942f2899c9a4b2d1c0cb901094fb05a41c783490d26363c53e8d7a96cb2ccc04c842105ca2d92677cb330c321462655c45d1b55318659e865b18c1300e17a86a28fab013451846b98faa22ac655468d8d721a32600c9b718011bee6708c030df5339e042868a9973141c7ad8fe1086a2cfa658cb37025a047c54c85c7202d2ed617c888310092e7e064869695df15a457085d28b0f0f8c2c383b2957b347c68e81210da22af2573cb430682138421d8cd30a2210cc6b143c78cd641a41e34a4589da13842758b43166e22545224835906a0a8c59d4987930e2d22551cf83168e2d241188fa5093239542218ecc95432d1c1b58be294332d24580823120a2113c5a3498d889e41423a1caa111622bec7a6469d91562bec5738aa3143119f659d85630d3919de0a6902a8b73108416445718cee2d244ca8b40832b16e42b8898d12322d1c59f81951a4a281233bc1751afa35ec3a18da51b5a222c5af8b9f02ea35f44458b3d047235ec33e8677168e16cc5c38aef062d2e7e67883ad0d2606946838b87168d2bbe1888c4c9597045c4ccc03f01dd21462f688b52141213e2f6909e85b7064c16d484d922633ba0e3c8b5038d05d60ba8b408d0b30740774683833e14aa1aac9bf09a909be5528b44838f17b450989e482eb261459f89951692264c5a38f1d075a33c43428677132e283433e8175130a2cfc4ca8b49132626645a38a0d1e3a0eb467886770cfa0c7c68382f913ba16145658b3704de2cf45678b9706222cec31985ed0d6105d64ef884d110a222c45589c3166e1a0c2c08bf7046605d44a28355167615a42b18b430bda1ac44da8e75038e35aa426cb471e3a0eb4678831f1a0e2cf42c08acb173e2cda0e1c1c31fe91a0e4c28b3f132a2d242a683ad19e2222c59b88ab1232266450686770cfa0c7c6838683130a2cfc4ca8b49075a33c418f8d07109e416c1098a1b19051a0e5fb82330a6a2f4c5a281751676021434582bb032a13144fa41758c66) (ReplayFast.packedGroup 6 0x34ec5a284490a0216245a040cf968a10c442689f5168101ce175804501162c041218b49019e2d1c36a8b4703260bac0f481ed03d60b746a28491118e093403940cf8326022c580824316922d1c0678fdf08860dc41b784911d5a079c59340cf826a3a4c1218b4901162c040c99095168a2d1c27580cf05d60114434885310d621844368b4310121bdc54c8b3f1f46083c0ed8b4918ae08e46808f0f1f2209b44908b3b166a11242b48a1306ca280458140cf81162c041218b49019e064c5a38fdf08860dc41b784911d5a079c59340cf819e04d474982431692064c84a8b45101218fc59f40cf968e064c175804504862d2409a8e930daa301c64d826b03ce06fc1c08d448117022c834832b019e18fc59f89851681033e045837f04862d2425f832b19e60eb434981691af63c746eb8ecf166e220c04581351d26033c3de87c70f8a21944338b3b1bbe08ec7628d5b071612da25fcb351e1e2d1a25bc62118522d021c5c93b12721d32067cb37115619a44ff408b865633cc1d6869302d238241c584b7065633cc1d6808b195a220c3958522811738241958cf3075a1a4c0b481750f7a229c045866913d1022e1958cf3075a1a4c0b48e0902ea0dfc1218b49026a3a4c5a387bd0a961cfc17a8197008a13ac41881e9114e1cdc3bd8779119a022c1ec8b3f0a1a284c7f680cf05fa12fa25bcb371af63c740ba87bd114e19a44f4438b9c120eb43498169166a342475b8b0f1f9e3b3c0ba83610f7a385c82688af121235f21bfc32b19e60eb434981691b1e36647e78ecf0af20cac67983ad0d2605a46c78d991f9e3b3c1218b4906fe0cac67983ad0d2605a46c78d991f9e3b3c1218b4907162cfc25b872b168e16042db906907162cfc195863e8b6f13ec8268dd308123b148408c4b1aa626346ef815516890dfe59a86a7209a374c7628c4b1c8e0dfc1098b468af338240ba83610f7a385c484904d166e35f435385570a960fbc1ec8b3f0af21cdc07845798f7a1cfa286c98f0c410dfe6c78b371af614c41bf44b7a0d20e2c59f832b0c7e2cda1c5c98516810dfe59a8d09161e1762195c65b026a3a4c5e68a0916810b6e3958ac10ead0b2e30c8d9282eb3b3c0ba42ad924a12e2129cb37110640ea121c9951681090651584b683ff36641568dac83bb1aec6264195909206520bac36102ea385a0e8c2eb0d0506ae70b8360832b25dc1b041759bae08ea09ac1351afa0d240b482cb026a35f41a48169166e01140d5858d1192382c70482eb02ea04d459b81ab0b1a38241758e0b119201140ee8b47033e13ac77481d104d6090459b8e09033e3ba413584eb008a07440ee82eb032a32b418f8d091a0e030416e80fb19ea03ba0cacb371c12067c17581dd1c1635f41a481691bae41347df894f032a07fc67983ef0aae363c69a9059168109061208cad063e342468380c105ba03ec0778421204a2cfa120cb49166e067c4528d7d069205a46eb904d1f7e253c0ca8837166a363c2f6855707de33cc2bc8b4082eb37246ea8ded195a229418f83ad1a12341c6798175168e067c36a8ee91f1a2d243e88243048237746f58e01116e37cc6cc82531c76363a165cb3b1e9a163446482cb047638247058b471afa0d240b48dd7195a0c7c68488ab075a33cc0ba8d07166e067c7748e730426200c131826b16923e6412142cb9b9237547fe4243863e34241d68cf30c9a2c0443d87390e6e1482120c2131692067c06082eb0ffa090412184871a762b4428081ed168a1314194852083ff2cd42f68e0b114a15e45a041dd968e38242c08b49132a2d020d5c1351afa0d240b4800b166e3b3c7598849195a375418f8dc91a0e06ac060830d045606545988b46835735f41a481691d9e32b418f8d09075a33cc2b888b5166e002c4248dd505ea37247598045167a379432687bd16022d1c74c816109d61ce439b8d8503a22d0c2db80f1167e26348424195863e342445a83ad19e6341c3de8195160230ac2868739168e16042908b48832b200c0cf8b46826b04d40b4838f06921a4c6c78d7b063e0eb46848cf3059604d40ca81ff032a05a4349831f1a0e03041c78d8f069235ec0c982eb03ba2c040d541ff94fa188c0ff42cb9c12400c2c68b3d11161cac455864d0f7615ec3088b490bda30e45a38197212a2d1455282db0f9a1f3c1658c5a85b72a9459e88ab0bda2cec6ef860d168223047cb88bb122a36246e441ab93722cea0cac1690d260eb4679831f1a0e34241c78d8f032a0cac5a48f0f168d06560b48693063e34241c783ad19e6193c68380c11b1e0d246bd819305d6188c16d81ab16922cec0ca867f10a22d02195cea90e561ae43eb894683bb05a434983ad19e60c7c6838d09071e363c1958b491e1e2d1a09ac00b026a409c0ee90271b9227e42c688c91c160e2c6e4902713f216347058b4711920dfc41b8b2516910e2e6ee8aa7176e2d1a0eecb3b1e9a16344648e0b1ffa375c5928b4911ee2d1a09acdd5109216344648ded1c12382c7fe81351ffa38247058b470b0223dc6ee8deb1c0237d40ee8d091a0e229c3348f8d1e1e0d243498d7b075a1cac0cf8cf302aa1c345a286dd089e1fd483c8490826b2d1c5a48afd0fa20b9409a8b491a12341c060832b19e60eb478e8ecd1f262cfa09ac31f0d263c747e789d51af622943958c85035a01142758af719e6))) (q (q (ReplayFast.packedGroup 6 0x30c4c28b4081872cfc2a68c57176502a61218b4901162d1c227804b1602030c1198231047e08f40f480a881872c0462b8b4917a62d042a68985167d016e0458b470216012c7048b0104862d246be834902d23b3c6eb817506c21ec470b8fbf016606fc0858d7d069205a40258e091d9e0d8470b904d02ea2cdc04581351d2624345fd805b161e06140618cf30cae3b4c39b89f5168106fe5a28c570931061668481351d2624340e3410b8096022c5808243026a3a4c5fd890d037e012c09a8e9303b6220c0458b4700962c041218b49026a3a4c085808b026a3a4c1218b491602012c5fd8185068a079c59d8b47032e42545a28de9010a2d0451d81dc83cf2cfc4c28b40821735ec78e831f075a34246798c570b9e079c5a38b4916022fec0c28de90215079e5a2844f09fe3f842488f1303422cec5a58dd91b61076e4ea872b0d260c7c74181e71a1106fe656831f1a12315c4ed81bf195a0c7c68485ed11560eb46798d7d06922d1c59b84eb169234946c78d991b5a299c0ed8b49089e376466d839b0151076e59d87bd13ca1d6c5c841bf968a3b2c5a0410b96922c045fd8185168e2434509810b075a33cc62b89d7037e076c59f89851681076e509890d1692352c0428b430d161bdc54c8fd10c8e076c15641bf910606fa0f3c90f0f8a27d45a041939426220c6c188c31a8d06164868b351a0e284c18f810a819f079c04581351d262434335804b1602090c5a48a1303d602f405f80cf021606141d68cf30326315c5a38b490d160e6c66d80a883272cec3de8b411326265c2854185968a071a067cb4716921a2c70480cf14262434704818502d20d246be88ab1862230c6c440cf968a064c0b48ecf1bae05d41b087b11c2e02cc0678fbe83d7284c04581351d262434335804b1602090c5a48d07063e042c683831f0d2605a4704817500b507a634981691c122cec6ee8eb306c2385c80b8aa683cf342418f869302d2022c5a3824316922cd405f80bd0cd6012c7048b01026a3a4c0ee8ecf1bae05d41b087b11c2e02cc5a08985167e153462b8c8c83bb342418f8693168e1a2c6568f1d13aa30c46bd87d3090e0b0484c41db8b9e243c44285e30d323ecc30e86190c2a2cfc6a58b43153226044c541c79d962d020dfca13121a2cec3de88a70f762a9446185a31385064e1a48d7d18ae22ac4d2834507362cea0c2cb491d9e375c0ba83610f62385c0598d5d167e153462b8c8c82171a4c5a38cad1e3a27544558c311af6065c6c4909511862d1202dca371681012e834804b1af60d240b48b3700b62754767808b10a604d47498b4710d621844368b0104862d240e3836b0216071c0258d7b069205a459b805b13aa3b3c0458b4710a621ac4308b0104862d2409a8e931a1206fc67983ad09f641346e984091d8a42046258d53030a064c6ef8c9f1689042e18f84fb209a374c7628c4b1aa6391c6ef81db19e640d40df8b43166a3c34292830d051a042a0edcb371af60d244ea831f09f6374c2988d8f0bb22c3c51b8b40837f284c2f68b4706d624347d38b3713da173c81a8b4b037e2d0c52a84a315562d144af88e919c1071e09a8e93121a012c045885300b63e9c59b8d7b069227545a3816910d221ac4308b0104862d240e384fb063e0eb46848cf30bda27b42e79035168606fc68a80f1058e35245a041c79d9e2d248268dd308123b148408c4b1aa6377c5a08a09030a354431588270326338c5a241bf82b60b2a0c9cb491a72158c299418596922a945a2844f019f158c299405b81162d1c58082431692016c7ef837106de0ccc6a48b4080b7012c0678b3501162d1c0d68b3710a621ac5808243169204d47498b430dee2a643a68d7f123e24bc62b8193168e06b4580836b143e3cfc283805b0d162cfc26a854d0842023c0c2419381e2255a0c2c39707fd033e5a382431e1e2d22039c65f0309012e039808b10d221ac4308b0104862d2409a8e93168e033c0df80cf01162d1c0cf80731b1e0e3c175886910a621ac430886d1602090c5a481351d2624641b8836b06fa0e041b78ead066603c40c98b0f0426012c50985ed168e067c1758045042603ec59d80e702aa071c63b8b450a02113c248404b9d66342418f869313aa375c4a784091b0e0fe40ed8b4905f62d1c2758045089e1504719849109ea1bdc0778fa304d6012a0edcb4520362d020dfcad112f234ec5a28449088614045a18431037e084c59a8b1513ea2d020dfcb450b122d020c9cd81166903c65a38501154a320c24840cf81162d1c0cf80731b1e0e3c175804510d221ac4308b0104862d2409a8e931afa301c1a48d99019e0c7c6848d0704263acc0788b49168e0c7c683821316760eb46798d0910da2c045568a67032624641b589db0bda071c2898b4083272d1c68382131a122b445a28e4d168103c66d68dd7129e102484082dd16f609ac07d8b4301de0e040c940cf81162d1c0cf82eb00e60114434886b10c22c041218b49026a3a4c5bd8c9b1686033c186819306fa0e041c183dd0661033e022808b168e2dec5a1819f05d6301c13580731b1e0e3c6568ecf1afa155c430886d160204d47498b35019e0e040728b350702077407740cf95a206fc59a8d8f1afa155c6568ad11a762d142808431019e33cc31f83ef167e354c07883291bbd06fe76280cf20fe41320c9cad112f2) (ReplayFast.packedGroup 6 0x21e21d6c3ad1b5a36744e281f2894f129c39f478b8ad2158c42c46fd8ad2158c37e475b8aba1584596474f9ca6349c27a874d8c1a155a39fc54f00063c12318cb351a0e2d7c5d0460b9b5a2c8418f44019c462c841f74097812e100210bca2f013e297452c8b411ca227d2107cb3b129a3c7a0c6cb4709fe3f8204fc09f1eb62cfa04fc18d1456027c5a4854d18ae2f4a0c6c217031a2cec5158b49168218c44c082bb06d238a20c6c09f168e28ac5a4818d046226320c6cb41130a2cfa054c88b0c15027e107818d13020aec5158b49042e029c04f8a5914be2d1c054873f101e0c4433e826116820da44c28b3e8b7717ac2dd892904851cfe5a485850b02241c11988071692160459e80a71e3e1ce42f5878a841f28ac04f818d13022d041078b471692004c15d86e4841f261459f409f831a26045168a2f14562d245a38581167a16140548217014e112459d820f1eb62cfc39f874d046631145998683166e027c6dd474d8b0a2d1c2c089068e831884446473f968e160459e88a48d071a0c59e420f967606344c08a2d14562d245a38581167a161452c89a1065228ac5a48b470b0206344c08585145a28bc52f8a59041d1cbe8488369137d083e59e8b3b13422d247ad8b3f06d2291c107418d831a085a33ec2470cf902a639780a913011cbe59a8a5d145e29643978b3514561cfc10b472f94261cba39fcb4716920aec7ad8b3f06d22d043198b3b0ac62534195473d929a4142397c11f1ad63652129cb371532094a386d06905b91b9621a869285670acc59b46dd8152260236ac4b704751ae615d81a3107e2cda353cb490b0241aa18ac315139e272c14c4699967a1ce46f046938ac608c467c4623912a40d22e3c5c715b9085e5158b49168e085c59e8581089207f45a04217968e28ac5a48a5f145e29645168449181e188c5a0861d1412315c4c289f51ad6270c59f85eb01fa090c2a68f9117a63e142c28b3b13be229441c82170f2d1a360f98e22841f229460787cf18b631944e185eb1072280c3cb80490e822cdc275820f03a51a0e4d88c6084a7171c129465792d6290a311ca2b1692296c52f82330462144230ec997168117d65048d508bb320d439345579bba388a1c9c393168d144659d88a50e9d0e4e2758ebe84872a94479895e82c313fc7a340b388aa334c5e2408b9c4e23ec45083b30b6217547bd8f6b1ec210f4288405b9676377c30680539bce12b2025c08b0486012c5808b4900b62d1c1b585d91b1e17d42ab8d7d0692366402985b71b5a36746848d0714ce2ab40f98b0b19e602cc2b888ab168e0dac5f18b450f7a1c2c3ad816103d22d0c2878b4081672cec32b8d4f167d014e2ab8d7d0692022c58082431692016c5a3836b009617646c785f517c62d140058bfb026a3a4c7048579035612fc3de884906c2385c15c8053086202cc22484430c463a6476987ed0fde1f9c6798c1703e629d47128d9b1f9a0f746848f5f168102ce5a48231168e13ac26986c30346289430e4053809617646c785f51c120bd42ab8d7d069206ac1218b49046215e40458b4700b604d47498b01168602cc0f484430e7626fc5768a4b1da6023402983928caf2d241188b47010a1a2c3618a248c471ce44fa8b408c3b3c9c5a045578bb2363c005804b1c120d142ab85d90096220c6c781351d2627542db839b1a1233cc12a87c70f8a18842e7872b16822c444fa4557897e155a2face09166e35ec1a285310692421c2bc45d980b6022c580804b1d1a2cdc2fa808b168e090c5a4805b16023a3459b8d7b0bb20c7c6838de919720dac2838f5b167e04d47498fdf16862a6437b88831e060214130868b1fa20d3478b8647126a1d322facb3b06890c7e18f8dad1b3a271471b45d9826a3a4c0458b0100b62d1c1b5824316923f7c5a18e8d166e220c37b8cb11af60d247ad8b3f009638242bc81ab14322d145a085fd13e916de7c38d991b3a27546be8e3683f32cdc6bd853103f1168e1ee8e251afa14c20cac8bb032906ae23684b710923efc0d5457988da12dc2abc849047606aa2a5c4fd1b4d06967c381a48a833b246cf453b9d9236ba299cec911a10e461c88da084af2bc412b452595e23ad2286c89904ad13ee44c8eb4878737fc1e144f59bfe38321c7c38f1ba912fe1c78dd680170e3c005416982d2375225bc1691bad11b60b4800a87f322bc39e43ef915e1e521eec8af1ba50eb61d6872e87370eb4349431f863e1cba1cbc4ed0a02136a1c6c46d168d0e2e1b58ae6870b2e6c3d441b3836639021aac355168d0e0e1c2838c86ff1efc372436d8faa2d1a195c94516910b3e09d82ce86531f3c3e68ea2856f0adc59e42fba0322d1a165cc5f16790ab66c48b3c851b1f14814426d973617d20a1c1a9028509566c18b3c83d7066c65541e99dd62d1a0f3c01f119507768498b3c83b733fc5a341c795ae2a520dfcae10a75069e74f8b4483270c4c5e8418586da069a0bac9951691042e5678b3c819f1a3459940c392422d22059c01104a902be11689a28153265c5a0405b8096022c09a8e9317f6243402d80a9168a02bc0b48693063e30c40c98d08815f02a45a2805b01162d1c08580cf009638245808243169204d47498ecf1bae05d41b087b11c2e3efc05980c31692110c7b7880918ae2cfc5a08b490a9a14e414680af1326323415d8bde8187)) (q (ReplayFast.packedGroup 6 0x31b463e811716023eb41c680d8822f30a448a8dc481d7248459f8b3b16863bb40db81a3166e06c46bd834913aa363c0158033004a2f9c67881f3124a382425b89451c2e3a4c74d85251666110c2708f1100162124204850d1dba175c1a08b3d005219045e7854907163d44298883701161cd42a082271dee3b844708a9b1de631b463e80eb0a4618442d98fad071a3e9406c40eb92422d0c221803309c200ac7888edd036e38240d881a3166e14c46bd8d8f004a2cfc5f38cf103e6022c749834913aa249474d8735044e3b8459d8eed096e251470b85250a823bdc54d8c7d1ea2002c42484090a1a175c4708c6d0c1a377c2a48fc30682308c22a80b7005e0e2c59e8d0907ce15142a780eb16022bf41c68f831dad03ae6848853004a2d0c019802b167e248422184e1167606dc5f38f511e22068c59b81b11af60d244ea8d8f19e207cc4928e09096e251470b8e931d36149476e853101161cd42a0800b1092102428685d71dda3bdc4708c6d044e3b8430685491f860d046118455016e00bc6ef83e71f4a3e0c48f40d99f060fc47fb83b881172cec6ef860d096500ce0db81a3166e11140458837128e03642108947088a24840db8b3d03462cdc045809b106e242459a89710052009401580eb0cb62cac019874881d711140db808b106e2d044c986b881b32cf459985190fbe3a92045c1b703462cdc41b844512e224844a38b41167a00a4012802b0576026c49a8b3301b220dc01281a3036e00a459b8445128e2cf404d808b0cd2148c792891b0add022e0db8b3d128e068c59b809b004a00a42228b41126a2ccc075898f036e2cf44a381a3166e026c5a189210a8e08c44038837004a00a40d88d8f1c1235ec1a489d5096e251470b8f51088a253c49289711dba002c424840904ae175c5a08eed126a25dc69488b71d3a14946d98ef711c22cd4599811708f21b6478483e9011626545a0408b9686251c19f84451242151c5a08f511e2231f460d8f831f4a2d0c045890d1412130482440eb884203aa06ccb3b01b219a459a8421165600cc3a440d9967a026c41c82cb1e4a244482940339686151c22184e11f860d0401980d8931f06dc59e894703462cdc04d8b431242151c1188807106e009401481b11b1e38246bd834913aa12dc4a28e171ea211144a7892512e23b7400588490812095c2eb8b411dda24d44bb8d29116e3a742928db31dee238459a8b331c223e947c18f1118da263c54484790db20cfc7848c7d18361384045498f966610840754977967a2cdc04d85470462201c599802111a227ec59a8479084203aa49acb3d0cb624d24b8c9851681253e59e81f31c6e33cc7ff8d08928f2d044c28b3e888b251c0db8b3d17f62bf45808b4303462cdc41b894f036e068c41b802500521114490494f9666222c62b8d4b0b7a2cec1198e96928f2cfc4c28b40888b108459e8445114a2cec5a18b3d16022bf462b8d4a888b11145a14945847637b41a28dc89273183462449258a6238944a24445967a2bf45fd8b01166e026c7928caf18ae16f21c5cf111f06251c76e81b71c12068c6bd8349166e06c44ea84b70a62363c49c8cf303e6389415c8e1700162124204894504ae175c0158025167e24947d28f63168a2484014883716823bb45048b3316862f9c3ac85471c1235ec1a48b3713aa12dc2988d8f19e607cc71282b91c2e127c2218f51167a253c5998b4317ce243459e8b37104a14947538e9d116e1384320838b115619a42f6857b058a11124a7cdb31dee238463688f915163dec7b58c1b18fa3c245998b4317ce110c59e8b371dfe3c044e689d315821384320894f06a125162988e09128a0d147428ddf12d7379c4abc60d1a4d253e0558476928f26145a049459b921d3a49dc5450a9d24e60db8b3d12722c040d18b37124a24845a1893b128a2cf432d8233015222941188b3a928b315c2de493b9682261459f4939968206dc41b81a3166e318459d8ea5046624945a28b431272261459f493998ae3cda49aca09179924964ca8b40916f2cdc2988e091af622dc5438326924333ec5a043ab86820eaa48fcf5116861514459854f1e163d5459148ef91de05fa484cb3d0cd2378247bc099157d11f623e8b3a86db2d1c009800f03360db2474cb3709c6081a468c021003e006417c88831116024c59948cb8242088a461cb470a0e402227dce9b09f522de5998b35161e33cc6848e09166e14c46bd83270c2e0d146ef489991322cda457c72b1bed22664418fa690f309345c4486d83e6388c6b48ea70f822af41f34867801e253409f48659d3a1cd2429c995168121460428b88907b138c58e458b95c6162a2a2cca90a89147e1f78e230242386206dcb3d0a3e2e9440240d981b603641d543bf967637341df483783422cdc7154073966a17b4039811a815302a459e4831966e065c27589708fef3b1c3fb853290370eb44ea8d7c901314c471b8e22900f0a746a14803853e3f522dbcd8f0b6d20061da8e228fff36cc2a087f79aee3aba0c2c18504c11a1e2708d651846246c34347f584c2013468747f18a022e123f7c19f05c60b723f6c8ab0e561fc23ebc2f9110617fa027c1b7009d1f5621d84fd06d6401a3e8c81b0efe304a3d4c0ab0dee2d0c2a381568f2f239c41e4795966e2a64820469b85621a6a0d3cb4510b6069c6d4473f8fa2) (q (ReplayFast.packedGroup 6 0xdac59d873f010a291c19a8961030a2cdc7ad8b3f08422d044ca8b49167602145238335000206b40d088830b0a13041d08b7308621d9c49e418586d62cdc2838f191afe0ebc58f40f1966e2d044ca8b49166a283407889d70cea2802078cb3b166a19a45258b371eb62cfc441836b0a0e2d044ca8b4901e227ec71e87f90b02287c16180a71fc2116c1ad818481e32cdc5a088f303e22cd450686f71106292c1b58507132a2d24580867509221b1c224872b0db603c43a981810c521d8c01541f1966e06b459a81a112122d0459a874311e63c4c59d81ad166e06843348a0d1106292c1b5850716022be44b581f10db641dc55281ef1c5e029c119828f1cd215a42248a510ec639d2528cf3b0565292e5a08431141213c44fa4a4992323d2a516c9770d510a5659d8563052a1a4a503c9970cd2264c7fd42c9967e108421a82c8852b0fac59d8231086a25d40b682630529280659a86691d011fd6847898516021fd459f486d96822d142268a06867f0cfc5a145e38bc61ad485041419d4e342459a814110d927e61a083fc93d70fbc72f49e980ae1e3238fce310e3e089a4b5c44d12d5219e22e88668e8b270c3a249e59362202a4edccf31f3d275e3de89d6900320046b449d7914e40e24b3cb01202112964b48967110212920e3caf9038d0bfe27482fe91af1ef445383008ceb235c33a47b38e023d02154c269136230d20a0c7c1131e0aa45b5413f84c21a2c0a0813e8f573cbc21945dd8f561ecc2ee46d79a3e1b5c68e471f966a342438f49cb9d4e209437149c592422d0a103cb370842081a4dcc04918451c7e55e871e93473a747578226913721f444d498f9bea20d46f94023804600846944977827204ec4b7497182b605744b7401b8032006c694496b882a2d244ca8b408dc736cc77884448ceb10545a489951681105633a82310829177666f8222882b10542f485dd082a2d1c59d8f13080d17765a285dd168118b65a3824d20cd105620a8b330cea2cd45a38de90a872cfc11e84350c5910564c28b40841b2cfc10685431286025420a8402838f27ac0e34207808a081c1a086e28397072c528489198fa3e94448412b82562cca4a7c14502721fea4a3c34d129924f66078896926b2e3c14c45dd96761ef42ee4921808a10841a09043178235e233acb47168226145a08b3312422cfc2f8893508b611742f68b35010a307433a868a926b248459f899518ae15345d9492196822cec49080608fa32cec3de862b104e1f42490c921130a2d02490cb41132a2d1c59f8407089e06a40d88a24923f017c7a249118f0a113432d89110f7a21ea488cb3b1682247c3c2844d1222158c5a3844f0462174a48fc985167d244632d87c910f5235e5a0898511ae2d02470cb4111af196c226878511c22cfc226899511ae08cc4c68b4691c32cec3de887a91af196c226878510f72d1c4bf8406908b394c4ab4833911e3b82305cd990c15078659d8aeb140107260e481e08bdf17bc1344807848a0b0c49e41c382da070c41d47ff810a3d0a3facc571a9513766ef84dd16751f7e5a18ad911ae2ffa3dbc5eb1d611ae618f83ad1a0e0214678444d889a33ec5a0444d889a26145a0444d968e1e1435c8b3b089a2c042c081dc889b1de444287850d722cec3de865b10f62bf45a0880b167e11345a18060889b315c226473f9bd2339a16ec30b05860b7235cc6b91682196c3c288850bd61de43dd87c513e90c5642283148d732d0459f8b470b0209141618d010bda2cd45a28aa50ef21dac3c08b41058616040d688f3110a17c459b87a90b521d5427280490d720dbc1b8899518ae1cfa35ccb4511e63f7c26a8a3d10662d0c0fa868b00c21ae473a473f8b02247439f8b428f3f166c3d884ac8e7f30bc2b48bae8ddf25cc50846b98ad211f22d4cb370ed62f622cdce2500b5093e1278dc28ae701245a5456f8c56304a2accedd1b65153e718853a887f0dcc21f4545902a156452444d1994a1342033c3410a8e019a2a0cb3f0842023c08944179dfe105c78044459d36111228ccb3b1d2635343ff89571d351376712896a8967389472944978826088a0bdcef718da3c2463e8aa280a73744029417782f605da226cb471fbe3ae42de415f82be15ca222c5250ffd101e5a3844f092d0fc65a3844315910ee627f8d0a871b2d0c1a08feb0fe90e2e22487d2867f1134531417782ee122a128c48709b9046e59f83410a8e101a08bca2f0ddd044e59f83410a8e0ffa075cb350146045408940e1890e0e4a06ecb3704c226fc54640d99156046a019c0dd01c21eda017cd7d075900ae221844f0b522d0a014cf7f1686248401984e10716110c0db8b3d0362068c59b8029004a00ac15d8837167e2f9c320834108aa2ccc32d802f114a3184385873f015215ec6578af915f63f6c1c68fa118b614042b48b410f26166c54088f10f3e0944560402f836e068c59b81b11af60d244ea8d8f005600cc0128b43167e2f9c67881f3124a382425b89451c2e3a4c74d852509c2248422185491f860d046118455016e00bc59e8b330cb62f3c48d8f1100162124204850d1dba175c1c58f510a620aec59d8ddf16823bb40758dc91d423e9406c80eb1b922cfc5a18b41036e2cf40158033004a2f9c599865b03462cdc15d88ab13260ab206ccd090c2e1cd42a082271dee3b844708a9b1de6) (ReplayFast.packedGroup 6 0x9a43158725196e09e414c8973030a23644758bdb112e1eec58087e50fc640840f4864680af2d047f180a1119a2d1427f80a100a22d04504890d054a19a43358bfb0ce219bc59a813f089e02d40b9856308ae133418c849511ea164c4b484a511020a3c4868b4114122d1422784ff099a23d42c981730ac6125459a831908ae261459f8197038e1e0c3b68aa9097632cc25182c502c20a1402b807f10be1b92147c9530be20a3a05acb4100a20a9457b866f121a02d459d87bd114a202c3f385cb0f061c1460787810a6d0a96028890d1682282405081c7056e265c4ca80b516920a945a2844f09fe2d0413184cd112e23d43c287870a5d0a9659d81e305921ef445282a50bda2ba415642c980a22d0415b80a1166a2d1448689951692113c4cb80b5167639842c08e3b049a092c53f42b781422bf45a48b45032e2c0484a42ad915624345a088e314122cec0f187bd21420a9456f83670d7a144a152cb1b14721e0c2fa428f81d60582132c9b3136a1442131c581100d08564d8890f107d06165858581030a38ec1b9862c841f0f6459f41f1886a15020edc0a1168e065c283902f010a3d6c59f41b396022bf47ad8a7081e32bf45a48b0101e102860288b3711061bdc6588b410142076c56e8fa70e56173423b87a10ec61db43b381b3166e220c37b8cb10862264c6a3820e836708543958b471eb62cfc0d98b41168a113c0f88b35132a1a9c48441b3968e220c5a08b3b0f7a0d1428781b30b02101a10acb49027e1f2433789fe841f303c4ff41f1968a113c1a681730a0e02145238ff483b702845a38051166e220c37b8cb115322d04504890d132e04fc56e8fa70e5616a430385cd08ee144c5a2876d02b613fc22789530a6e23d413484cd051904fe5a487c9101902865a38051166e220c37b8cb11532071c5a08bfb15fa2bec5808b4915ba1cac2d4804708ee1e843b1876d0ece04fc0508431132609a46a382ad057a39b44bf80a5168e141c02e8ff502da40cc3f9845b187502867ad8b3f16922d140508b3b0f7a21ea09fcb49141226144868607167e14dc5428b451a8e0ab425d844f0d4e172a052cb35141a333a050cb49168e2d14227898d16d2251a028c051168d027e59d817307a501465a080a100a2233404f40a1932a2d2204fc09f168a014422781db1bd213fc052809f168a01445a0844f1492265c05080b4814b2cec0b98563092a02941b78f4a814b2cec18c856302e6065c27f820f129a028c052891f027e2fe205ac9c30ef21dec29b405f967e10841b784eb008a121c60e805f011e2e32050c09f168a01441438051013e2d1427f844f16520dbc0cb84eb12ce02842c087bd1cfa2d0402281db1bd2098460e83451d1601ec370898500bd028604f8b4500a2065c84a405f808a2cfc2108d59086a023c46e8fc5073e02d42024051813e2d145a08b3700a22cec3de805f080e16142c08c0901421cc44fa40a1966e160415b88a48107139426b405f80a22cec59b81ad0689014604f8b4503b62cdc0288b411412027c59b888303b606a402f87bd03e206ca02fc09f168a13fc22784cd03b608c42b18173090a2df452380a104ca2872028c4070b020d141188b4509fe113c2b18173092a115c18c8b3716fa017c24280830e560a1402882050f420acc27283b9090e098c42f41f19022203c5a2844f09fe133447a8c2503e1076e5a08215166a2d04506828f166a027c5a2844f03b629240cb84eb12ce3fb459f8c570d250a3e59d8a010bd908564ca8b4883b72cdc0ed8b3b042a2cfc4c28b40842b027c59b8b41042a1cc439989f4842b2cdc4418b35168a08545a281b103521b9210ac4070b0a160429141db96822cd45068a0113ae03c64888414813f2d044ca8b491496233452580f1013e2cdc0ed8215167632645a0828f0e6627d2147c09f166e085459d8c9916821ef41b5899516920a3c04f8b37042a2cec64c8b410f7a26545a48f5b167e0da42108de9089e0dac28381ad0352291c21a808f0a820a942728fdb181227d2152cb3b15d62cdc37b888303020b2453a8a5715aa290c2b7428f8c1216142c08c0913e908565a0899516922cdc7ad8b3f06d2113c3538085148e0d1414741db968226545a48a4b119a03c45258b371eb6076c5a08b35141a26545a48a0113ae238420a41db96762cdc59a8b4103b61cc439989f483b72d044ca8b49089e3d6c59f86a706d6076c30485851211076e5a089951692113c59b8f5b167e1a9c2b1817306d2108437b88830cd2027c1b58507036206a47898a47129a10d46ec85411f0a15fc2be84c10af614fc5e48311113e22c402f8b930f560e8c2d58041008e35fc1a1828516e62a5c5488215054a020c472851d05d103c65258b41132a2d2446680f0830b160476a40f1966e292c0788185051e17f45a087bd132a2d240ed85850b0230244fa41db966e292c14785fd16822bac6f48f5b167e108437b888306d6141c4ca8b4909221b1c0ed8cb908921cfc34587d1011e0b2453a8ad50e6627d2176cd691c950b262a2881e851f2cdc3958b41132a2d242838b371eb62cfc59d873f06d617dc2c0858509ae13940428de90dee220c3a984310ece1e8444b8ff5181e05b41764185830a06b459b834483e337a459f8085059106160788de914962cdc7ad8b3f168226545a481a9086a068421086f71106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116c22e82d31679115e22d845d069d0b4e34782d2889b2d1c26f871c8877283465e44018b160eb20ffcddf0daa07fc838437393262d02183c99518ae3cda164c70513e9064e71188cb080106465a0819100a22cf45a381ad0b020c1c59d82c90c662bac0c9805104722cf20c9cc411b7e064c38489f4860f2cf41228d108593014459e8b470b0206b42038b44842b195c5274193942a199c2f48192841f2c342ed420d968e16045a3820b835a101a103c54703e310d45e941d79d8e1fdc3ac8b068323014459e8b471e1e2cd209fc5d5117235ca028cb41130a014202bcf5108ae2d0a028c05116862d0402b82c9168d017e2028c6d1de6105463e8d6d11fa14bc1dc8f7507662a0c1d580030999015e09f8057166e01445a18b47032e141c482405780a22d0c59f813f166e07c40eb8b411d962d044ca813f166a01445a18b3f166e07c45a381971692015c0c880851bf5015e02b8b49168204fc0288b43167e2cd459b8b47032e138c5048b0112ce346426c886d07b1015e0eb8b41027e2d1c59b8b351412015c09f8b37166a083c5a48b47027e2cdc0288b43060e160459d87bd0cb634b202bc20b169201445a1813f166e138c0cb8b41167e015c32d888d1852315c103891b00cd015e0288b43167e2d242a38b35027e2cdc0cb88e909c6017c59d87bd1682075c02b88a480bf017c821420b8972113410741f192322434821405f93f2017c0a4815683af01445a18b4503ae10ec5a341d7968226545a481f10cd22d1409f8b37167e01445a181d7007e082c5a3819709c627c44b3888911ae2cec62b8f370ff1075e09f8b3700a22cfc5a28b490b5a2d0c2a38b4103e219a45a384ff032e138c14789670936025426b8307123215fc62b8c2912361674206820d02a6075a0f8cb4500a22d0c0f8843b168d07c60f88995168107c60288b43167e2d242a3813f166e2d1c27181f116922d1409f8b37168e065c0288b4309c6259c59f8b41166a423c1ec41f1a08627e41a0836f1a1e07c4130413f827e26545a0413f80a22d0c59f8b470b5204fc27089f9042a2d244418373160216044fd437396922cfc5a1844309c20d045f686aa842b2d045a4844311062cec3de8f13114e275c63f836f09e504fe5a085a90cd22d1c5a4813f160216044cb8993042904fe09f8b4700a22d0c59f8c571a9504fe5a3813f0a0e2d042d48b4900a22d0c2218b3f11062cec3de8f13114e275c5b485f906e613ce62b8997132624744f2413f8b522d040288b43167e2d242a38b470886243c09f8c5716922ecc7d68581140d04fe5a48b43167e151c62b8b3b1692275c5a088a71e261ef44868a0d1686110c584813f0a02124222bc457151e17541d584f3076516a659a8b4900a22d0c5a38443167e16a427083411bd22fb421a45a980a2198c5a1458b9642421a2b7c3ab07651516770852f880a3bcc63684150a4503c618f8b2101e1148e47c8c7d1c0914764698a6518da2242279c4f309df23f4236849f1ec113365cc85d51eaa2a3a25dcf5508ad129675388cf1de21432247c9011ef1102e20588fa890b102c7b6446d983623ea22bcc1b1ed9105677c8f0a880b3bdc46f43f988da23021eec8bb11810f5e23688488017002c42443d3917621221dccfa511410ebe7d288a887573e942d8437595fa2d22075cb7101d500ae224802a85b7220c16d434d8e8a2cf205dcf531691018e633806301750cae3de889a862b405459e4307832e27f2033c067167d0bfe1dc8b4685d320f45a142c9888633ea06cc0d916690ade47b8b3e84a7047c12942ad99ba2cf2154c58b16890a964ca832a852b10ec823428f8afa0bfa13cc80b1679013e1ba804e84c737f45a1421f96722d1a0f5c67d167507863ea8b46828708f40a141db82220fe20e5c23d03d5070e4c98b40836720dc4fb4111875a0f72075c11101d621d47de41a58bba3e6a0c2c3d712a9058632982a8827f087c0e540f1834a36b205ac5d711b5028627783aa813f28544ad407f89721e244ae405796762bac0f0902280a32d1c0508b4100ae265421889931692303c03f8263016a05cc5a08985168201440508057132a2d2403f80b501e22cd404f845b08ba1ffc4c28b3e813f05845a0805100ae02d4078807f132610c460780a1132a2d24131813f013e26145a0409f966a2c2c04f844f06320a5459f416184c62cfc0428161132e2d044c98431181e071c4e182690c42225c65b8c29113a1d9c3c288ad0efe1e1c4f08983140624dc4948931060e2d541278ad3091e29b418a829882e71a644fa41618a0e06443f98d02827f265c77d40f193262fd44cb87b6816b01fc5a0805100ae264c2188c0f132a2d240508197038e2bec0788bf5016a058450688ab027e1b6c7228173089230020b9cb410142015c4ca8b4900fe04fc02889930862303c0788161141a1b6c3178b01130a2cfc31088ab0cbe065c5fa80b51186092457788f304864154251413f9682014402b80f117ea01fc4ca8b49014204fc22d845d0ffe261459f41619682014402b80f117ea01fc4ca8b4901422cd409f845b08ba1ffc4c28b3e827f2d04028805701e22fd42838b0100fe26545a480a1032e076c3128247038502d6580844f0c0a158c12481b280ff2d040288057132610c46078995169202840cb8b3b03c639347368b670f7a22945758b351386) (ReplayFast.packedGroup 6 0x1afc35e8b490d1a2d0c5a38d4b07da016c221855506d6055c0a5844b005231fa35fcb3b114a32bc57683eb16862d24221855506d6055c63f814b005202ea0f4cb431f5e2d2422181e906da068c05d46bd932a2d02346cb41130a2cfa027c04f050918c632a84b48b3b13d42ce84c6855323c4154451f911632ba242cdc90f82008c00d8d2917e21212263cd8f0d19028667886bd1665010e02180a0890b04841f3446799e218c459943f19686155423342379b92342459b8ddd1b1e33c46be81f30d7e2cd42798dd11bce2cec5998e5f090a08dc36b83f0890b37246be8b371b1e33c40f9848509e637446f38e5f16c2147a19bcb351d560cdc26346bf9c462c4c242459d9b9233c42798dd11bba379c6c7859d16650ca603088a5042e0ca42c4461f8c3e00aa35ecb351a0e2d7c438405b80b626145a043c3895a1d341e146918e560ab2346cb371af614c43464681954a1c2c2b34667954a1afa2d4c60f04d1114e0da84528b3b16a42ce44c389862cf22d4cba11a4e151636b906e886f2ec40a58c8082830fac1f68b8880b7016c5a3413f8f16146a02dc5a91692050402d813f04622cec0308b40827f050402d8b3f0b522d242a68c57168a2d044798a0909e22d2406185691cea10dc4fa405b8b522d242278b33027e2cfc32d805b168215141198231047e08f459d8487114a194c0548b3720120e4c00883eb12c211fc5d74545967e16a45a48b41166604fc02d85450ca62cec62b86928ca72c0445286531412196c63287cf0f9a277c4c989f5138636e434088388ca7241c5fb873713e917e63958c608a8b2d24227854d18ae14d2297cc5717a614765808bcc80b716a45a4813f167e2ccc11c8545027e14bc59f85a91692050443588611f06160411c8edd1b9233c42798dd1073605a46f683d71b1e2ccc5a08eed058617e4306898d061a2d147b080610fde2a9431c8ddf00b62cdc6bd8fe71bce1024252853106f207cc3fd85d71c463c4472f89cb0a3a3d3c22181fc8bf316a45a481411682160459d8061089e07f22a2cb41166a19345a485811cf62cec4c69061168914be599813f167e16a45a481410cb6160411c8edd1d4e372467884f31ba20e6c0b48ded07ae363c5a08eed058628242978b49047215340308c5717a514be59d8ddf00b618344c6830d1bce10242528b451ec21fbc2eb863909e22cdc6bd85310e5607cc7118f831cbe272c2978b371116194c4fa452f9d263a6c7578f110a8a24642fc8f4f0a5e1a4428e45459e223a9c7578d8f1d96412438f85448bf32d242c0844318fe06d42fc45459e9e1512329c6ed0f2917a668485d58c9a22ac2c5448599e22ccc2428e228b5326545a0451f9b9233c42798dd11bce2ccc28f814502b63f1c2ea451f9b9213cc6e88de71b1e07cc70c851f0b51175639089ea8b5309b48378e5e8b1718a4359884e890b299c1f7851f02b61c821f8cdc91b1e397c4b6826c87233d5c242431d8ff6299209fcb47167a17a45a482391dba33c41cd8dc902d213cc70581951bda385c25285d702823a9c6e88b330b02194c5a28f61154a18e409f81410ca62d1431c8aa51ec233c459f8edd0bd22cf45a4858104720e6c6e4816909e6382c0ca8ded1c2e12942eb8ea71ba2363c5c38b371af614c40f9874f1396199c59d808b13462d047768ee111e6101477984151e2231f421788f91f062a8c1dc83eb07da161c5c483ab14a6175406580cd1ef62ebc3458d6d0ad23d3c2d48c2e827f2cd46838b5f0c9e284c35e8e930d962cec6ef860d1bce349c5a08eed139623cc20290651f0604fc0cf831717060fc418884491e9e3c443678d910b1504fe7c18dc909e637446f3860d1a4e3a6c7578eed1dba363c59b8d7b0a620f9c1c888931dc23bcc20a831d085e23e41dc85871e2204fc1d546cb80c22d0235ecb350bda2d145fa8b408ccf01845a04653967e17a459e8b490b0208e42a68c5717a508d659e8b4715a2067c1b8836f0469181606682d489171a2436b86a8830f061c24545e9932a2d022d8cb370ff61aa436f8ca68a33167430288451626076a24fc46d11fa18e47b143df8e420fba0ebc49f07bd050659f8b430aaa194c5a4814102a6055c5a34141968e33c41cd8dc902d213cc6f683d716662cfc5a185b10466194c2f48b370cce3a4c46485311ba2363c6bd81f31ca61cac5a48f511dba3a9c78886750b022c042d98e0918c2249470b8b3b1bbe022c28c8825094a268c0a081d71dda3b844598893080a105418e88b918da3d547c1805688472d0c59f834109c2098c22185551852315c21186cb0cfb0cc4243467596860d045a484e104c6110c51283710052134a333cb4718ae16f4580908f168117a63298b3f0bd22d1a329c995168118b65a284b5168a2a94154460592ae16722d8cb3f166616c45a38b491686110c1dd8b370bd21cac30285850b023a92302cb431692110c1dd8b3711160d0427082630cb617e45a18b4908860c5459d8d4b0d560fb40148ee68bf32d242218f910e460fb40db8ee68bd32d0c5a48443068213841318b3d0b023e4439183ed036e3b9a2edcb99117210643bb88928b6326545a045ab8e162a942f688b50acd16a60bc8dca8b3b37746f38b3b1a4e3b7c3a7458b8ff61472279c39b103513664cf8b48899b011463444b9897e08ea24dc3cf1ac5027e473809e85a7)) (q (ReplayFast.packedGroup 6 0x2d542cc8a91056509de59b865904ed12060da8b89019a3a420efc3d503bd08465a38b4318fe00a435541df83be2cec5a28211168e1cfc62b869283bf077c83642359ad61d0a0efc21103be2ccc445865b114a1cac39f8b470b0a2d142a68caf18ae2f4a0efcb45166e147c11a8b370e7e2d1428f8211168e113c0ef8b83033e0dc41b784810921077e27f8b370e7e2d1428f8aa100b61ef44528211168e113c59981dd1da62be457d873b1992124448c837106de14045a08a0903be23b429b859302fe1dc432b873d0b9512062278baf090202ea28fc73f168e2ccc2c08b3d0ca62d0227fcb45168e13fc39f8211089e2ccc28f8b45168e1cfc59984eb170e34942c086531681147e59b8585092206340d681b1106e2cf451288a50cb6147a2c2c5850b0217e62fc8b3c8eaf1efc34445fb8a9a2f4a13bc5c30bf630da0a6c2af1fae053413b474f87da2e7a39ac73516651cce2c2858103b908a62278732844b40343d342119682261459f41cf9b463694112822882c335ac0b041cd839e0734108474d9b1e0e123a2cb4709d626fc10f47438a6e09a2398c1b518fd1bc644a873089cb2ccc59b88950dee1c6431186a90ff60f3c65386f109ca26e2197c5e7065d1cfe5a0899516911cd62e18a2281e303c4279473386d62c62398c79d0b921d5a2a5c5c9061d12d6580908e83bf2cf47698997138506be6788b33166a341c5af83ee831f2cec57581af0a02141c0be81df12e6152a0b3c167031d0aa625a82a885a3325416847258222379a38fccf1166639ec5d684dc8e3b128c26447038c9e2b0c698424196922b34120452397323f2429146df967628cc72a8e988d7b25dc3fd4689967618ac4138bc68d072bac38588a520ad19d655288f31b221c042248aef1ce914fe29f855d0185077659e88a503b9188e3118b3683af075c7a745dd967a316c1a6452f89fa3d82291c8b31e0d14763818414831f05340c744c784e6100c53983fe88e341a469a443d906a2ac221bc2e305861ff2215cb35141a28a2211c99516810bee2808d9085d32d842ee41e988b611740f4426388e20f9a0f4cb8903272cf40668a5280bf0be444588c4809b10dc0268b43166e054c02f412187ca022a02fcb4916862d1c2218bb1098e2cfa026cb41166610dc5a4804d03d208e459e888b047e08f45a18a090cb62d1c17d89850a3a16142118dc7122e1cc44fa404d968610dc02f804d1676315c6a0404d9682013421b8b4903d22ccc09085850c9e28544c28b3f179a2d245a3871d084610ac48a8682824310dc0f4898504c62cfa026cb41166607a421b805f166a28245a48b43087a15245a3804d09c213fc263865b167e14bc131871d0b0a3184211891917c1017e7bf8b43167e0d0476e867516761834678839b1b9205a47fe8ddf1e223d845a28437169215240f48f510d7a2ccc5a38f8304c61c74270844305d2335c2c28b3d1c1211545a08eed1af6385c3fa83ad08123a4c6e8850d1bce175c6938445080a017c6368ee10b662cec3068ddf1b920eb46e88de71a4e3a6c59a8d0903261cd46b483ef02421a242914675886e07a459986750e3e131c59f864f04c61c7458083730dbd1c7e33a8b451aba2cf421b81e9167e1c765a48b470b02098e5a1834116922d1c7ef84e108860dc41b78263017519d62638b3303d210dc59a804d168e2d2459f86751602160463087330e6227d45a044c7930a2d02026cb49168e2cf4263858101922d040268985167d0c161828b3c844f2cf40668af28327342459a8e31044e008c55e83e5032510de4ca8b408327372459d8ddf0c1a064a026cb3d035a2d0c57980cb009a10da0c9c1931ad1076667881f31b920eb46e88de703b11c2659d826918b61c142e546e19a120fba01bc515006d1b7e21586828d9f37246bd83ad1ba22cdc0ed83e50d9d148e7768b411ea22d0c36c85228d9f349c5b08dc90e9e349c2eecfc70bb918c600d8a2c85370a6c7da4545992e3f620ecce2303b10f7e6e48d09063e37446f38b3519e20f7c69384f5000a2fc434483ee8a472994713852287bf0c7c6e88cf11666379c69384f5131e0f7a263cb3d0b022bca176cb4706d63f7a0f4cb4307aa2d242a482ed087a07a459d823118ae3e120f4c2ed03d20fc459f8985168107a659b83d516922d0c17681e90b0a016c59984c70e56078463044c796860bb402d81e116790bb65a386311d2633c41cd8dc90d7a05a42798ded119215147048e170a1a3d845a281e907aa2d242c28b430a92016c3da8dd11ea22ccc2708bd51e221b3c59d8ddf0c1a379c5a08eed1a4e261474d8b3f1dba14941dd8fc308aa175c6d98f83098e0bb402f46cf967a194c5a046cb8b662d1a02bcb490b0a3d447c180571e22348a2a2c1e907aa2d242c08b4683b3342459a8cf11666397c2a281d88d1b1a345a346bf9676377c30684c71cbd1af60b483d6867b13841b5833d07920ea2318cb410c6207a459e8b01211e2cca021c3cf00851a3627e8d048c6307a43188b490b022d1a318c995168107a60f48b430d1a2d1c02d86311692110c51383ed07d62e241b58c7e8b3b372467884f31ba237746f3859d167515565a286590caa1554154c2a904d118c64ca8b4085ab1cac41b82d48aab1964318444b8c5216920f4cb33168e1a3402d8b3d0cb62d0c35e8b49088639540f48b371116) (ReplayFast.packedGroup 6 0x188c1a48cf313aa10040f987631c2e04c45a48581048a174c1448c41036e06d439141319bbe137409881b7036a1c8a098ce0b00160d8412b8b490b02332c6bd8b3f048a174c2ae85610f6a0dac44f8edd0922134c62084f709ce0c3418181311a0e16ae7ae86170b0e1494709443f969216042218d4b07d60fb45c48c7e82172d2412285810b7902ce77a85ab021616ac1b58b3b1dea2cfc5a4858109c2110c1a0843f09362d1438587f1016631fa085d06d16862a6459f8b490b8e0da410b897d02162d022e3cb43167601845a0410b967620842c0810b1c9a171c59a811b866621e469940b3967e2d242a38341088613842108581036e06d421a854100ce177c08d8c89016615a473b45ab8b5641b45a18b3b10421d5c5a045ab9676064442785ab20d9213e5a484431dea2cfc2c0884f166922ce5c38b3691631604772443f9692110c2c0843f162d173659b85cd0f3a29343a848a99c6e155a3a8c751166d206e5a3854f0b32206a439ce4d166a03042c088728f9713cc6c78ba10f95229e776880690af2d242c082e51f2208e442b48a1962a2cd41728b9685b7173416d489f9692113c35344578b023e4411c8456913734242db8d8f1f3e1f2e3928b131c0d136626c87ca912310c442689f4911f2d24122898c8faf1f5c5a34881966a284c761487b9692153411c8bd290eb341c2db4587968e2d147b086390b0d1d5e504890d1676264c2788aeb0eae2672164cb41141a2cec19782c88fb33b74403450f82fa143a393cb3b0c561a2464a8dce8dcf1e6437b8145027625cc3808727162a2a644c587d90dce27d2439c23910e51f5e27e902e8f7f232440346dd962a1b723a8c5cd1e79171e54c82991582173416d875101820bf459a88b50655042e59d862b02b604e4726870b13262bac3418b35192a1a24060810b04661efc5da85c68ea32a6437b887315ba1d4441b87d685932cec1648c0490e3093412582c7205d21b609689f490cf393459a8b3b15d61c2c09c815b0d1218ac34182331a7e32540a08c4090bf22d41c348078a1a201a427c84f16910c0e20784170605215e0a085fe909f344c11c81b7036a289221fcb49036e06d421a843f1239108e2db8d8f166e35ec2988e371c0d06460c884231691145e28b8b4690932d044c28b3e908b1c0453b8799196520f61158b41168e067c21b87e28e1b0b8c0cf870d062d045e383811685532d045a381b30e5a0aa241cc3110d5d20d60ef8b4109e227d2343cb4706d62ccc162861908661a1a2decc570b79096e5998b350c9e2d0450681df15d61c2c12d88b508963a1c42b85e10ed224d2403cf5d088a201a0d0cb371fce211c0d081928d5b2dfc4b9878b1cf1185659a8b330d6a2d0430a862f0d59208653b8cc090371eec2c34177968228240ef88f3166605fc0bb86151ad520062218c7e8fc72cf4171819f118914ae5c4852a8047008c4b887e31001134659989e709a120464428c8e901f1dec30d81d715651056779841518fa10bc5cc840b1c6a15ba3cdcd270f36155a406c88b0cb630e462d83148ffb35343fe480b889228ac51347fd9eba1ff2192c30b062e41a46804125824a0c92403ca650b0d1ff670985868fef35b43bd4337914a2a9419b41d783ae3d42005c4010015182e1c7800a8803100425f42878c1612fa0f8c54d050e07c23f2c40f082e31e22abc4b312ae155c27a47e38046006c5f8452d8a5a02bc21a442d9dda10b22ccca650a3a1ebc3f1442d8b321474779842c8e7f12bc5964735941631421fcc1391fe5061e59f8949086a2cfc1a08b6d00ce10ca02ac05500ca0a5a0c1cddf167618341fc417782ee25540c1818680e72cd450a8072819f033c59944f1941213c2268c6590e69033e26880ce865f0cbc59a46458c8a27d2112cd8f19e207cc27984dd14ce363c67881f309e6377c5998ceb09ba089439244978bae3d742228eff1e02106424b84dc88972cd4359844a8a67219441942b9857233dc299471791de0a622edcea70bb50de638b8be506f1077e5a2873f03be2cec5a387e518ae1a4a253cd6d11fa0ee41d983ab0ef6186c7ba8ab9094e2aca3fac36b212116462c8843b0dc91fce49186e48fcb2cfc4c28b408adf1dec3c1856e8fc73b7470d47d58c860ac45ca46ad82ee1ab23c4cb371582400414c46ff94860a6437f88208b0f31f421788f907721e242c347d19566186a0efcb4103be39ec59947c19eee17423ddceed0a651ede25983c2834b0e6c07884b707ae04444648e170a1a3d742eb8eff1e02106422289d303491e266b6877b075514666e485190d9d194e2c08653167910061cd840109e5182e2db8f870c150ebe7be83ae8c373df430d45d19efa17423c1cf7b075d1dee7bd861a8ef33d5c7b347779eaa240a292ce9d0a490ee67c183b8880b3b1c20245338a6610122ebc5d708091db676388d2857314cc46d411182220ae23b1ce25057114ee447853a8e87223c77145999c623b8a28cc5990a3119d633a8b448d071ef434142a985522d1221bc22b086d16d62da87f4867b0cf45ee473d8c6e3352169cbd505a5081e1038b488caf0cf461042298b0208a217dc4fd05f5114e57090128877114c5a341ff83fe2cea195c43b1669094e1958b3c825b04b412945a3802e219a2ccc0f10b45147e20484a4832b385c0ca84a489ff2cdc39589ef13c6))) (q (q (ReplayFast.packedGroup 6 0x22ac5a38027113e2cec3de872b10be17b44de8669177a2be457d8b41214203a444f8b3b0c6617b45a4844f0b0224641b8836f0666174c57284650d1220a441183670e26027c37f40e99692113c2c082c70496165c09840e78ba62b9423286891052208c1b382190f2e1bfa047cb3705d60114568819f0b1e0dc41b784911d5a04cc5a088e703c628dc85086cd188d009e5a48b4702fa0ef40598b45034e0dac1038431049a09140478b49168e009c19680b3077a05f45a281a706d6081c1268245168241a407380b3168a10c415d89f481cf1a2c1ad80a71c79023e59b8213011e2d02013cb4901660ef40be8b45034e2d1c1b5820708620934122832d1682023c33488ab0e5628343d4888320d2160421085d30ac2157401387f10cda0e5c27384df16960afc6bf82b30ed228d469b867b01cd009e5a0817d032202cc5a28b47169216040d383bd06d6081c196824d048a2bbc0748a0d0e562d144558fb906d619a415d88c7004e17c433686db0cbe0de431789730532260466640e981d206d439140e9968205f40c880b30e562d141968b49077a069c5a3836b040e0934122858115de174c2ae85610f52220c210862509223f4c27384df169635fc506872b20d22d1445586690bda036403983b7078234dc33d8e4301d20b8436e843907ee2c7a047d069168e160421082eb008a332c04782bb13e9023e345808f06b60d84220432d849a0ef45a381a7060616aa126c17d168a39345a04207837e2fca0d3cb45032205f405984c5168213c44fa417d877a02cc59a817d040e046e5a48369018210845a381a70b02113c114836b09fa046c81e8389166e182468b8f190ba6139c26f88830f520afc0478d7f0abe156c29e420782fa2cd406083bd084202cc5a48191168e160444f844f16761ef445281a7040e0af4047824d12f60d6c2e98b41014e15a4504851103861a2438289c31ad609a46078c751b7214043b080470922067c15f860f01c9081e05983bd02fa2d1c5a4844f0b0211d410385010b2e10ec0db82c7086a17ea103c19102fa0ef45a3889f01662cec3de88a5034e2d242c0844f08ea33245a085891ec63bb41968b49168e113c2c0820718fd0cb67a7804b1a1216dc5688b370a62363c1438fbf1af638dc6ee84230f3e12941c38ea71e221bec3fd813104962b9434489850bea25bc5a88edd1d261ff2125cb49168e1604227824b058e0ccc21a849112c211fc19641319682064445289970261162655282170b1114f608c80ee88eb02cc0be83bd168e227c59d81911692113c2c08bc306e20dbc2438b8906660b045a0849115ca14044938b4116761ef43448a09114a1cac63a89f4834f2d245a3844f0b022d0c1a0854709c2346c1038c7f0922069c1f6853c840f2d242c081b7036a0b1c10341a796922d1c227858106e20dbc5c48333092211d42e9417d96922d1c0d383bd166a02140be83030d16315c7c88b468b572d24042868b048a16044a080171449118609689f486ef1cac5a287bd114a2084287430380b2231a144cb49168e16042218c7f1a960fac5c441bf968e2d245a184430605069e5a0817d077a02cc59d806116762d145b3862b15d61c2c5a3836b16922d0c1a0854714660a2422184e11f960ddc540845482fb2d1405984610e6e10c438383bd16922d0c2a38191168a2a940598b470216160422184e116822cec0f1886708aa06fc47988a502fa069a230c191166a0ef40598b49168e16ac5a085cd010a02642a6894107d61182085c10b168d17365048b45154a2cec0f18e6d16ce1c2c8168d6b1b7618ac6af87168b8f2cdc6bd88088b5726145a0437b8f461e3c1bd87a48a1f2d14385850e8acf3d747098586887f29942c343bda04a2cfa1bfc061167502ce0598b4686c33c6c07740f5811e0d6c07a80ee83a3377c59d842312ad02ce0598e93026a06445a4836108b611741bf83bd167610fc68385b71b1e0a1c11d85810d1e074459b85311af638dc6ef84230f3e382c26e8245089e2d142218b430c723d847a78f1116823bb455286750ace2e2c4c28edd100e1fec3ce85f30995159e5a4836108b611741de8b3b0b0209144e3443f8b0221440c943bd96920d842278443168601845a0437f967e26145a0436196822d242c081fc86072d242c08b430e620842169c3ab0ef638d45cc894f0bb50a261b58b4909c20d041de8d3c846b0eac3bd861b0c723d8c55941318576231c2f885670e0a08d2059c90d169216040598b37033e04c41148b4516820c0c22d845d05a60d3c6c68288860702cc0988b37169216046654289a0622cd2098c0b3166e3bd459f8b490262227c1098b45166a28ec5a04131826202cc5a48b3b16822d0c030844f166e22cc76c88b0826302cc59b8ef5167e2d240858b4110e641b2059cef51dba2cfc5a485811c163c440c88d8f0a6202cc44f8b4505120dac3da843f16863d3c54c8b411dda04c4224845b08ba25f434781d11af6188c1a48cf313aa100400581f30ec6385c1b0830313261604450899706fd0c0e6ef84dd04ae0c0c5c58b890b9a021459a8d070dce1b043fd85aa86072d2412289c685133bd459f80b3113e2d145a482450f5216040858b4315322d0451d8a0911e62cd42c980c1061a084c4978bb50aa504c60c88b3f06d610fc5a18eed169216047a785311c163c446c78ccb1af6) (ReplayFast.packedGroup 6 0x2d02153cb351a1a1482147c027167a2d140bf804b16760d1459b8aa10a8a1ef44528b4706d613f42278c55078e1ccc2758d0b03460114745819b08a2409459f426b973a31f421780a303ae10520bfc17f130a2d02047caa516761c2c45287bd0b96023c0d3cafb0e6905fe013804b16760d1459b804502fe2d0c5a38b3f084224fc1b781a719f62d02110c21714dd05fe0bf8027167a087c5a0412b885e38d4205812a843f10c427889f4843331b463e88f9042735b4095c3b90255069e59f8421168615042a3838c82ff009c59e804b167605fc59a8e3d0c662d020bfc17f08422cfc4c28b4082ff2d1c5a28027167a069c1098afd1692113c2a2804b1232087c10c873b092214040bf8b408433069c5a38027167a012c59d8ed3068a2cdc02287bd1d161d241b78219033626fc60e894a8433009c59d8345168e09ac603417f95f62be459d88a50f7a28244c489c311da40dc0bf87710431087e0258b41004e2cf410f87390e6e27d210fcb3f004e2cec1a28b371da60f62109c213130a2d0210cc08f0b9508562918b408427009c0258b3b03ba0d1459b83d9167d069e5a281a7004e2cf40258b3b0cd2084c03d8a371681084e77a8b3e834f2cd45a2804b1676084c03d8ef5167d01ee5a38027167a0d1459b84eb008a01ec2a28afd043e069c0d180bd042a113c5a44215968e0d1459b84eb167a1ef466486c31da63a2c244407b8842009c59e8345166e011445287bd03ba0c044208cbb00f632d2109c04b042626145a04213804e2cf459d8345166e3fa459f41ff805234ca095c77b02330eac089c3e30a8a0eca086c50d1c2e018425c40a394ca31f46b6821911fa3bcc1dc8e1b0766006c4bb83ab1be21dea025cb41130a012a037c4871409012e5a38b41004e01bc59a804b0a8a0b1a025c027167a012c0378b3504262cdc1b58b3f008a3fbc1e8821512422d0c21880a30f8e02ca051c027167a2cfc109836b00962cdc0228fef09d6028c39d83b709a9028e59f821300962cdc1b580451fde009c59e806f166a22ac10a89951692028c0868af90d3a283433483d112422d0c2188279084e044c15e80b282270be40138b3d00a22cd44558b3706d601147f783d1140a0cd41a18921168613ac21089bf06aa3fe44448501058a04ac1bd89910b4a23ac42a89af17b504360138b3d167e084c1b5804b166e01bc59a80451fde13ac484873b076e1352051c21306d62cfc0228fef076e4022037cb3f04260dac0258b37140a0cd40228fef004e10844ca8b49051e35bc0428b0b0ffe26fc4a6817d021a15142bf84cd06120bcc2088c19012a028c153806f196a077414b410d866a2d2459b8b0b129a05f4042868b137e0f341e5828f008a0dac7c48c8d0a0631ac1fa83fb0555012e0138b3d167e1084109836b132a2d2444182c90a8a15fc2be8bd513f62cd4042804b008a13ac5028b0b1fde0cd41e6894d137e05f4266811906120bcc11080a309ae0ec4086404b967e10844ca8b4900960264089404b9d26009c59e804b1c1201446c78883059215144fd8d09050e0d147c381ff1c2e143459f8421042608544ca8b4917aa3b74170422189d619743d5822085c32cf45a184310c723d3c7048d8f110627ec6848287068a3e1c0ff8e171d2607442228d7b1c6e16dc788836b1dda125c63682eb057e14741258ef318fa11b41dc83b307561dec25d8f611e222e64119843111061cac7c282e10b7e27d2175cb3d1c12220c4fd8d09050e0d147c381ff1c2e3a4c222872b16923a9445b853304961a4c7b042bf8a660afc45b42c9804e2cf459f842104260dac10a899516921ea4441872b1a962d0c21882c909d628141a1833505d611743ff8b350cd209543e383c485d7009c59e8051168610c43958b49207e3f4432383930e8e021459a88ab0f1e179c4fa42c9804e2cf410a8051167e10844ca8d4b068a220c395804b1d26363c7048d7b0692275425f89451c2e14341648449065a2cfc210821306d626545a482c908ba116c0428c1d0d1600ec69984bd05d60e8a196cb351a0e22ac12a8fb91e223bb476e8027167a014470481d1088a363c6bd8e371e9e2d2459f849718da2a8c15b87e118fa0d0c5328bbf0ff50bae1e68b49084216846f180990ac215743ad81191e410b8677f83f50b610b2659f8995169215345d9421596822cfc4ca8b490d262d12109c213167e108410a8b490132044a155c2ab05e61042109cb4104262d0c0138b3d086213c44fa4215932a2d02109c213168d01ee444807b0429084e5a28b3f04261a4c5a442c7967a242439b873913e90afe61c89f4849b1f144fa424b9dda2d047a78b430a3a3bcc63e8219894e35b47b9849f0add085604a87b8842726545a041a7940a0cd43a2419198662d2206ccb350d7603620bec53f169104ce4008b468263299435e859882372cdc37b889508961c643c440e9808e36e2073cb350cd24182059ca0d0bda2a944798d6b12bd027e2e48a44804f2d044ca8026811f08545214027816605f433483bd16922d1c2c08027113e113c59d87bd011e046c27e8b4110e22b94164408f968e0ef4013889f16762d242278581016605f445586690bda284c834808f016605f40c88669168e0ef4013889f16761ef45de8afb15f217b4455872b137a284c5a4844f0b022d0431990a101ce06441de817d0166)) (q (ReplayFast.packedGroup 6 0x172c3f38278838f2cec45287bd0e16172c7368b67034e078c0e38431132607fc1af86211386303c2e0868311d626ac1b140ed968e009c59e802916760d1459b800901da2d1427e844f0e761fd2076c02700522cec1a28b4500122cdc0768545154103b60e480291676009c59e87bd114a2d141a28ed300120f1c59b8e8b01d907264c28b3e833314946d988650a6605ce3dd851d043103b62278045088202e2004c0270052012c59e80090e721cdc4fa400980122cf459d88a50f7a09e4730887d110e2bec0b98a9f17d2282448681e316761ef407685c10a261a2456f89b31d7503b64cb8a09121a2cec3de819913ea258c38282650b250026504890d167a2cec45287bd17f619bc33880ed04a609e4443800915522a7c0cc89630b2627d44da89b30c0106660f18b3b114a1ef44118b550e122b7c47686890c6905ce48681e316761ef42fa813902b61a241468adf0aca2a142f589f481db28244868b3b114a1ef44e188ed0b261c542e587730ee214da004c6710cde2fec504890d03c62cec3de85f500121a24315882715be33b42b28b6e80532d1c0148985168100a65a08027167a07243e28029166a19a4076854502e503b60148b35141a2cfc0138b3d009607243e287c9046619a4028898d168a27d439c8d550102179c0cc8aa50df203b20e4cb41130a009c59e8029166a22ac33489a5166e072459f81cb08860f5410985450d3234344fa8b40842728c40d182c88397009c59e804b16862cfc028802903922d0459e8b35115619a44d28b37121a38f431781cb042615141248b45154a07fc47987391ce1084e59e86690d3234344fa41cb967a2bf44cd8fb6839307244c28b4083932cfc0148b35004e2cf402885ed142619a44558b4101ce2d142b1844f039208cc3e48c110ba615ec4c98ec08393009c59e805100522cd45a080e7168a2cfc0e48afd1431072659e86690d3234344fa402980522d02096c48d167900a60148985167d00a60138b3d00521cdc39c89f48087174c17a80990a9a072a014c12d039200a42a28b0b010a1a2c1274029839204b45858027167a00a444b8671042607fc4c28042842704b40e48b0b0fe62d120e4c027167a084c0e4854515fa091c62b8d4a8393009c59e80510096084c278812d00520b4c0ff8b430886138c0e48c570d2507260e487c513e9072659e88970cd6243450488f30b26258c55284f1034e09e466182f9110e2a746978adb13ea1c1c3c9885b039211bc162899c848f13c45a1843113e9084e5a28c570d2507fe21889f4825b04b44c28b3e825b00a40138b3d166e1cac44182790f8a1f24025812d18ae264c6a581c1981e15ea096cb3d168604b44fa4029968200a44c28b3e80f70fa4109402996823bb44c2802880731ed42a740299dba00e4014807b1616010e5a184e30a8e110c210836b06820d4422a8043067e10d40e0402980f62d0c2a384431ea200e40428247004e382459e8051114a363c4558d090b6e12e470b8f870af2074412b81ff0a8a2bf47d683eb00520b820ffcf111ea2009c59e8051114a22ac6848f871c1216dc2bc8d8f0972385c0e882570096303444c8b4305a6384445b828103fe3d82014cf6100522632170c027167a01446c7804b11323c4414085b5116d07fe27e8b43088607fc2708d2106d2318c48242818a4a012c3ac890d154a282447986e3080a395c63687fb14ca31f46b684ef0772044c1d5877b096213841b58341093501ee013807b0a8a091c0258039010a0a04585868b049d0a0659e843108c1072e51281470502072a164c36d0d55093e02284eb08420dac1c984db076e30f2076c90d1412128c121407b804e2cf4606807b048d03ae2bf8503069502e627e836b0e5d01ee0138b3d0862012c4c98c0f121a28244ef85bb13e900e601c8b4080ef363c2e3403f8ce230c201cc039130a2cfa01cc027167a012c123889d154a23cc5fa877d121a28242c9896312ca00e403d8b4301da22ac2da89850a8e021422189690be213c4188892b18ae27d47d682c1185219ac075824f1686138c19c869508d62ddc66980b908f20a1401f8076849f1e3413040ed97ea1d942788c0d166e220c23b86eb13e901ee0e3824f185d00e60138b3d009622744568247154a2fd43be890d141223cc2c9896312ca01ec5a1844f05920b842d68b7905d611e405f80390b6a0bd407642eb804e2cf402582470fe60b22170c985167d01ee10b81c70b5e01ea164cbf50eca13c46068b37110611dc37589f4848f0b245a04029848e253401487d685a72cf44468e7d12263caa124c4fd089e263412490088593261462b8b3f0d262d1208cc7830f820462095c44502550b1e1a88071086904ae55d8a651c3631f4779812a85570afc59b412b973204aa109c8f91d7a084a135c83304d5012e62b804a851f25342de417f9d2620cc28e8ef318fa10bc47c83b905a6044a03dc24f15e9012e013804b16760d1459b817f00f60a3c67e8241138a2cfa153cb4708ba1b0a147c28f130a2d02147cb4102fe009c0258b3b068a2cdc59f892116860a3c2a28aa100c10a3e0138b3d009601ec59d817f167e0d1459b8921168610c43de89a113e901ee0138b3d00962cec3de828f16922bf44d082a7051e0aac0138b3d051e2d245a2817f168e0dac0258b3b068a2cdc490807b09b22d0a155cb3f130e) (q (ReplayFast.packedGroup 6 0x91659e8a33048a2e0c83d870d168611246c883110d5e072c2b482a48437086c42a42539682077c599884d03fd087659a88ab1682077c5998d550bce1adc10e847a8407001c0768b33166a109c3e381df168239341188b470a8a2bf41b58071054e11244c082bb144906ae221821282f7185c0cc40079682001c4c28b3e8237056c0a28b4116661b34710407b9682077c51789f4806b21b45a04025827a152a003c0ed166e2d1c3d48035167a2fec57e8b33112a15141b58b4103be0d143958b3b00e2046c5a3836b0a8a03b401280351c122cdc678839b1af60eb425b89451c2e0d142bc8b33167a2bf459d80710c463a4c286872b168213940ef84310f52377c2988afb17f605ec0a2815b000e1c84684807b09da2d5c4fa407b8f6a2d1c7768e930c1a33c46bd87251a4e13ec3b6836b01da04cc7a786091ec2077c038863909aa141c6c7861700f505ee01a8b37068a2cec5a38b3d15fa03b41b58545004a077c03884310f522ccc3958b4102f613b45ab89f482f703b459b8b470f522ccc44a8b3d0e561c640ef836b068a2cec0388973046218243118b4109aa06ac269850105f6072c22d845d17460a642b48179000a2ebc5be800d053a0a7c32184331acd046e59a8a0d04aa1f1c0bd84ed09c22d5c08d89810fc2080a0bdcb47166e2cf43958b3301da2cd45a08a0d089622543d4871902f5084659b8b4103be2ccc0e5809d0f3223c42d4417b968e0d1459d8b3d166603b4118898d112a09543e381df06d601c421887a916821f843ed8117108a071c14c84430e2202ca012cb47004a13847a780ed166e1ea45998035167a1cac2768b57112a0dac2a28afd068a2cec0388fe5097a137c2738e0919e20e6c6bd83ad096e251470b85790c463a4c2868b4109ca077c31c87191bbe14c457d8bfb0f6a08c42a68a191bb63e8457785351ec23bb42b083ed07d62d3478a8d8f03e6249427d876d00f6185c6848255000e1f1c4c081ca804b151401a8b3d15fa2fec0d580ed168e0dac52a8f611c122cdc678839b1af60eb425b89451c2e0d142bc8b33167601c43118e930a1a1cac5a084e503be18e46ef853115f61ed47768025028a056c390821108b6110c7a780071a120f9449284fb0eda05ec6c7861700f5084601a8b37068a2cec59e8afd01da1534118854518ae14d2012cb37068a2cec5a380ed04620dac52a8b3300e2188c59e872b1682077c3d488950e32071c1088569183e2ebc0128c2307920f3c3218b7d02f22a94015421196662cdc44a8b3d0e561c640ef8973168223cc04e41e39ec233c46bd83ad073615e42868445016a31b447c83b902260eac3bd8d6d18fa3bb4532417b968e3bb45238f5b07da3b74788844502f5001e5998619167a2cdc44a8b4104aa1acc3148a170fb6001c32489cf09fd01ee7768e93168221942a7859900f63bcc70d89851db9071e5a3836b1682077c26d8aef05f6072a0d5cb37022f11240768345167608c42a68c570a6901c65a38b430886138409983410a8e11a40388210806b21245a08b33006a2cd43278a0d0896078c59b81c70dee06ac44a854501da2d1c1b581df0282094c27685530b8617244b98a11102a1f843f58997108a0a6446a8a41022e09a2129c0ed0a8a06ac0e381e316822ccc01a8b350c9e28342258b470472077c726898d049233c46bd8bad166e14c41d6839b096e1d8c12d859b1bbe3bb41b581411e9e188c74983d711922d7c68386f7112a134c26a850705f6363c1c2824f108e1ca439689f4849f3d840ef863916822d1c3fd829908be3c443ec42498a9a2cdc37b8239166622545a08b4703be2e2c0db81b50e3210d45d78973191a15a404e82bd039623c43808799108a183c3ed8a68806b21240e38b3303c62cdc37b88950a8a03b45a3824909da154c0248247049e15a45d780cb0069093e07682390a8a2d045a381df049e116c22e80cd006a1a2c3a78e911676029c3858b6705a1093e2a281fd1681092607681e3038e06ac11c854516822d1c11a85690549091e0db84bd036a1b4a11ac0ed168e0dac52a8b33166e22545a081df0432134c26a845b08ba140417d8235166e2d1c28380ed08ba116c066850103be2d04123874f03261a2c21882bb13e9091e5a081df16761c2c1bb8726846b072c42381a10e521cb459d870b132e17ba10ccb4701da153411c8b41036e06d421a8c8d0e9e018459d41919576206a0a0cb47088604cc0a0819083c72b1c07641cb9682402c0ef41c989a6294c065868a838f03b42a28b4716822d0c22181fc835715145a0844903f903b60ba8b40812b2d04599814507f1012e09e8a9905b500a67a78b431d4e272c5328c7d1576386c7798b990976127c1dc8235022500265a08219168e00244c28edc8013009c59e8051005203b47268b3516760d1459b8009161639b40e489c30002012c0e38b43088639543998cf3012a072c7b08d7d0692382468485b70356363c1438fbf1c2e1ec45878ddd1136349c12b81e307aa3d447888eed050108664c28b3e812b009c59e8051009600a407681c71686151c7268b35161e2cec45287bd0e16172c4158d0915d61a241a28d7d166e37746c78e091dde386404a82f502a638a413d41cb804e2cf40148b3b068a03b4004804b038e2d0c22181c90e762cdc27e87f48393009c59e802901da2cec3de88a50e16) (ReplayFast.packedGroup 6 0x2d1c5a184e106a2151c1a08b3706d61e1c3b3878514f21d543c8835903620e841d282c700aa0e0a02bcd8f03a207cc22282ab092e14747798c6d18fa015c20c8003086626e47ac40599e220f54636846d0772044c1d5877b09762e647768ef28097001c59b872b166622147328b3b01da2d1c1b58b4103be141c3c387670efe0acc3078083107e06c40f781a9000223c4130849308f900d659981611681002e5a08035001626145a04035930a2cfa005cb41001607f40038b370e562ccc442865b1cca2cec025800b061a03b43a787f9168e1ea438c836b1682077c224845b08ba110c227868b17122d0c02c8c3f1d1226544b980490aa62d2c36382350a0215a45d181791ccd002e0768b330cb622140038b370e56399459d87f903be2d1c3d487190ada3b741b58b411c1204b46958de10b2a1f143e38071131a342401a84e512e63a4c08b8b4100161dfc3c38180822f074408b8cf11af60eb41cd8e09096e08ec70b8b47167626342218f4f1e22078a08bcaef022e08420c0c449174505864c9816080972d044c28b33166a2d7c6bd8cf107360eb425b8d0702222eb41eb8b370cb6221400380ed168e0dac5a081df1dba3c440258f111dba2ccc59a8b5f1af633c41cd83ad096e341c0888bad01da2cdc5a387a907ae2214003836b1682077c2248443089e2d0c7a78f610c7226544fd80b304b63934298872b1d52188c272824912e6377c2cd8e930fc21024776881f100e2ee43a6404ba07a398c59d8ddf0016363c4fd80b30a623364103862309ca0504353856d0b360e147498f4f1dda3d843df400b81da2cdc5a387a906d63c0c5b48435168e40f459b8b33110a001c076836b03be0bb42838a3d07c22d0c78c87c7158a2d5c0c089810ddd001e0768b41168e2ccc2a280070016012c59e819f170e0c8c72c8651062210aa025cb41130a33c400380ed119a13cc6c78b41001604e40ad81df028a1a0c25c8b3b0a8a2fec0c4883d1c12385c1cd857915fa377c5508f61168e2ccc39088430ff62cfc76e81ab00963d3c31c84311e2207fc749810d1dda3d7463688f90772044c1d5877b1ada31f453284451a4e17a43e541ff9666221430c8b4113da17144fa418996822ccc59a88ab0855002e0058b3f130a2d02059cb4116662cd4326886e8017001c0768b4704062e1c025800b130a2d02025cbfb15fa2ccc442800701da15145a3836b168601c422186de8017080c00380ed119a15145508b4706d62d04005886910d621845c1907b107a11246c8850f1675002e76e8b4103be002c0ef800701da23342188bfb16662d0450688ab0096178435a86b10c5e02cc39c89f4816717845a081df08f60624059404b83be2d04218804b0e7227d2025c0ed0a8a001c0ef8b411c9a10c45fd8b33154208c421387c704a6012c5a381df06d611244c090090bce0edc6b58ca31fdd012e33a81df16820a6400380ed1c9a2d1c4b9854515fa06ac02587c703be10c45a082010165012e3f087dd10b9002e684824503fe33c400380ed119a363c2008aad09e62ccc36b8ba10ec6002c7048e17081204f40ef863915f62be457e854515423d845a08b470e560d14378804b124a2cec5488e9304ae06ac2228f111e9e338444e8459016a31b447c83b902260eac3bd8d6d18fa3bb453241ff9afa086c39c81fe843733c400380ed119a363c2008aad09e62ccc36b8ba10ec6002c7048e1708123e6c12b81df0c722fec57e854516822d1c7698b3b1bbe06ac30b8f4f043632dc0ff424583be2d04122873903fd091600380ed0a8a2d1c1b582a709d62ccc7698b3b048a095422484d3034610d42a68fac84ab001c076854503be2a845a08aa51b2109165a380ed0a8a001c5998ed316760dac15384eb048a112426981a3086a15347d6424583be2d0414c88eb168e03b42a2800715fa2ccc7698b3b03562a840e58569048a25f449689a906c5091600380ed000a2d1c2a28b3b03be2fec5998885154213ac1b58b411ae22a945048e3f04b2190c0bc8576843b33c44668d8f080213cc5d087630016385c2048f9b04ae077c31c8aa11682086c0308e3884372a847b087b51d263c440cc4203800e03b42a28aa1168e0dac5a081df16662cd43278e4d048a001c07681df16822cd47268545168e0dac57e80710356080c5998b350c9e077c00380ed1682283457c8afb11562644357854515422d1c275836b106e21ac4318cd1036613544cb850b05f63a1c478829903961dc446a8adb0db628d440a89af04361ada101c00701da2d045998b350c9e22ac3578b4706d615140ef8e4d15fa01c45068aa109d608c410182c3170641ec44884491d0e36446b881790532072c00285690c862ebc148878d0be21b6a101c00701da077c5a08b351c9a08c45a3854515fa0dac0388aa10cea001c5998b350c9e03b44668b4706d615140ef8b411c9a2bf4038820304aa10c445586af15f62be455081cb15b608744fa4255968e03b42a2800703be2d0459a8e4d15fa06ac1b5807108622ccc3278a0d15f22bec45589910d5e2a8412a8b8320f6265c2248d91102a0a640e588d50ad220b41344255800e03b40ef8b41166a39345998b470a8a2bf40d5836b00e210c43278a0d15f22bec45589910d5e109c3e38203102a095437a8299040202ca12ac00701da2d1c2a281df168239340d587e1103d))))) (q (q (q (ReplayFast.packedGroup 6 0x377c3858aeb132e20841978981039632fc2c8405596822ccc59a8a0d0896077c0038e0b1af62d7c678839b03f212dc68381111c2e188c7498edd166e14c459f800b1b1e3e6c22284fb1e9e0f5c204850d1c9a2cf40768b470472160429988650a3a1eec78889950069012e4ca81be806b26342c3400b9e9e2ccc3118e931af62cd45af8cf1073607e425b8d0702220f5c0038e0b1c2e10240ef8b3d175a03b459b8b470f5214c444a858106d6141c0d68a1f04161b1c26a844904b6154c26e85c916ba25cc5088eed0fd621141274007800e2d044c28b3e800f001c4c28b40800f2ccc442865b00162d1c076803517aa001c5a089970b02012c09687c50e8201ec02b873913e9012e5a380ed006a3c442c08e0917aa2d04599865b0016265c0a281390ff6056c3908885000e1ed4678839b03be2cdc6bd8cef075a3a4c25b83d70b1a015403d86390e6604b44a286cb0a621cac59d8ddf0466385c684857b0a1a0f9449284fb00b22ccc442865b01da2d1c2c08b370e5615ec44e8007025a08cc0ef8b41034e002c0c48bd50c32012c3b38a0f0566128454b863a80b3363c30b88650a9e1eec07e8edd057e045c28e8f6118fa158c02c8f4f09c20d042a38687093a05ac239807d16b1045e3da854f0f763a4c78883d516823bb413540fd930a2d0203dc0ed168e2d0c27083410a8e334c3434055825204dc7fd40359682261402a8b41001604e40a281df02b61a0c59d8b330cb6001c0c4883d025a1f1401a873913e90156005815b02720514599865b110a001c0768b4706d62d040ef8b3719de01540d38683167603f44ca84310282045c5a08b330cb6265c44281df13ce134440982d700f61f7c1344117911e3b747b0800b166e33bc7498cf1073635ec1d684b707ae2d0409c814503be056c02a8683047623242988b33110a0b0c395865b031203b459d874f022e03b45a3836b0a0e3c0c50f81ad08b613542b98faa822f363c0f9859b1e22377c3fd8721168e0dac31c899502823d3c7768807070a3424455858a81fb03b42a68b471686055c0a88686819f2d045998b35141a199202accf1073635ec1d684b707ae002c59b8cef1d2603b45a38b411666196c0a281390ff6056c3908885000e0dac704858d1e2204b40ee85310e5634ac4fd894504661f1459d8ddf0b2a01c46848e17131a0f942868f61124a13ec02a8b370e562d0459987670c1e27d202acd8f0c2e219401c87bb1dda09ac4c28edc80172d040058985167d002e5a08985166603b45a380550b02001c5a0812d0f8e1f143a0800b17aa13ac32d836b019e2ccc0768b4700aa16040038b41025a1f1400580570e7227d2067cb4306a2053c0a48187123635ac61440679b66386c0b94057966603b45a38581000e2d0409687c70f8a1d040ef865b00ae03f44c04057800e03b45a385811666196c6f08b35110a15ec44e831103be3b743998b41025a1f1c3e2874104662cec2bf857d07aa069c02b81170336068c21a817d00ce246c6b58c2880cf03b45a3819b034610d42a3834109d60dac49f8d650742019c0dc81bd079a1eac5968125019d045e59980ed168e1ccc59d83d5000e160409682330cb6077c5a081a70f8a1f1c3a088850af6227402b8bd506d6241434685011ad6151c1a0889d16822ccc3a081df034e2d1c275865b06d630a448d8a0f12920e845d181790efa362c501843511e204fa07ecb4706d62d040ef8a091ad61fa42f5824307a23fba02bc0071682015c07e80ed168e068c0cd843503be2ccc2c08007025a08cc50780ed168e2ccc3998b3b17aa0f545a081df0a9a2a94479813e81fb35ac61440579e9e03b45a38bd509d60dac26b8d6b168e13f47b08501000e03b42c08de11a122cd40ef863919e20e6c599873303063824749858d119a13cc6c784b91c2e14346ef8b3b1e220f543da8b411852283c5d1875d0efa369402b8c3701fa35f433c82251a3e05ea02bc9f51681015602a8985168101565a3800b09d62ccc32d8885000e03b41b58b4103be2a8402a805716821cdc39c89f480af03b4599865b110a001c3fc800b15422d1c1b58b41006a28cc5c1883d20f62d0c22480b31b22072c2b482a480ab2cec5b38e6d0e162bac73287bd114a204440e8cd1036623c46ba4035800e2ccc442865b1dba2d04695812d0b2a1f143e3889d006a01545a380ed1666196c44280070ff20dac15381a303be01c45a081a7141e015c2248a2480af2d1c0d181df01da2d045d78aa50df901566b58c28806b001c599812d0f8a1f1c6b58b4706d603b4599865b110a001c695807109d618942248aa1168213542808595025a1f143e38de105a606ac7a7889d1a1238240ef81a71852283c5d1875d0efa369401a8d7d043a347c33c80fd13e9002e5a0800b130a2cfa005cb41130a03b459b8b470f52002c78885811c122f541ea8cf1073635ec1d684b71666196c442800706d62d0476e872b1cca1b2c2c1812d128a15ec16985791a1208cc3e28e171d26143402a8cf11af60eb41cd80ed168e002c2c08e09000e2cdc3958b33110a196c7328579096e251470b8b4105a63a4c286812d0f8a08cc3658d09166a2cec0ef87a90e3215b42bd8edd1e222f541ea836b09ca25cc0258d8f03a2111415580b50a3a31f402c8f4f1dda10541838f6080ab2d0c7a884e10682151c6698eed00ae) (ReplayFast.packedGroup 6 0x3f66e48f8702d216dc6f68d8f166e35ec2988e370f6d03761d68a3f1c0e37240f980511b1d027e5a18b371f5e0372026c0070099014601380511679025618a8b3a811f2cfc4c28b4080fb2d1c2218aec80b3001c6e48b4119e22ccc0ad85d50e421b8202ac007167608c40268b4103be25cc14c839d00f900960128b3280172d0459a8a150129001e5a08007130a2cfa003cb4103be23cc5a38b330016001c328865b0c9e196432a8b3d166a067c5c384c316922cec12083f10c59001e5a0817500aa15140038b41168e077c5998581167a13c402c4071815e2d1c7a583710dc90156047800703be2a945a084f1001628244798b47166601540cf809f001601c40038b4103be087a04fcb871cb22cd4225831116c6419453d86af122a25e4317861e811f413c5a04071968e2d0c22183ba80ab001c0ef8aa516822ccc59e8885011e2ccc750809f16860154038408f967639b474c81dd0e6e2be40bb8d6b011d027e59e800703be10c45a084f113e901ee3c5870e80172d045a38b330016196c59e807b0b0205d203dc1df00162ccc32c8b37168201ec0058b330cb62cf45a08b4710a600d459d80fd1686110c0fe407b969214244fa40359666196c59e854d0472193c59a8b471b7a1d3c02b81b7036a10d4645400b80162d244ca8b408017002c5a0809f168e00d422181fc806b002c04f8b41168603f459d89851686002c04f8b41168e00d40308853111d00d60038ea716662cdc0058b430c463a4c678839b1af60eb425b853100f6363c0f98763006a2d0c0ef8b41000e087a01ace0b1c2e35341eb851f1dba13744e58abb0f76214c5a18f4f0472027c5a08b47131a19d477681311e2200d207ecb41168e018422781fc80f72ccc59b800b013e2d0c3118e9303be18e47a782390a62001c678839b1af60eb425b83d7168228247538b47035a082c7b080610cea2cec36a830b00f62d040038b4303be13c421889f480f7382c6db85751c2e099c28f8d4d0b463c4477689951c1633c41d68ea716822d1c599807b08961c7c076c96f0321027e5a08b470b0205d203ecba30f16331a03dc1930196116c391400b800e2d040ef8b33167a13c4005854500b1002e59b834516762ccc7508b470016315c6a54059849a04b202acb471a960fac1b8828e809725bc3fd812a80172d0c5a081df000e13c459e843113e9001e5a08b4716660dac0768007167a160411c800b04522e1c19183170ca20c443578a3312f235145a1844905f610ac0e585690549002e5a0804b000e2cf4599800b01da2d1c2c0864f166a212459b836b1682077c0a081e11f9604cc28481b7036a396c2aa843500022cec5cf8d60809726140038b3d1666002c32880ed168e16043278b351092342411c8b4103be2d0c7a780550096016459d870b15d618ac3938689192a06dc0da87c300f62892005c00b130a2d02005c007167a03b45a38581168201f40768b47000e2cf42c08b410016110c0fe400b967e002c02a80071c1633c41cd81f9096e0f5c59986231d2616340ef8639167a03b4788854d1dba35ec5a3836b16823d3c04f814502b63f1c3fd872101fa001c0768b47167a160400581df1682393459f874f00ae07f207ecd090222385c02c8b3b1bba1c2c57588270c561c9440c8c951a4e1f0c03d8d3f07da0fac7768d170a5e201a04fcb3f0016015407e8b33166e22540768b47000e2cf42c0836b1682077c726874f022e211c3ce8837013e072208bcb4103be25cc4ca80ed000e2cf45a08b470b02045c22481fc822f2d1c0768007167a160411c81df168239344c6874f061a0dac1248575118a032c080825f0d16324c5778cbf0bed03f6684804a80fb2d0c22181fc80f703b45a38007167a160422d845d089e08643024059800e382c6bd8b33028a056c3908cf1073607e425b81111c2e2cfc02a8b410ff6188c7498b3d01da3c4476e8b370a6208e45a3858106d61d3c02b8a1f1b1e3bb47cd81a5088a29947ee803480af2cf42c081e880ab03b459b8b470f522ccc44a8007167a16041b58b4103be211c2e4879d106e1ca43a5809f0c123f4c668845b08ba064c59d8aeb132e0aa411a404b9e9e001c7058cf1073607e425b83d71666188c749858d167a03b459f8f110a9a3b7459b8239168e16041b58b4103be25cc02a805701da001c59e830d168e03ac59f874f1e9e382c678839b03f212dc1eb8b330c463a4c2c681df0c723c4476e8b370a6235ec11c858106d626347b08eed009611244058a1f0ba60fac6c78d171712064c0f984f7118a3e5441d87630fca0a2c70b81d1100d015e59d8ddd1f7e1ec457588211c2e1fec14c850d11d62f6c50f8c8b08460fb41f58eed1a4e345c7ae844509fa10fa02ac9951681012e5a380ed000e2cf42c08239131a1d3c18681df12e62cdc1b58b41049215d40e480cb14221a2c3f58aef108a072a005c007167a2cfc5a3836b1682077c59a8e4d00962d045998b35141a112c59f8007167a03b411c8b470b020dac0ef800b16822cd45068b33166e22540768b47000e2cf42c0836b03be04ec09e88470d5e18542e488370e5a228c45e876f0eea26041878609141e2e8a005c00b088613840a081e11456071a005cb3f16822ccc59a8a0d0896002c6c781df1c9a001c59e8b5f1a0e2cdc2988d7b01da2d1c2c08e0b06d633c44b980550c2e)) (q (ReplayFast.packedGroup 6 0x15340c9899882271de408c811303ae123c2e842879dba019a11ac8f90fee08b2115ca3f0f35084e205877b045906060c083fe83572d1c22181ab042501a611583248013004400b8068800f0024003402785ca009c7ce4113846a044a112c225022508b6116811285032d1c0d588068323064459940159fce0052021c2310356010a07ac0bd01e909ee172901e81b7036c59e41cb8396013202cc14500b109be59e81ab10ad07664068b3c826f001c0ec4129825204da0c1c22b030507a63488b3c834b06940f440ed845603b204fc09f0099091e26081ab048d09ae003859c84cf259c1ba426583561c8a0cac57d032903ae18d80ea84bf06ac43d425b8b322d0212cc00707bd07be36581ee846f001c11b4257889e06ac3534255804e31ba129c02718e1093e1f681ab12a109362f28daa82233724088424b9af604b2121cd8f17421462089c2430225009e01380068493001c6e48cf1073605a2122c1df0c720132121c1ab075505860d58160814706ac05141418356050208cc1ab023109060d5824a805306ac014412b835604aa033c1ab00cd012e0d5804a833306ac0cc417f835605fa0bec1ab02f908ee0d585aa83e306ac0f8423583560eba116c1ab077108960d58782817706ac05d421f8356263210ec1ab1545030e0d580c2843706ac50c4219835641b2108c1ab20a1082e0d58bd2840f06ac576420383562892100c1ab191907fe0d58bae83df18445a441e994562d220f2c1ab0a69078e0d5851a815f117405741e187361b547fe84f302d201446e441dd828a05743d941558a66055404541d59796118a0c8cb3f013206420d5c9951681064e0c9840283032f2c0c04093966a22ac626407988420bd40d540758462024c03a8b37167a234403c41d18012001a0e4c661199e09a206dc0db188206d434741c7967a0b9429541bf845a3dc20dcc2fd0cd2193c5b28b3c824b0b9409241b3966e14c46bd834913aa363c09685571a123fc40f940938c860bd433b80928357200c82e419589d233a20c3c0ef0d7603920b1c4c91669033e0b1826081630b943644069967e10d42dc405b8ad20a9201ac035130a2d0201acb3f030e14c459b8da51b460b8c058806916662d1c5a0800700b606545a482390a9a16043868311019e15a45758baf167636340f380350856167a067c531166e01345a3836b169206942c0907b04522d046d28a67155a072c0ad81ab16922d1c2c0870b0ebe2cec41e8035019d06ae4798c2e834b11244bc4195932a2d02034c069168226545a4406998ae2cfc0138531166e0b8c11c842100d102c60ca8b4080d32cfc2a68099056e100c05880690445065659f8c57168a2d1c4ca8b490b0221ea0c9c0b1056d06460c082b6831f26545a44159994211740ac4187956a2cdc2984161969205044478f4f1ec2229a0a7c0c50015025611982390462025200ac84705f2053c41c82d88003005c0088001002a15146168b490d16058459e9009031e30b40c3418f83be2d0402684eb0fa627040c4818f16822d2400b8011046228944c28b3e831f2cec73688a50e16063c1198a25130a2cfa0c3cb4118ae2d244c285b882c3004400a8c2d16921a2c00b80150a8a2bfa08bc42b0dd101f627a8d27022e0fba02bc2fd0cd217fa005cb41168e16040fe816103be015c5a08b470b020624005845b08ba1a2c1138e0305762cdc2fe89f480af0584678839b000e37240b483d7168e06240d6823916822ccc00585811d4e2cec6ef8ffd107a18340c18b371af60be41d68a3f095a147c0c88c57130a265c4c981fd00fa126459f8edd08b6117402b868b1e9e033424389b1057611344fa81870dda35343ca8e92832326545a0416182c22cfc4c28b4082c305845a3803b0d1616040fe8b4082c3009c04c800b01820b947ce842101de11e419d8b41130a315c15b410b85fa19a40ea40ed85ca11c4549400b801626545a0400b8016409459f400b966a284c5a3810b1a0e3e1c59a8a13168e16047538f1100a2372411c816907ae17b40058b4701da160462b887a81db01845a0400b9676377c7fe860d064a223c6bd8b451ec22d04776831f00a618e47658607030619d451f851f12323a4c17282891a9a05840d7800b1e9e397c076410b8bda06240c98189004e0b9404c89d11a0e16dc6c782871b9237b42a68b350b023a9c788888f168a3d8431c860d17522d047768d29147601840738e931bbe382c0858a3f032a385c6938f4f1a9a06420c9cb3b03262cd445a81890bda0554340833718ae2e2c22b8b3683272d142278b4114023b4442b4189800e016a0c3c2390b02153429c8f111a6a05f42b082e705be1f9477683db0acd060e0d682dd16b506062018ab700d22dd209bcb3b026e0792040cb35167618cc0408f3882f71124227826f1b2105de18888ab099505d6151843d167505ce4b98ac105321c042ec416b966a1acc3148fa882c32d1c0d682390e062cca088c4b30221055e002869e82a32cec2b18cc482631b14098414f966e017c4234149809a077c4b98b41166621646e08aae804b04ec012413f962a27d209ec0771cbd014e59d860d1bbe37247c381691ffa014a09ccded032904c60da800f00261604794412585f20bd4092405180a2001a096c31f1b1e14c4454412598b22cda029c31f00a5045e4c78f8a8223372425682e90785) (q (ReplayFast.packedGroup 6 0x96c8478b3308422cdc01f85631676153411d809b0556149c1ff83990e9204943e689f48557315c105425b8a8a0a8c59f854d18ae082a11dcb3705462cfc5a08b350552158c12d823a85530a945a34221968e2d042b482a90ad20a8c59f8b37013600fc1538231053e088400481de85530a9459a8669168208c451b8b3a854f2d041528b4684e32cdc605827116e50a7e3958233047208c47148b3b114a09e417c829e854726145a04271815609c214fc88b1f810a76704828f84621604186870c84432cec1108b40850f113c11a4283966a2434440871c84c70a8c73f425b8a9a151462b820a849b270c165424b966a2834334832f1326265c2ee42218442013211dcb3b114a2d1c5a08669162a27d47c782a50ad204a2116ce091af6342418f8b370a6207446e48557051217e46ab422584b618c453242218bfa27d2103c941002208ea0face3511fa203c11641ef833e10da0f6cdc9147e07c42ab8df31bea403c55682b4829f013459e814f0645052e2bf81d10a9208f40a586370d360cf42678bab00cd078e0e88dc9167a382c5c38f0f01dd01360268985168107866e483b504c501365a1804d18ae198a0e6c37318b5008e6e4854f004614ea0dfcb470886151462b8206815b02b45a041739af60eb459b81f302e61ec469385311c0d05ce6e4822082bb05743798172822723f4089411987222d0c7a78639093e1ddc08c40ef84962cda039caa5166a285445585ed098a1984760807281cf0cf40df40e5954a093204fc231167608e459e88a50a8600ec59f8099084208fc11e8487001208cc05b80e50152194c59b809f0e8a018205bc2f905ea0c5459b40b58a9a21fa056c7af13e5028e22280b4812f2d04776828e8127026421080ee80ff299463e823480d73d3c25d877b0449019e0038b40806331f41f48234800f00c459980071686261462b8662800f01ac0188b33168a006c2c08b3d0a8a2cdc2fe80070c3a264c0338c0f136202c2035c0311666006c00382f500cf08c44c282a505062cfa018c65300373d845a280070c1a16047048b3d1e2215146e48ea71bbe0f7414e8b3f1dba2d047768a0900ce2ccc678804d048a062432d84b503c23a4c70b851f003616045a08067166606240268cf1168a23cc1188545075a35f40f48aa50efe30bc2b482a480370a244e58abb00360a340bf8f4f1ad2111c03f8093000e151459f8b4114122ccc2c08b3d0cb60624223807f09c212d4118857d0afe2f546e48153032e340c03582310a9a054c14d83411d1e138468184f90062106c62b817d16a501ae6be81af03ea07b4417803d0a5a01ac04b87ac81272cdc6bd81af18ae13842c08e09000e18346b48b45167e2d04479854d04622f542a281e302fa15a40498ddf0afa15fc6e484f9169a0fbc68485b281272f8405682ac80ff153448c848713be315c45f40319aca2f3c01880b70399019e14e8b450b023c442a28093167e001c5a28b4111e628247768edd1b9218346ef83dd1c122cf4788890d211e33cc0f08e170a3e028c31c806718ae198a033c0671af63fa41ec89df01ce24ac03f40a39686315c33140939d26024c0518009167e10845a084e1068227e41988261058213c44fa40a396862d1431c80071b9218346ef83dd1af60d240b48ffd0b02382470b851f166e3bb45a08f610a8a3d3c071801b9d4e353476e89cb15760a341438c6d003625dc35480a281c714c46ef8e091b92349c14480dd063e33cc0f78d088127001c0048b3f084202645a08a090a9a08c42c08b3d0afa15fc2a282f5008a3fa4351827305623fbc58f891906e20cec4ef808701c6024a033cf4f000e33cc0f08e170eb23d845a28dc91d4e0eb41448825139610140338c6d1c3e08d463e8a651dfe3c0420c84130446022c6ab8a3a853b26145a042359ec22d145a18f4f0c7208d20ebcabb1c363bcc5cc88771c6a04ac47e81d70fa208b20e4c1c916690a462a7825a800f2d04003818e851f1db420287af0ab10a3676e8eed0bad0a2659d8ddf127108ae51f81f0844335ec59b83ad03e608aa043cb3f1c1e10d4043826084132cfc04c854d0a862f2a0f8cd271cbe382401a8e2282e32d142b181710929079e2b18231054a2d1a0a3cb371af60d244ea85311b1e07cc25986be823f047c5018c371f7504be59b82f5028e3062071c12f0cfe038a0e9c9851681065617c82e520ed041e02282f5167e002404c84211c1e1a1207fc0010725037e38088f314ee39d410b8af480db077c3808aa5009a29dc479867515de0882032cb3f0a9a315c032405180a22f542c08b3d130a2cfc1dd854d0a8a423c59784eb0afa15fc0cb8231015e079c13982b1073e0e8c19d8371128601b44cb86e503a6264c1528b45136215a4479857b015b1dfc73a4097832e138c0a982090a9a1c6c19c868b170e0dbc1ec8961106200040568b41211e037c07f84af020e025c14240ff8d1603fc20f85051a0503fe2718197032a0ea428280ff1cd623fa06fc41b01be0ea2035c19700a2153411f809104e607c422184e302a624cc1a0806b182907c6028854d047e030c04882bd170e2d0c1448b331682196c41881f109d615a45c38197123623344798aa5051624646b582ff174d07c62638b3b00c2194c0f8406b80d6365a145ca091852254c13387811ce90a260288421010f08fc04380bd0122) (ReplayFast.packedGroup 6 0x77c6788b41141a2d1c0e88dc9130a23cc59f9065014e183404d8ddf018a00bc05780cd051228fc7058e5f0baa02840268b41130a2cfc0e882310cea026c6ef81df11e62a945998b471b9234040d6830b1af63f9c0d7874f0016287c781844908b600dc02a40a1828e0a3c05040af968e07446e48e09051213cc0fc80f1015e341c4f487d3086a1a5c34540cd89e634040fc402f99e22ccc5a381d11b92160401740c5814e026c0e882311682261459f8cf116662d1c6e48257043e00be70485b3005e0a22053cb41130a2cfc2a681df16662d1c0268b3b143601843298c570466113c0f240259682283402685ed004a2cec03088b5014e2ccc0ef811b0bc62a944798aeb0e16085c79a40a79682009459d8a3701e6030405e80bf00d22cf45a08b3b146e17b40e88545130a264c4cb8b3f020e270c1a6824d0132108459b8c270f9a319408f4069968e2d0462b8985167e150c2a68200804b2d045a3804d046200940308563054900965a08073168e07446e4828900d22d041188b47014e00945a082c3115607446e48073051218342f68a0d168e2a944799065018a33cc06b80d301a203540668d07017a02fc34580e103a22d044c2810681c32cdc6bd80e303d20d244ea808f1eb6002478a40cd968223cc55281d104622d1c000831f0b6e35ec6be84eb119a300c0ee8185074503161188b471682013427981f900be065c05784eb12aa0bfc00384d30716109422d81f7183a1b6c4dd8e68814f2d142b182a480d32cf42c0806904622d3c688887480d333c4279806903f1026e5a3804d168201842278231166626143298211167d023e4ee8f96804b2d0416188ab03a237240398289046217b45068b47009a2ccc67881df02362d7c2b884f303f20eb455288f300be03c40cb84eb1afa41947cb8d0705fe16cc0ee81e9020204141c589d9004a1ab2039ce0b0586382202fc4f3119a07e202bcb4700020dac0e8854d00f100560a2815c8003000459e80150b022d1a00ac001002a015c59a8b87168d015e00a8001168201cc02b836b168d015e02f8b41141a000459e801505c608e40268c57130a07f459f8b470892116c22e825f062e1f8c0cf81ff069e41ec18880570ad22ccc6c881fb022d01ce51d81df029e2d1a02fcb4100022cf400a82e304720134006800f002206740058515069e3964462805703be2d1c18881a520f640746c88282802b000459e801500be01cc0db8b4680e72cf4008800f0472271c2c08b4680bf0054007804d00022cf4006800b0a2a2ccc0ef8b470b0206dc0398a2f0266017a039c01516820aec4fa405f966e173c0268a9900022cf411c8b410dda180c2a980e105fa0d1a00acb37168201cc599899300be01cc5a38001167a00540d6818906d606d441b80c5013616040ef8b33009a2cdc54c82391682074438386ed189e1d4407f815b011e15340ff82030ad2116c345809104ea05d40b58b3d036a160411c8481019a029c1ae880481ff000459e85811682013414c897311d60d947e5845314dd017e72d8c3113e90056062809b00022cf40398b470b022cdc59985cf03be013454c82391682005439486ed0ea2154c627805f068e0b6459a82fd062228ec070842b06d63f2c14a84530291005604d8001167a01cc5a38581168201340ef8993166e2ccc2e789ed153208e472d80ff089e1a2c15e8a41027e27d43108015166a269c02f85a7037609dc82540ff9682000459e8b470b0207f2070cb370b9e154c1b282f900be0b6459a8311141a045a062c0731682013459b8b330b9e2a646f786030e5a27d204dc001167a2d1c2c08b41089207f2039cb4100e6261459f407380022cf4172823903a2009c73f807300b62d1c0ff81030136000459e807304322d1c0ff8239089e120c10181b50921026e04d84cb04de043c221815902be15aa04dcb41168e031434581fc80e7000459e8581168d016e0e88b3d05ca08e473f8b4703fe09f462080db036a116c101403f966a28342254001800201345a08061167608c402d8b37007e2d144798aa5168e27d43838c2f0ad20a9202dc001168a0a8c59f8b411fd2016c486908f18520f64495816280b70a8c5a3809b08ba016c1be83810cf9016e0008b41009a151404d844905462cfc02d82bd049e15a40fd807280b700045a0804d168a15145a3809b08b6038422482a3167e3fa4275868b137e0d5401e85011b2203fc5a08001168a151404d8449168e116c1aa868b0576264c07088f300b6265c5a0405b84d2016c42540ff97ea39bc48688f30be20f647b489ed03120a942b4828a80e701340008b451682264c07f88cd05462cfc55288f300e630bc48583d881ff2d145a0804d09e22a944798e4e81c32d04026823100c22cea04dc545168e026c11f823d090e03fa04dcb4703a20a8c59f854d03ca0fac1f6839306d6121c1608e0f106900060e882a3167e15345a3844f013613ac00081290a8a3494550820b03120fac1f6809917de0382094c00101360a8c59f8b410252423c5a0412987b218fc83482a904963242000c2a3167e026c5a38b41047e08f4243812907b20004847412984622cec1518b3f01363fa451b8b4080031514000874481370a8c59f8b41166e1cac04d8221047608cc11c82311676229413c888b166600242a1829f05762cd409489f484770a9c1518b3f1682)))) (q (q (ReplayFast.packedGroup 6 0x2d1c0278b3b0ac60a92019c0611676022c0758865007201440008e93003a13ec09a850d168e07446f18b411e2210843dd8eed044a31f4217823517ce1a6c0194051930a2cfa011cb3700023a4c09a850d1682008c0288b4100aa2d1c62b869280ab2cec4c981d880a3261459f4023803a00047498ea7157607445a084fb009a37247888b451ec2018431c8ddf0116008c3dd8eed02fe261476e404f9682264c0ec4045847e004c006802f166e2d1c5a0804d008a153421a8085167616141058060808b2d044c28b3e805f00bc022403783a22cfc0048036808b01145a38b870cb62d044c28b4700022d040e88b3f020e153404c842117020c8404f8998808b07445a38b4106de0dc44c28b3f006f1084043402f83a204540838985168100960e88531166e009408a8107130a2d02012cb41004a088c0008531166e2d1c2758b4103a2108419d832107fa0dbc4c28086804b261459f401d968200744c28b3e803b0094684802f1afa0c7c0008b47166e13ac00e8b35168207446e480371b1e38dc0278045004a34240178d7d006e363c71b8b37166a074400083d90a9a0c7c00e8b471b92200c0288e090aae403453382230f4e0cec1218cf11c1e021403740459bba08dc0f6822b05ea01142108e0f016a38240398b6104ba1ee42c087ef01ea121a028cb47004a2cd40178b37170e2d042c081ee809f372459d8ddf0c1a08aa01bc0251a1200bc6be831f03a2372401b8289006e2d040278985005e2cdc0128b35168e07442108de90012021a027c02f004a35f412c809b1bb900de017801d166e009459a8b4716823824039858106261fba017c02f167a009401b822d0a8a342470481d11b9203bc6bd831f051201345a08bfb124a355c4458095130a2cfc0308043968e113c203818d0362080a01bc025166a2d0402a8b4100ee2d1c01b819709d600bc59e8b41009a010c2fc826700c1010e0278ea7006e07446e480251a123e1c0b483d700023a4c0178e090b1a2cf459a8b4716822cec7fe82891c2e14346a6806d05ea01140428099084237a4028868b008501b60e88b3b1dda2cd418c865b111602546848b411e2233c40e980f11dba122c55e8db31eba299463e842f00fa2d1c5a0804d02f601b4038806680fb1e9c0a8864b0c7a059c11a82f70ac212ac0914077930a2cfa02ac3d9130a2cfa027c8cd006f07446e480251a1200bc7048b3d168201346c785b7124a0a2401b804f0bf2015410d806080ab2d044c28b3e809f276c599403783a237240128d09005e38242db8289124a363c59a826b1f3e33cc0e181d8805f14c40128b35168e2d040268581005e00dc0278b87033e20f41618c7306260624550837e809f14c4017803719e2074459f854d168e160411c80251a122cd45a0804d1b9235ec02780730586032c064812d04b21b3c0ff8201001606b41828ddd1a3e34742b0855d086a0dac28381270261013e298802f006e33c40fc8d7b03be2ccc59f8b470b0208e40128d09166a2d0402681d11b92013c5a0804d00aa08340304055804a14c401780371af6363c09b809b1bb9013e59d8ddf028e1834186874f03063e045308a3f03e206b416a800b05be211c1f285071772347c68e90050da2049c3d3872112e618f40a188eb0ad238b45ed8250806f2cfc0128d09166a2d1c02681d11b920b947878b0f03c603040468099004e10846c785b71676377451f80371af601dc1368e5f19e637d47e38b611fce055c13d4037967e108406081d100122d1c2c082390fde041c04380f70f1900be4c28b40800b09245998b3719e207e44e4804d03a237246f68e171c161cac5a385b31c1235ec298811103e6363c0d68bb9194e3d6c59f8507175a0c4c7f38b4100e642041b581df144208342248005168e0dac5998b370b6607446e4824919e207e46f68e171c1235ec298811103e6363c2838a2108b63c0c7058f5b167e153402681ad17721cac4558bad168201cc8408a0d1f8e046c256876b147e09c46ee80490e9e3eaa002c1cb053215a457580050c7a317402781fe804b2d1c01281d11b920bf4334864f167a382c59982390b02042c19181b2804b2d044c28025005e00dc5a38b3f00aa01f459d808d8e9e081a03ecb470b022d040268061089e07f202ac1d1168e160402a8b411a0e28dc6bd831f1b922cec6ef860d01da28fc09e4055968e16040bb82e5047201143f78055130a2d0202acb3f01321084049818701f6313201bc055006e2cf44558e09005e2d1c5a0807d00aa2cf40178025168228345a381d105ea011404689851681023659f80090842024c06c80f90f1a021a03ecb371af616cc0f48985069217b40e88231168228345a3804d1b922cfc004821f168a018455288f320ca0a2418f89d50d72341c6f482611e06023a02ac037004a2d0402a863f130a2cfa02accf303a208c47048b41168e01346e481f9051201842b182a4806f2cf44558e09168e07440178025168228346e48b3b1bba18cc01b8b371af614c403e8037166e2cec59e88ab168207a405487cd00a901f6679817301ba363c693807d1a0e37a42f6811d014202dc81c8357011a01a2050c8ab168218cc50685ed023a1cac3e787cd18ca261459f809903862fac1078e1480ab27743224037967600bc5a08633167a22ac50681d10bda38f408e8985020d00be0128b3316be) (ReplayFast.packedGroup 6 0x31f42178235043a110c2be802e8073363c1c784f31bda385c222851d14ca14cc2458e1c806b3bb4112400f9b1e002c6788d7b03e62cdc29880011d2600740e88dc9071e13cc6f68e091c2e13ec5a0804d0c1623240868f11130a018476e8b3b1bbe022c22285330c1a2194012851d1dda31f42178ef3001e014200bcb471682013411c8581036a06dc00b854d086a08043a780611675005e0e98b3e801f0014684800b19e22ccc6c780011d262d040e88dc91e222e6449d848b07cd00160058b3303be00040c487b5168e001459e8e0903a237246c7838f19e213cc6f68e170c163a4c464850d002e03ac0078033166e22ac0f48d7b03e600d4298872b03a63d3c0008e93003a13ec0e88dc91e222cfc76e821b088a055404b851d006100d601381be8067062401981ab03a62cfa019c1d31e9e06240008aa11ec23a4c00e81d11b92363c1c78cf109e637b470b84fb0c16232428688ab03be009c599864f0f6a09145a0804d1e222cfc76e854d088a06644018eed012e31b404d858b0cea08d470c8c7d011629940f987fb1afa1cac7dc400f80023a4c00e81d11b92363c1c784f31bda385c27d860b11921434013864f16822d1c1b587b51e2215142be8bd50b66261459b8d7d167e3b7427581f30a9a37e422288031dda025c0178f4f18da00cc0e8854d1e220f341e5814d055e0bbc1398b530122105c007807e80673fbc019803d06760cd45dd87d5050a397413981bd0122033a019cb4703a20004275802716820dac00e8e931b923c445b68c5308361fcc62b8993132e3d840be89c30482073c0aa402f80022d1c6fc81d10a9a13ac1b58b4102a60d0414d847300463fbc5b680491236106c39e82a50c8612a474a40238e7e3f5a00bc00b014d003e05c8b46800b002c0538b470b020004005818906d6074c59f81411e9e003c7b08edd006a2ccc32781d11b92363c3058e93071e33c42798ded11921ed412281df003a2d04788883d166e35ec0028eed03e6143414081991dfe3c044e689d301362a943f680119c16022a007c1d3167e002c0c4800f168e16041b5844f09fa097c1f68d16801f2d1c2c08b410022005c22d8265130a2cfa005cb4100162cf45a385811a26008c06084cb021226145a38b3f00121202005c001005e2cfc21081d1013215340048edd004619a474981351b92363c1c7801d168e3c4400580331dda00e4007803b007200bc0118669006617b459f842103a202642a688ab168228345a3804d0c66018408e844f020e1a8459b872b1e92315c0f2403b96763ff40428e1704c2121c28684450076175c5e78f4f18da013c33488ab168e2d040268f110e5619047a4821f168a19d411a8fb90025013e59b82f506422b2c7d84013863a31f2007c039005e008c33485ed167e108404c88ab168228345a38013001e04bc395804f0c6601a408e85810d4215ea027c02f167e002c0e88dc91b1e0e3c5a3812f0a9a02645f78d7b069227546f68e170e56117401c80230cd200cc77685ed1dba22ac59d808d17fa013c37c86670a022d140b88563043e086c03a84790b662faa027c1d10a9a2cec5fe842116822dac001804503ce2d02022c0011d2604d4286801d088a175c7888a6518fa10bc0e88b471ec2075c11a80e71d4d00e601780230cd200cc7768b3f001617b4000842103a215340048edd11563a4c09a8dc91b1e0e3c00e8b471682013478880bf020a040460e8037025e35ec395834913aa37b470b850d088a175c01c8b47005e002460e812f0e560b0405f80bd16820b0c0118669167e108404c88ab009e01a42a29039184e31943a480e913e900e659d81eb17fa2d147b086390cce2a945b5800318f62994095817918fa10bc7538297067a08d2019c009168e2d0411e8c1d013d00be4c28b40804f2d0411982311435008e011800b167e26145a0400b9c122d1c2c08b41009a023459d806104be0fac1f6800b17120dac30440239a12363c5a381d1004600bc59b8d7b0a620c9c8128b3f0a9a108401380011d26007443281d11b92363c1c785b71bda385c27d853b026a14340128f111dba14cc28e8c7d085e2cfc04c80091af62cdc6798b0f168e013414f8eed006600740008e930a663bcc2988b0f168207447888b99042a3bfc780840f082e27340b289d30bb600e40e880990a9a2c3c5a380011bc63a4c5a0804d1b92183407583e71e62377c77e806107e61a4a01ccb3b1bba0782019c03900a2113c108869300663d3c25d849f00d618e47b181f480733c440008e93003a21940e88dc91b1e0e3c2db8ded1c2e13ec29d85330a3a31f409a850d004a10bc02284211682013459d8ddd00c222bc01c8531168e0004749804d03a237241f38fc716c232745eb8485081601ac32b8ea68073224c2148eff1e0210643fd89d317ae00e40728f6302fd009e59e82390b020b94060802716ca344c0c881b5086901467b081f4808b01341c881131ec618e41094039968e113c00084210a9a01345eb840b00d613841a08657093a4112019c001168e13846f1842113f2052c21a402f80460f6459f89851681009615c828c804701146848d8f03a237241c785b71bda385c0178d7b1c6e00945a3804d00461604005830300d1008e5a08b3700023a4c00e84fb168e01340e88dc9167a196c445809500460dac0198b3d0cb62cdc44580951682)) (q (ReplayFast.packedGroup 6 0x2c7878e09000237a474981351dda00740e88dc91e222cfc76e80090a8600dc6bd834902d2004c3da836b0a0e017400c8ddd001e10645b090711c2e11140278a6518fa10bc00b8c5700162cfc21081d1013215345a380051bd2150c004808900c630542a881e503520bc4206857f1e65003e0058b3f000207440048b47000a37a42a1803700260dac283805d0032377459d84210132153476e8f0f167a1cac7498135001e2d1c002800b1e1e2cf459f8001001237a42a1803700260dac283805d00322cec210872b08ba050c0d48f0309ae15142c2801b072a315c15b401b884202641d38749050a19cc058400f983a10d43318193182a075417c801b0ce6003a00dcb3d114a09e43e68f4f00021ed40e88dc91af60d240b48e09003a3a4c5a0804d1e220a145f882cd20e2385c222804f18da006c30985bf0386316a00dcb3d1dda2d047888f0114ca31f411a89930382010a00cc421013215345a380051e1e2cf43958de9009a0c64042868b148e09844ba808302da02ac10287a104e21d4c1a980471e45004e0e88dc90002002c5a380051bd200dc6bd834902d22cfc21080091dba3c3c7048e93026a3bb400e8b411e223a9c55d80130032004c5a0800b168e00146f48b3f0a863c3c59e872b009a018402185450b0a006c00781250ce21f344fa401b803a00047498ea7157607446e4800b168e00146f480371af60d240b48f0f1c1233cc1d681391bda385c27d8edd088a00947888b41167e3bb41128c7d085e108404c854d04121d246948041050a1b640c9802902de10d200ccb3b1ffa0c640428e17148e0984117850d09f611140a18f4f004a08946948c6d18fa00a411a80191dfe1a4c020802d07e62c7a00cc01d168e00047498b411e22050c0b78d290db200a2009c00b168e00146f4854300122cfc5a0804d0036004c2c280188037002c20c81d11b9200045a380051bd200dc6bd834902d22cfc2a180091dba3c3c59e872b1c123bb400e8e931e2233cc1d68ded0272385c7ae844514ca31f4217801b05f2007c452800f04f219c43e69082803f2cec14980850ac608bc11a401b968e001400581d11bd22cfc2a180651cfd006602180608027008400f801916760c640428db5077d003e5a0804d0d9201842a28042801707446e4824907a6077c6788b331dda001400e8b4700023a4c5a0804d1e22002c0d68197106e06c40d48b3d1c122cdc0fc8fe70cb616344458ded012a385c286801b0f6a3d6c0278b3f1dba153421a8445018615a40078b470a9a2ccc59e865b1116025421a80c30ad2077c5a0804d0b0a15ec59d877f0f0e1b944798c2e801f0bb40f28f4f18da005c55280df0025002e0e88dc904920f4c7768005003a2d1c0008e9316820134788800b1676377c7fe860d1192003c753898515763b740118bd50886116c22e844f02f63d3c1138f61007220f47048e170a1a13ec4e58025044a00c201ccb41130a3b7400e80011d263a9c55d81d11b9209241e988c9048a33c4599804d1e2235ec0fc8fe7147e1fec25682810a1a272c051804b1c1205fc02c8d6880472d044c28b3f0a9a002c59d823100462d04007800b167608c45a380670ac60a92011cc5703c9006e0008e93003a13ec5998b4716823c44753898515762cfc76e8445004a089463e842f002e080c2c28b3b0dca006a00bc443050d003e0058b3b04622d1c5a0800f0ac60a92007c0011d2600743da81d11b9209241e9800b1ffa232459d860d1bbe33c402f8a3f095a013c7888005001e3d3c63684fb119a2cdc5a3850706d608c45998eed1682013411a8c7d007a0a4443289851dba1114532848b002e2cdc2988d7b19e22ccc5a381d11b9216042d98e091a12048200bcfe10bee3e0433a845b03421fea007cb47088629e2005cb33000a2d1c5a0804d00c2194c20340059682013401d800500c22cea002c05500023a4c00e800b03121ed40e88dc91b1e182c1c78cf109e637b44648b47000a3424028804f1dda08c4306803b1ec209145998b41009a3c4401c8017168e002c0c4836b0266160400b8b47001606241b5813301d62ccc59e865b001e2d1c5ea857d03a21534118800106d60d0448284f702a63a3c14d80231fde3594024891b08360a8439e40399e9e31b411a8c7d0072382c7048581107a261433a8fe71dba1fec140403980023a4c00e81d11b92002c678803b000a34245998b41009a26140308edd1bbe00e202ac1d3167d01460e88e17053a03f2027c50d09f6025a007c00f0077005c0028d0903a237246c7860b00023a4c1c7800b19e213cc6f688c9168e06241b587b503be2ccc00e8b41009a3c4422784fd0c1200ec848851709ae160428684fb166e35ec7a784ed167a38242988585111607cc802865b1fce2cec6ef809501161fec306815110ca14ec3d3802507ce261463687431dba10b449d8eed12b2046201ecb3f1db61114056403b968e074470b80fd0452382200bc00b03122d1c00b84fd089e20dc1b5803b007a013c1238b84809f077c5a08b3b009a2cf45528993065100f60e98b3e80772d041188017168e158c1524017968e001468481d11b92363c30580011d260e3c0058cf109e637b446481890f6a2ccc00e8b41009a3c4400b8b3d1c12196c70b810d09f6003c0d1819b130a018459f8edd1676377c21a860d046203ac77680970072) (q (ReplayFast.packedGroup 5 0x400c8005166a003c0138007167e2d0450681d1000618cc19783730e162bac62d808119ca06541314003802200043da8005166a003c0138b3f000e108474981351dba3bb4683801d168e2d040e88f111676015c6bd8053088a013c00180070e5600440028b351156003c013804d167e074404c854d168204ec00a8e7f04aa0be42bd86748007000c3958b41001e069c0028b351156001c506804d05f20b940ca8c270af62be400b8eff1e021fec4e98b050b7e26440c589af135a260404e401780023a4c00e8007026a013c76e844500162cfc21080090a9a3bb45a38f1114ca31f42178235002e01142708c430175000e73f80b5067a000c7a78a6518da31f411a4019966e01e459d8a1b065e0732009cecb09e217b455288f31c7a220448a80a503920b3c4b989810e0e26dc57a400d800a2cd401380990a9a2d1c59e858105ca094c06d800d06222d1c2c08b41000a2cd4506804d0c660cac3858aeb04fe205c0e2843d12e623ac5ed81fc801b2cec02d800d018e071a008cb3f168e003c0088b3b18ae1a4a008c005166a009c5a08a0d168e0dcc3858aeb0102158c152400f800a2cfc5a38b45168228dc59d8c570d25002e59f8b41000a2cd45a3891906d63b2c51b8b451676315c3494007800a2cd45a38b4103be00645a08005166600fc00881d1167e15340058b3503be009c4018e190026001c007860d1b92341c7c3816907ae00047498cf116be03c46f688c9048a3b7400e8b471e22006c45580b3003e01344b98449000a2cd40138b41141a2d1c2128627190e07dc28086a500f600aa00fcd8f031200cc2338df91c1212cc35484ad02c1006e00880130892001c59f800b001e07446e480051a0e3e1c0b483d700023a4c6788b3516662d7c0788ded1192077c01382451dba00745a38b41009a3c4459e8e0b062e41ec70b83111b22058435787fa803324641b58eca80232d1c00984431e9e001c59f800b001e07443068dc9000a341c7c3816907ae00047498cf1166a2ccc5af80f11bda23240ef80271dba3bb400e8b41009a3c4459b8d7b0a62076c1f284ad0a1a11141468c6d002e31f401a8a6510ca3bfc78089cd146e19d420e80108027001c0ef8005166a009c59f854d18ae0792003cb3f0016003c0e88dc9000a341c7c3816907ae00047498cf1166a2ccc5af80f11bda23240ef802716823b74776801d168e3c442c0857d17aa15fc00385b3167a38243da8b370166385c0278df9005e11143548f4f14ca31b463e8234801f001459a81df004e2d045a385630549002e00280a7166900160028b47001637a40098b41130a003a009cb3703a600da007cb47000a) (ReplayFast.packedGroup 2 0x5a0818f168226140028b35168e074459f854d00020bf4334864f03722cf459985430b020b9404c842104de07fc294818080032cfc5a08005166a283402680070012003c00688ab0026001459a800f004e002c00381d1167e15345a08a0d168e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008088000000080000000000000000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008088000000080000000000000000000044020000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008088000000080000000000000000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 175, 207, 211, 219, 234] 0x40008088000000080000000000000000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
