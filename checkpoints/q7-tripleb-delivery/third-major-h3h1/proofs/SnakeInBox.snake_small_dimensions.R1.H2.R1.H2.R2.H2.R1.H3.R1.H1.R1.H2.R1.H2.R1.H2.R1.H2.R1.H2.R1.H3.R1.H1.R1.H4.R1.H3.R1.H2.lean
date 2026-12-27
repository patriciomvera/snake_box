import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1d21a433829) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe75c738c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee39c6b8c7)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x13783e)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18620c21803)) (.fork (leaf 0x1e61cc31853) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb613425843) (leaf 0x102dfe3fa)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xce595242)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x10218428821) (leaf 0x136e664ca)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x110a1f)) (.fork (leaf 0x1da1b435865) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12d82a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xbf57723a)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x128e4a276)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xba15426845)) (.fork (leaf 0x1021e434839) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10de14426)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdc5b1360)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x141e7c4f6)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 23 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 8 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 4 3 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61bc35863) (leaf 0x1488e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee5d53a8)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb6565234)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12163b272)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0xf21dc2b837) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10960b264)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd5da4246)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13be70280)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x5b036)) (.fork (leaf 0xfe1bc3582f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xfcdf23e2)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc6d8623e)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x130e5a27a)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023fc4087f)) (leaf 0x1021f43a83d)) (.fork (.fork (leaf 0xb615429843) (leaf 0x113e2026a)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xe2dbe24e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1448d8)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 62 [64, 58, 30] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(inc h 14 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xeadce252)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xb255d2b8)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1388c0)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x420740c815)) (.fork (leaf 0xf21d432855) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x105e04406)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd1d9c336)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1408d0)) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x5)) (.fork (leaf 0xe21bc35867) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12e8ac)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xc357f23c)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12ce52278)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c2884f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x110e1a268)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xdf5b736c)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x144e82502)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 0 5 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 35 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 13 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1161f7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x10210418821) (leaf 0xf25dd256)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xba56d236)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x125643274)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xda1ac1682b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x133836)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd95ab248)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x13ee76282)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x610a212422843084)) (.fork (leaf 0x1021c437851) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xffdf83ee)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xca58d240)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13466127c)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de39c578a7)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13683c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x128820)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x149e8c288)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 2 7 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d21e434865) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1298a2)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc738e3)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11b62f26e)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19222424809)) (.fork (leaf 0xf21d439855) (leaf 0x150870))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x103e003fe)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x122894)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xce19431843) (leaf 0x137e684ce)) (leaf 0x1ee3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023fc60881)) (.fork (leaf 0xfa1b43284d) (leaf 0x14b866))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf85e925a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc157b2f4)) (leaf 0x115197)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13c848)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xee19c2b847)) (.fork (leaf 0xfa1ec3583b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1348b8)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdd5b3364)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x142e7e4fa)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 23 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 4 7 (by decide))⟩,(bitC h 10 1 4 (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf05d9256)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0xb8569236)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12363f272)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xda19416825)) (.fork (leaf 0xee1cc33837) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10a60d264)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x124898)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13d673282)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x72064)) (.fork (leaf 0xde19c2782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb212423809) (leaf 0xfedf63ea)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc8589310)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13365f27c)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2dc4f897)) (leaf 0x2022043f871)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x114e2226a)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xe3dc024e)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x148e8a288)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(inc h 2 3 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 25 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 64 [63, 56, 128] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 14 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3545a875)) (.fork (leaf 0xf61bc3686b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xecdd2254)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb4561234)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x11f637270)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13e25c0f817)) (.fork (leaf 0xf21dc39857) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10760740c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x123896)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13ae6e280)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x4e01c)) (.fork (leaf 0xde1ac3384f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfbdf025c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc4d82302)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13d8ca)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xde1ac33863)) (.fork (leaf 0x1f61ec3585b) (leaf 0x2bd))) (.fork (.fork (leaf 0xae15429843) (leaf 0x111e1c268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe0dba24c)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x145e84506)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 1 2 (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 31 6 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 5 7 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 13 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fe3ec798db)) (.fork (leaf 0xe21b43584d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf45e1258)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xbd5732e4)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x126e46274)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x10ce12422)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdb5af24a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x140e7a284)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1021c434831) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x101dfc260)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x121812)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13f84e)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc5b8b3)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11762744c)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe65c5388)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14be9051e)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 15 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 44 4 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xf21a432849) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xe7dc838e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6a8d3)) (leaf 0x19623445883)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11a62d26e)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1322240c809)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1035ff3fc)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xcf597242)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1376674cc)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xda1ac2682d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf75e725a)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc05792f0)) (leaf 0x32c3585b09812e24843016)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x129e4c276)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0xea1942a845)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15787e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615428)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdcdb2362)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14267d4f8)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 4 5 (by decide))⟩,(low h 75 [76, 73, 67, 91, 107, 11] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xde1ac2582b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12b826)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11b806)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12263d272)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xf616c1d81b)) (.fork (leaf 0xfe1dc39857) (leaf 0x153876))) (.fork (.fork (leaf 0xde14427847) (leaf 0x109e0c264)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd65a5348)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x141852)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x6704e)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xfe5f525e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc758730c)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13e8cc)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be33c4f88f)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11462126a)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xe35bf24e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x148689288)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 22 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 6 5 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 14 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x105169) (leaf 0x1478de))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12a824)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xb355f2bc)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x11e635270)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea1d432855) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x106e06262)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd2d9e33a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13a66d280)) (leaf 0x1ee39c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7)) (.fork (leaf 0xe21bc3582f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xc3d802fe)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12de54278)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x20238440861)) (.fork (leaf 0xf61cc2d83b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11161b268)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe05b924c)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x145683504)) (leaf 0x3d83f0780ed1d43305606c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 5 5 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 35 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 13 6 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 42 5 (by decide))⟩,(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12c8a8)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xbc5712e0)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x125e44274)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15587a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x10c611266)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12581a)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x142854)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x640a813024043084)) (.fork (leaf 0x1021c436851) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x130830)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xcb58f240)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x134e6227c)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1722dc5a8b3)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x116e2626c)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe5dc4250)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x14585a)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 26 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d21a432829) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xe9dcc252)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb155b2b4)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11c63126e)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xda1341680d)) (.fork (leaf 0xfa1d439855) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x105603262)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xd159b244)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1386694d0)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2023e460881)) (.fork (leaf 0xfa1b42682d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf95eb25a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11e88c)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12be50278)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xda1ac2684b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x110619268)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xdedb624c)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x144681286)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 0 3 (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 24 3 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 13 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xf15db256)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb956b236)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13a8c4)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xee19c1b827)) (.fork (leaf 0xfe1dc33857) (leaf 0x154878))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10ae0e264)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0xd85a9248)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13de744e6)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x7506a)) (.fork (leaf 0x108a0f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xff5f73ec)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x120890)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x133e6027c)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c4f89b)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xe45c124e)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14968b288)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 2 5 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(filled h 52 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 14 7 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 43 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61b435863) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xeddd4254)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb5563234)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x139842)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x4207c0e81b)) (.fork (leaf 0xf21dc33857) (leaf 0x152874))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1328b4)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd4da2246)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13b66f280)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x5602c)) (.fork (leaf 0x1de1bc35867) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfc5f13e0)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11f88e)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12fe5827a)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023e440879)) (.fork (leaf 0x102a03) (leaf 0x63e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1358ba)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x12789e)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x146685508)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 1 4 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 10 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(conC h 0 (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0xda1ac3284d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xf55e3258)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11d80a)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13b8c6)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1021e43a869) (leaf 0x15687c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10d613424)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdbdb035e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14167b4f4)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x12620c09803)) (.fork (leaf 0x1e61d439863) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1025fd3f8)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcd593242)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x13666527e)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea3946a8c5)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11862926c)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe6dc638a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x14c691520)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 8 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 15 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d21c434865) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe7dc8250)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c678cb)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1378be)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x12222408809)) (.fork (leaf 0x1e61cc31833) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1035ff260)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xced96242)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13766727e)) (leaf 0x1ee3bc748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023f4768dd)) (.fork (leaf 0xfa1b43584d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12d8aa)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xbfd782ee)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12964b276)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xda19426845)) (.fork (leaf 0x1021e42c839) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10e615266)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdcdb224a)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14267d284)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(prev h 4 4 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xf61bc3584b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xeedd63aa)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xb6d66234)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x121e3c272)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0xfe1dc39867) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10960b414)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd5da4346)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13be704de)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x5d03a)) (.fork (leaf 0xde1ac2782f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12f82e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc758723e)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13165b27a)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x17e2bc4f88f)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0xb615429813) (leaf 0x113e2043e)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x108139) (leaf 0xe2dbe37a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x147e88288)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(inc h 1 7 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 3 (by decide)),(prev h 14 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 43 3 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x104169) (leaf 0x14785e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xeb5cf252)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb2d5e2ba)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11de34270)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xba1540e815)) (.fork (leaf 0xfa1d432855) (leaf 0x151872))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x106605262)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd259d338)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x139e6c280)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x85)) (.fork (leaf 0xe21bc3584f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfadee25c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc357f2fc)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12d653278)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb215c2a853)) (.fork (leaf 0xf61cc3583b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x110e1a432)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xdfdb824c)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x145683286)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 0 6 (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 5 4 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 35 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 13 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12c828)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbbd702de)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x125643484)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xf61ac1d82b)) (.fork (leaf 0xee19c2b837) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1338b6)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd9dac248)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x13f677282)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x2402803004003004)) (.fork (leaf 0x1021c437831) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1005f93f0)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xcad8e240)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1622bc568ab)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1288a0)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x149e8c516)) (leaf 0x1f63cc718b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d21a432849) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xe95cb252)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb0d5a2b2)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11be3026e)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xba1340e80d)) (.fork (leaf 0xfa1d439865) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x131832)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xd0d9a244)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13866927e)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023f460881)) (.fork (leaf 0xda1942682d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf8dea25a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11e80c)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13c8c8)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xa213c2684b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10fe18268)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12689c)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1438d6)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 0 2 (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x149862))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xf0dda256)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xb8d6a236)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13a844)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15a29416825)) (.fork (leaf 0xee1cc2b837) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10a60d418)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0xd7da8248)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x13de74282)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x73066)) (.fork (leaf 0x1de1bc3382f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xd212423809) (leaf 0xff5f725e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x120810)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13365f4bc)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be35c4f897)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x114e22442)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xe3dc037e)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x148e8a512)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(inc h 2 4 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(inc h 11 3 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 14 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 43 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f23dc798e7)) (.fork (leaf 0xde1b43582b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xed5d3254)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb4d62234)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x11fe38270)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xee15c1b817)) (.fork (leaf 0xf21dc39837) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x132834)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd45a1246)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13ae6e4da)) (leaf 0x1ce31c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x4f01e)) (.fork (leaf 0xde1ac3382f) (leaf 0x14c868))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfbdf03de)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11f80e)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12f65727a)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023c440871)) (.fork (leaf 0x1f61ec3583b) (leaf 0x2bf))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x111e1c436)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x12781e)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x146685286)) (leaf 0x1e23bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 1 3 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfa1b435865) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf4de2258)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xbdd742e6)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13b846)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xf61cc1d833)) (.fork (leaf 0x106a0b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x10d613266)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdbdb024a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x14167b284)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x11620c05803)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1025fd260)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x121892)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x13f8ce)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63cc5d8b3)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x117e2826c)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe6dc6250)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14c69128a)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 15 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21a432829) (leaf 0x14685c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x129822)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c728e3)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11ae2e26e)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x15222414809)) (.fork (leaf 0xf21d439865) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x103e00260)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x122814)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x137e6827e)) (leaf 0x1ee3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da1b43584d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf7de825a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc0d7a2f2)) (leaf 0x114197)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12a64d276)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xbe15c27847)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x134838)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdd5b324a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x142e7e284)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61ac3184b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12b8a6)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb7d68236)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x122e3e272)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x14227c1081f)) (.fork (leaf 0xee1cc33857) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x109e0c416)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x124818)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1418d2)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x6a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa212423809) (leaf 0xfedf625e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc7d8830e)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x132e5e27c)) (leaf 0x1ea3b4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de33c5788f)) (leaf 0x2022043f879)) (.fork (.fork (leaf 0xe615429813) (leaf 0x114621440)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xe35bf37c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x148689510)) (leaf 0x1fe3bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 2 2 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 22 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 64 [63, 60, 128] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 14 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3945a875)) (.fork (leaf 0xde1b435863) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12a8a4)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x11a804)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x11ee36270)) (leaf 0x3b03e0700d91ac3204c058)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xbe15c0f817)) (.fork (leaf 0xf21dc39867) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x107607262)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x123816)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13a66d4d8)) (leaf 0x1ee39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x87)) (.fork (leaf 0xfe1bc35867) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfb5ef3dc)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc4581300)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13d84a)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xda1ac32863)) (.fork (leaf 0xf61ac2d83b) (leaf 0x2bb))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11161b434)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe05b9370)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x145e84286)) (leaf 0x10f1ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 31 5 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 42 6 (by decide))⟩,(bitC h 53 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3ec798db)) (.fork (leaf 0xe21b435865) (leaf 0x14a864))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf3de0258)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbcd722e2)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x126645274)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x10ce12266)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12589a)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1428d4)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1021c434851) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1308b0)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xcbd9031e)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x134e624c2)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11762726c)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe65c5250)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x14be9028a)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 26 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 7 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 15 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x15069928c))) (.fork (.fork (leaf 0x10613d) (leaf 0xea5cd252)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb1d5c2b6)) (leaf 0x1962ac45883)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x138840)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xbe13c0f80f)) (.fork (leaf 0xea1cc32855) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x105e04262)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd1d9c244)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xd619431843) (leaf 0x140850)) (leaf 0x1d239c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c460881)) (.fork (leaf 0x1da1b42682d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12e82c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc2d7e23c)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c651278)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xde1ac2784b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x110619430)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xdf5b724c)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x144e82286)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 69 [65, 85, 101] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 5 3 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 13 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xf1ddc256)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb9d6c236)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x124e42274)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x7a0ec1682b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x10ae0e41a)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xd8daa248)) (leaf 0x1161a7)) (.fork (.fork (leaf 0xd219422825) (leaf 0x13e675282)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2102202402803004)) (.fork (leaf 0x1021c437869) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xffdf825e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc9d8c240)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x133e604be)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da394568a5)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x115623444)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe45c1380)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14968b514)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 25 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 14 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 43 6 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xda1ac3182b) (leaf 0x148860))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xee5d5254)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb5d64234)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1398c2)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xf21dc33837) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x108e0a264)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd55a3246)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13b66f4dc)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x5a034)) (.fork (leaf 0xfe1bc3584f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfcdf225c)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc658523e)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13065927a)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023f44087d)) (leaf 0x104a07)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11361f26a)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xe25bd24e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x144858)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 21 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 6 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(conC h 1 (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(inc h 14 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f636c5d87b)) (.fork (leaf 0xda1ac3282d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf5de4258)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x11d88a)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x128649276)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x20230440841)) (.fork (leaf 0x1021e43a839) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10de14266)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xdc5b124a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x141e7c284)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14620c11803)) (.fork (leaf 0x1e61d439853) (leaf 0x14f86e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x102dfe260)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xcdd94242)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x136e6627e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de39c678c7)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x118e2a26c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe75c7250)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x14ce9228a)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 12 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 8 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 15 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x367451c4e9d9b3a28da71dce3b14613a6e71d8a2e9d3338ec5164e979c7628aa74ace3b145138b67168a129d2738b45084e919c5a283a747ce2d14193a367168a0a9d1738e44d84e899c7226ba743ce3913593a1671c89aa9d0739144c74e3f9c7e25fa740ce3f12f9390672089709c6b39044b74e4992c2392471a89529cff39244a74e7d90ae1a2a73dc8570b5539e642b85449cef21540a04e7590a204a2739c24f0ce221a2738c72d12061cc2737c86b10461a1c3ce4e6d90b6021c1b780e49cd709f42194e698dae399e3a0872a9ccb17fc47385fc9cc70bb47034e618b4217f272fc86508b2097c15e4e5d8c02164c2f24e5b9c3e191431986609cb316242c588789a5334a47034e5781d2216a72acb3b167a394e344826110c9394658e8e15163d393e50a859b142d33de42d80e519ee03aa726c06d00d138c642e85e7052e00dc42c4cff853233fc1504e2b8a86022c4304e2d940e384c5044e3b944a289c71bc5a70b52218409f886a9c6728544558a169c5f29045218e3d82ca171442e4d9d9466386c51a4e4393b6035c4ee4e4b9c9627b44ed89dd1c86392c7238e3913da36744d089b11386392c4f789cb13a9390e4da88a3136d36764ee89db132e22644cc4e4b9c96367471c89b31c8e269472189951c7e261471e8e2f1c6638dc71d8e2d1c56336c66c89149c5738ac4914e2d9c5a24c271dce3b127538de71b89489c6738cc4ac4e2f9c5e25a271ece3d12ed367671c8e471c8a38fc72089c7139226d44db89b11342268c4cb8999132225fc4b88d9d1c6a38c44a88953129a25046cf893e9b3b25844ad895d01be3672725c9cb13b13926724893d1c1e24fa724ce31128136762b9885a9c73269c70c89a89c8f391472189929c8b39147238e391c6a38c44b1896512ba25444a9894d1282367449f4e479c8225ca722ce3f1301390e7218e411c7a25d2721ce3f130539064b58e1712d938fe4bc8e1112f538f67178e3912cd38be7198e2f12ad38ce71b8e33128d38de71d8e37127138ee71d8e3d19b2335c4894e3d9c56248271dce2d125d38e67178e3512a938be7198e2f128938ce71b8e33126d38de71b8e3919ae33544884e399c56247a71bce2d125938d67178e31128538be7198e2f126938ce7198e3519aa334c4874e359c562472719ce2d125538c671789331c6238cc6688ccf121538ce71589189c6338b44934e2f9c5e38c46698cd1121938c6715891a9c5f24a4716c855124938ae42889169c530024470800a9c4f002446f800a9c4b002446e800a9c47002446d800a9c43002446a800a9c3f002445f800a9c3b001444480069c37001444380069c33001444280069c2f001444180069c2b000444080029c27000443f80029c23000443e80029c1f000443d80029c1b215c42988749c17215442888729c13214c42b88709c0f214442a886e9c0b002c42780089c07002c42680089c03002c42580089bff002c42480089bfb210c0054dfb9066002a6fcc7ef001537de3f6800a9beb1d4c0054df38d42001a6f8c69f000d37be34e80069bdb1a6c0034deb8d32001a6f4c697000d379e34a80069bcb1a4c0034de38d22001a6f0c68f000d377e33280029bbb198c0014ddb8cbe002a6ecc5bd000d375e2dd80069bab16e40034dd38b6e001a6e8c5b5000d373e2d980069b9b16c40034dcb8aba001a6e4c55b000d371e2ac80069b8b155c0034dc38aaa001a6e0c553000d36fe2a880069b7b153c0034dbb8a9a001a6dcc54b000d36de29980029b6b14bc0034db38a5a001a6d8c52b000d36be29480069b5b149c0034dab8a1e000a6d4c50d0005369e28580029b4b14240014da38a0e000a6d0c5050005367e28180029b3b14040014d9b800e13fc0024d99800e13f40024d97800e13ec0024d95800e13e40024d93800e13dc0024d91800e13d40024d8f800613cc0004d8d800613c40004d8b800613bc0004d89800613b40004d87800613ac0004d85801213a40054d838012139c0054d8189c200226bfc4c3001135f626080089af712fc0044d79897a00226bbc479001135d623b80089ae711d40044d7188e600226b7c471001135b623780089ad70e040044d6986fe00226b3c37d001135961bd80089ac70de40044d6184ea00126afc2730009357613880049ab709bc0024d5984da00126abc26b0009355613480049aa7099c0024d5184ca00126a7c2370001353611a80009a9708cc0004d49846200226a3c22f0011351611680089a8708ac0044d418452002269fc227001134f611280089a7705540024d3982a6001269bc151000934d60a780049a6705340024d3182960012697c149000934b60a380049a5705140024d2982320002693c1170001349608a80009a47044c0004d218222000268fc10f0001347604d80049a3702640024d19812e001268bc0950009345604980049a2702440024d11811e0012687c08d0009343603380009a1701940004d0980c60002683c0610001341602e80049a07016c0024d0180b2001267fc057000933f602a800499f7014c0024cf980a2001267bc04f000933d60028023000d33ce0028021000d33c6002801f000d33be002801d000d33b6002801b000d33ae0028019000d33a600080170005339e00080150005339600080130005338e000801100053386000800f0005337e000800d0005) (ReplayFast.packedGroup 6 0x3fde402880310f13fd621888cd08513fce38086fd10f13fc6434824707da0f027f7c5371fdb2164068888b019939262598fd69c8719444318219043e218432c885a9c73218c1018f589c8f06f40dd8e069c8b16942fa4e4b85822192744c869071a10f41df4e8b87be21aa7d1c4691f4538b670785109c77216c72b889701dd3676197832b10ed38ce39789050e553fa67f48e331b3a38ec7498a231c5a3a2c7448e4b1c8a391c71c8a0313e228144da89cb1c8626d44f8898701722162721c98f1346390c4db89b513e627c44cb899901aa15b442d4e439362267c4d789c513aa390c4f44e899d1226fc4e589d29d17272c74589d513d6392c5024e339fb229327f4ca6114be3fa45278e3314a13fa67498a1f1d363a8c720cfd914953a4e7498e411c7e27ac7f48e8b13ad39065008e3f13ca276c4ee89ff13e6229c4f84e3f9fd2272c4e94feb9d0e26ea7f4ce871d122702743ce871fd23fac71f8e411fce39227f5ce2f13193fa67e9899c9fcf3f9c42d895d0a46256a7f3c95b1eee25727f2cb0f1c3e2c427f1cb491c3a2d2a7f0cb571f1a2d627eecfdd10b630541ba8c129fbb304c7998c149fbf3f7c7ee886918ea1f4c63b4fdf90ba31d42278c769fbb31d47be8c769e2f3c5c64f8f9f19393c5e78b88689d0732f47138cbe9fb733147148cc69d173a244e28e8b1fa6391c4d04e899d123f6c7178e829fb73f4c4cf4e2f930e217c4c48eeb10b13f665208fd9148238bc43185c714853f6642e8a4302d221b272acb3d1caa21ac1318b3a9faf07044304fd59dea3824351872a9fa7265c71589989fa32e245ce8b9f171e2e445c188d116f13f3e7068fcd9c32382a7e5c259051608e27e4c6d11f393f1e2d085fa9f8b03fc7054fc19c2a0a047e04fc38d723ef27e0c24104713efe62d840318b93ef635f8e0c9f77219c42f85351f5e1ff46e586ea9f7321a46f88de90eed3ede2d787510d193ed662d83f718b93ece2fc8dcf1b6a38326e4c8690ef223f43bd4dbf90b636fc6e485789f631b9c4334faf8c4e217a6e7c5f51b9e17e27d6c2d5059e382a7d5c8610392070403f8e0b03a6073443b4fa9958e2b2431e885e9f4f2f7c5f08f490e26219a73bc861038e07046968e769cc70ba47314fa583962182735c86d08b239aa6aac31d1aaa0c8a7d1c25f07b53e8642e8163088a05f26eac5e110b938f671e85c710c537366e68dd50bed3e7e40b885e9f3b201c3ab87fe9f3710e422188769f33218c0d8817509ae08540f84f97827607027cac3ed07de382a7c9c0a90156381a7c8c3a7074a381a7c7c86505820b0c4478f3310b53e3643686a7052221927c5c8670dda23f43774dbb90b615ec6dd85769f133abc14d4f878dd2219a7c2c48f071a12127c1c77510d13e0662d87b318b93dfe38787151c193df6220886c9ef721a41f7812507813de64368431119e10aa7bbc04d0a4a219275dcebb08553dd656381db15913dce6958e0a9deb1b7c77a4f719e5e1e9a7b7cca50972329a78bcc9d193e3c5c40688669edb16944354f6b8bfa238c2fd4f6990d611642174f2590d619ec79287b50f7221e27b3c2bf10c93cc63a48f309ecb29ec5474f6381da216a7b0c86b1ebf21b41cc84591ea13d7637888669eb71f947a94f5983e6218a7abc40910ed3d563d088ff0f493cc632d8f309ea721b421488d708593d46214886c9e9f32247118c8a9e9b22e40f94f4b90b608540774f4997be0ccc5f04f4798b631747a2c7bd0f7e38327a1c0ef10b53d0632986571cad3cfe42d889501d138ae0448e2b10b53cf65d98bc69e77307c7108c209e6f32a479b4f398cf63832787cf0f19653cde7878cb09e433c844334f358f5a1eac43c4f338e9e0dc44324f319072211a797c81f103621e2796c85d0bd217bc2f34f2b8ca6193c32e8f0b10c13ca63d1886a9e4f15f4471857e9e4b21ac3cf89090f453c8e2ca8e0c9e430c1c46283089e3f180c2fe4f1d8c06181c43c4f199c463c6278dcc5b07e2317278cc43707d2114423d4f17993a125464f4f158fd210a2789c6b511ce1aca788c70910f13c3e6568e25195d3c362d2879c9e17218c0da8efa9e1317d447985f69e0f394c4354f0590ba177c47985dc9e0719fc3554f01878223141e14eff958e07445644efd83ea218a767cecf10cd3bee0f888629df30f8446483e29def1b5c3a087349deb1b747044ef39c4a1312778c1fb10c53bbe1c2842e9ddb09fc13c8e069dd701c429b88669d970a1c7654ee983f622ec0fa4ee786620cb47054ee5865e12841904ee39c5220e43ee881f108d3b8631886110cc13b7e322864710f13b7635788ff0d653b6e3b187651c113b6630f88f71c121d8c3ff4ed790c6134c0dd817503e13b561c384849d9b1bfc7664ed38e761ce443c4ed185e60bd47034ecf9bd61bb4766c7031c193ade7598eb71d970a0c7034ec98bfe23c42fc4ec781e603d47054ec590c212ac04281c09d8719bc760c7af0eed3afe17882ef1c0d3af643081cb115a071a75dc3930ec221a275cc6b110c937ae43386e91bd61bb275bc8591d660d4c703823f05313ad617182e11c0d3ace42c835300da0322758c2e705ca381a733c6c91ccd3abe16282cb1c153ab66668cdc9ca339445944eab9ca22c9a754ce5116493a9e7288b229d4b39445904d9d9b3a28fa751cd9d14793a866ce8a3a9d3f)) (q (ReplayFast.packedGroup 6 0x38d2897cbdb17e544b65ee8bf0a2572f6c5f8512997662f22893cb8b174144965c68ba0a2472e345d151219d1e2dd2728caed1ca1447e5778e50a23b2b1456c511b95862b6288ccac515b5445e54b8aaca22b2a645574fe99fd22a22743cfe9150d3a4e7498e8713793a4e4dc89d09d5b32dc7564e91996a3ab274dccb719753a8e65a8cbaa227444c5384e41a22629ba7f4d1131fd229ca74fce9f14b1444e8898e411d463a6c7488e931441444e74f8a5ca2233a7c52d4ead99723ab2787ccab1e1d3c5e64d8f16a21f326478b5021992e4082886cc9520413d3e6398f4e9fbb31c47a74fe798de3f9a73fcc6d1cfd38d66088e349d03303c7404f3b981a3cec7ee8c189e773cec612510b97c644265e69107977244165d491039726402e5be8e559fc22d9a747cb391d1d3a5e59b8e969d332cd474c4fe396623a827f0cea51fc23f8c5978e55167d3f8e7f18b4c9fc33f845ad4e5195fe3942755cafd1d553aa657d8ea89fcb2bdc7534ea5a2023a947f28af520162c127f2cfe51625440656f90ff959643f655a90fb953e43e654690f794f23a365328e959fb2294a74ec9f71fa53f667ef8fd91d3a3a5450c89f51d193f667ec8a449fbf277c741c9b913993a164a68e849fb7252c7424ead9d5a3f6c7418cc29fb73f6c6654ead9d5a3f7c7418cc09fbf3f6c6644f4f9e9e321c7ef8c7c9e9f3d3c6484fe79fce32147ef8c7a9fcf3d3c6474e7f9cfe320c7ef8c789cff3d3c6464e359c6a3f7460e4e359e7630a2740ce811fba306a740cf3b184d38be7178fdd182d38be79d8c229d1f3a3c7178e55168d38be7f18b549d1f3f845b14e979d2e3a3c72a8b449d1f3f8c5a94e979fc22d8274cce991d2e39545a14e979fc62d4274ccfe116bd3a867508e991caa2d0274ccfe3169d3a867f08b5c9ca33944750900b16193a867f28b1a9d573aac750900b16153a867f28b189d533aa4750900b16113a867f28b169d4f3a9c750900b160d3a867f28b149d3f3a7c7508e91143a3a6274fcfd914913f4e7e98e9f1d2e3a3c50d4fd39fb2291a742ce851fa638bc7408e351cfe3f9a87ac59d10bd43ce01b8858a1e30e7c43583930eb621a2877cc7f2006320273ecc09180e39f46038355181139f639e88669e673ccc1ba885a9f6f216401a80cb01920a5c4488fac9cf738dc3cd82631cf63edc73e4d2990da20ec41e8863085a10cc0bb8d28a00f384c0b6813702353e9e5ef8be11f4e401a876ce150d461a0433350eb90c6058c71c4fc78c023f1a874c86b094e40027e5ce151f95439e709838b0242046a872ce11013e020403450e39c22021403450e19c2a09041c48238a1bf384403682dd00d13cc6709816b0272046a714ce291e61397672e885ca1bb21841e983d70381436e142827d051239a44324ff59fea21b286cc32311920c9267cc85b1a0233e40774d1b9a1e346c19050d7864e225c19050d58e5a23b439a4d5990d235646b083c0a1a7196c71487e70e9a211a79fcf3f1ec53c0678088689e273c4c43250d19c320272867c3db10d543363148860a197179c42e50c99c2a199a863c77710d143163cf886aa1871e9c43550c18f4221aa85fce25106942f63ce886aa1771e9443550b98d562192713ce2709c542de0668858a16b38642af50b38dde219a858c6eb10cd3b8e3a28ee2a15f385411c4e799c5639e2856c6ed10cd42ae70b8530a15338843aa4edd9dba2192853c6b510c942963598864a1471ab443250a18d5e219284fc3bf10d14276709811aa1370c0c4335099860a219a84bc30b10cd42567108382a1270c2443350919c3616fa847ce1100d142360638858a117034442c508981922162843c0cb10b142160678858a107383c01250819c3a09da83fc3c510d141f61de8868a0f70f04434507987ba21aa83bc3e510d541d61f1886aa0e70f8443550719c4611ea837c17f10b941b60be885ca0d7385c02f5069886221b2833c42b10d94196217886ca0c710b443650619c6e39ea82fc1c510c141760e38860a0b7070c43050598392218282bc43310d941563bc8868a0a71dec43450518bc62172827c5dd10b941362f2885ca097177c42e50498efa21a2823ce27108941161618864a08738a442350418ee621a281fc0e710b540f6072885aa07707dc431503983f2218a774cee910c540de2c0885aa06b15dc42d50338afe216a818c57910b5407e2bd885a9fd738a42724e3f87e60fe443b4e919d2238fc4fd89fd13e627c44e5885901f6216c4ed89e1139e3fac4da8567136d38fe71f89db203e21644e589cf1fd626d405389b6a05f05ec42e502d85160a3c7034fa390d612cc435813d1f4540ae53a860914ed40a61c88e06a04f38a426884e4a04b03ac42d4e618c0239826e7cec91b9e181470650238e161c4443c4fe79fce257a71fce3f13c93c5e78b8ca2a0433c5c650501f9c7e279a717ce2f13153f4e7e9899aa03b00cc682829aa037218404382211fad40665c782cd1721405e563862f15914056436843f20060e14218501397be1c145f050118532356414d500f8c1a069c706900d9c3a382a805cb031c862c02804cad515ae2b1c5648abb117a2aca803c70d10f1401639e827d0531400e23288650fc61174435500184be0f927ffc2a111160a727feced109093fee43084b300fe3f5a7fcc86103923f5c1f18d111f29) (ReplayFast.packedGroup 6 0x3e046258c4ea50719bc706528198b6494c62e527f90c60854051903aa4fb3a147ed8e9520563d9293dc44502c649e683388d920c549de8b5834f0e6549d6431820302c63bc2939c29b24e30b1c1648876a4df1a943a08736a4db14542898e2ca4d721b4222815b20c949a630b861b10c206dc933c2131de1499643290191739433647a90cca4c7186442f4fe98f661004435525d90d2201c930c66d1f053a1e7ed8e8724c2298c727925d1fd149867208fe89c9f483c527525f90da30ac8788c2c9fb728547ed8a15142e497c727885ea4bf049c42e4fdb90d243d450b50efa1de21b2742ce8521e63f6a92ece9f2225496e8158a50a4b321ac12f925788b2433a92ac03d004e420a929c7cd0f963832928c35b0689493e7998743064d46d68da8868a49b158c28d8e2ca49727cc07d89f0a46b48d485d524986960d12923c85b248b15842b18e08a48700a48414de99bde37a48585241804e00ec8414f7d9efa21a291fc25b215d48f60428ee0a47718042d085f6a47337442fb52379f2a3be28f3c07923cd48d66f390bca4671264918c487090948be2c2858310f147c66dc91f0a45b218c10181631df948ae300859f0bfd48a680190a0a44f12a4242522581023b82911c07723cd477e431821323bd48866de8dc72061487e3008e0ca43b180c2fc521b98aa44f48eb8c6318ca3c6c6248c4ea43319a486452099c6e12e43ca886b04c648226dccdc11b7240c2779c4911de5485e5e98be89d27272c7495215876641d28f7c20323de217a909cb6d170533f653a860f14ed346e85b90891a3633f4705521198b61f3462e4f2190ce01bc1988f20a41f29d40cc8a76a41b2f7c19f8be0a41730f46275209a3aa3a2a903ca750c1a29da902ca9d1549370e10d8efca40338dc3cd826324013dfe5ef8f7f17c1372e6e58dc3215937167ae8dc51f0d480e12e90cea40321ac24e83eb1d1547fe0d881b31c0d47f603d90d0a3f729d43058a76a3f3208c25b886aa3ab0fac8ea51f7958e18dc56451f5840a080443b51f38a42216a8f8cdbf215947be2cc885ca3db27cc4f881030212382a8f5ce3d10b947a65eb8beca3cf01ac84751e597da2ffa8f1cb2b1ce62cb28f0c8630436477e0b88efaa3bb116482b51db842a3c2a8ecc679214d36be8258daf2099475e89f8fe71e1e44347518f371d2147561f48876a3a736b46d99030a3a3085442d51cf8b82170c70451cd954a2aea8e5c5350de5472642d874b10b615042909034a38f218c77d88af2075471681b88eb203d470e4368163238321b421f8f78a37f218c1008211207542ce4338e0d1d9a14d4859501b90c212cc09e901a9f3f20647cf8866a37b1b143608878a37721a4222885d0b321f4c82951939dba464a739ce73049a219a7decfbd0c6e18ec8dd4fbd8c6618ec31e86371f7a21e28ddc6c31c1946e680184632171345e68c8d17210946de2228035053146d62cb87cd208146ce42c802f0212421a8d8d00320c541be42e906d115241ba8d7c85d202245e483651ada006116485c51ab82ea05dc73151a9821a042c43b51a78fc239128d2c5cb20cd468e0af8e06a34338ac0439034a0ab21a443c8f350f9e41528cfc66b0ce643228cec367014a0d128cdc7db0c0e17e28cccdbb203e36cc8c54f559eaa21aa8cbc5d70baa37227d9d0b92142378c7d9519587160e24703519390d604f42598fa3214a4284131846b219d464614d88c3053d463e2cb8e0ca31b414c6f68f82a30f1d648c350078362401a8c5c7af0f6238328c4c86120b2226c7d251878cda43b2814c38f2051461611f90aea30709748575181805a45d28bfc243215d45f609b909ca2f70e8c1d08e06a2f306440ca8e0aa2ef02d41b38344a2eb092c22582989f3f3e7c24a88689d771d5c75d843d10d145ce0158173210545c63ae875f1c1145be30b885ea2db1d7433f90c8a2d71cf41aa8866a2d31cf442c8445006a0a6a8b3cbed17de3d245e98bb5177d459621e886d070a39aa845c8592116224c8435163887a09f4832516190d612cc09d90cea2bf2164081806f216d457661d8c50a2b730ec6264e2f985e302c717515997ca2fda8abd10317a945565dd8bd4a2a72eec5e75151972a2eaa8a7cb6916fd3f8e5b48b849fcb3f947f1514d959a2b8287ccacd15cd440687b8ab69d4f2a8455b4ea595422af2746ce8d151d3f667ec8a6c9d43295453650ff9fb2299a882ca5514cd442e884910b17f14426883910917cd441e881910717a1440e88191051779440e80591031759402e72a900b172d39567f08e5517013f867f090ff1d423a945994fe19fc22daa87fd0ff1d4e440457c50ffa1fa43fc57150fda1f643f456750fba1ee43ec55c50f7a1ee43e455150f79d1a43dc5484e8d9d2a3a3453e4e959fb23a545344e4d9c2233947588e4c9fb33a747ec8a56a297338466f8e0f008e3bb40124ee19c2202a403681b300d1387e3228e1f1dc13f3e16a86bd0d8e0b3c7e7500f8c16068480751498ea215228a3c7eb0b5945164208718a28711b40d751418976105278bc4bb00e93a0e26f84129fbf137c0f04fd389ba077a749ce9313c23f4c7ef89f89d3b3a4c74e8e8313c53d3e7a78f169fbb3f7478b510f9e9e443a89fcfdd221d44f662c8c68a277315c634513998b2319a89bcc5718cd44d661a8c46a26730d462251319806))) (q (q (ReplayFast.packedGroup 6 0x4aba9d9c203040e47bc82652ab90da1fa43f092ab20ad49ee93d886ca763080c10391ef209546ee21e91baa2db1b6c8b65163a2c621b28b9c28722e53b0e76188689c9b337c726534387424d0a961c28307364b0a9d7c6bd1f5a1b1c877532998b631747da9328a5db103497653ad871e0b641218fcaa6674ccc43152a5a54a21b29d5c1b3016e0bb487153a987120ba412e8fc09aa721ac6a98d6107b9461e3679186a2cb459443653a79dd621440394ea1a2223a829d2c4db10d94e069c08860a19b433443053a39c6e16947d293a1842a218281fc8230ffd3d8e42d8f63114240fa9cfc869100e46329cecd6f10ed4e6e1cd839d1c0d4e661cc886aa72f21b47659395887a419a9c9cbff1d014e4629085f4a70f4e1c434538f8092420a9c6c44d1c4d4e2e42c802b210948fe8bd923ea713147c7d95387a316165c8635385a4e20a829c1c6050bf54e0610a8ebca44f06d4913537f872a0e5c703537d86d20d129bdc0b10166381a96ed2dd10b14de673e9132a6ef3e044355375a6ba4d8443b53739d2a3a347b2920f14c53d0e42d9025111e3d0a9b8cbe926df4af45fd8f3aa6db1f0c62e521f8c0a487a6b3c3431acd4dae6ec8e0ca6d333cc67891ed10b14d9e4089046a6cb2f5c8f2d1e51d014d8e78d8f4710d54d865c782d317214d7e33690c8a6bb2e441688b8ea6b72e3c4688b90a2b3456492f535990ca1d1c9abc52121414766432874123b14d5642d874720693e7e7cf885ea6a7216c10a9024a6a305740b08e06a69f475408081071f29357e6af8e0aa69b2184558901726972aec568526590d6116c83988c9261d3a7642c89cb1d393f467e89264a6931d1c42d53479eea3bfc43b51fd9d8e47f26abd0cf1aae41d29a2c6d50db238229a1c2e5047e09e491f534190b2028c06e908aa67f05dc66f828700564caa99ec02b05314cee07b80f91c7e3b1a99cc0bf01824044763500995ae40245588abaa66f217c40585351f5d4cd616d84ab1f094cce81c889f1df54cc68c590ba9ecf219472588c71ecd3c9e793885aa65f096416c917ea65b208c7ce532b9c0e3e4c841532987fa21da993c86109663e5a992c0b126313d5e62d8c5d1f7e3d5a991cac725422b22990c85d040641b27eacfd50e554c7e14e88c105354c7621e8f88a637068c0d28876a1eb43d42cd885ca633020c84752ed87e2102c4358e0b0f7a4bb298bc35110ed4076808901d1c154c5695d8c40a627118c8b1531190d6116c867530f90d6116c83a530d87fe1ecc435530b8ad615a47045309a07a227481f50c3a0061164435882321854c1e35190c90cfe1a0c86b530584fa2192981c323118e0c82980c1210246431a84cc867212e224c84c52ff826e3f5a97ed16b0e594bde97b8868a18321ac86188f121813cfe0208f3ea5f721a4403875725ed3bae7758858a5e7217422292f2a5f3494c70b8e0aa5ef431c4779048a5eb385c19c8e0aa5e700d481752f180623e2613e8f88a5df186c42f52ed9c2e383269acd351d154bae6ad8d5f1ffd4ba634290c8a5cf39a43a08fd58d4a3f52972c353236d4b8e42c803106a64212970c353259d35ce30d88629acf359c6b98876a5bf00c47054d55825e057c84e50f5824e43d443452d7a5ae33dc6aa8e0aa5bb029c2b3885aa5b72de45cd8b65229d4b6693181b710c14b5e42d80f300fa409296ad0891a2a421a90ec64d24394b4e16b80ad06c64922968ca7514ee06840d38e0aa59f092c21e8298a59b40bc698906ca597216c80f88e920654b2612282a0a58f148480f52c581ee03e443b52c385b209748c252c190ba10f443485990fa6412a86fc08521bd38be3e9827d20c53a767498e9d2496276a8ebc297119a0a7a90dc7470aca1caa877ce1b1c194a1694290ef24354a1643490ef18aa44f494291d6a26343bc8eb4fdda1de3f7273ece7d2261497e92f8e7d1c5d39fe8778e7e9e7739f479d51119fb644427f2d1e31fc93f867ed91e31d0a3f845c24e99a3c63a6287ecfdb1d0a43f45734e97a3c63a5a890d1e3224139067ed8e409d3f3f6c74f4fd99d0a3f6c7ec51139fb6444a881ce8523c63f6c8818bce9cab3f6c8f18e851ca944067ed8e85220143ee7ed8e8521f5441e74291e31fb6441a805ce851fb6478c8058baaa1ff3a147ed90fea57f3a147ed90fd15c13a367ed8e851d193a567ed8e851d293a767ed8e851d393a4e7ed8e851d2543de7ed8e8521ee2af288bce87222d44567439114a2af3f6c8f18e8522ad44fe877913e9e9f43bc7a7510fa1de443a7f3d0ef1fcd44d692f9134a267497c8994e819cfa3a0271ace7d180a38d295ed25f18614aee92f8c32a57312bc22b836b0446133c7f552b78276427295ac5610dbe1caa959c25d06394ac60b5816f1c0d4abe435813d20b14ab64319039114a3bc2955c38510d54aa671e885d02c621b2953c17502ee381a952d0651166415a951d00915362a92950c63b0c6e383294fc86b1c1a462c33d8f289caf216c1b790251cae020c0238e06a53b21741018163205d3c1e1318f069bab217486588ef1ba94a6e5c78fcf17214a660159190a52f219429087e121714a56721865320b94a4e19a833b10ed4a461658031053d3bae775885ea51f217c29a86391f5d4a36431815d1c714a2e3ab918b20a54a268b8925d1c114a1e4318171042640e2942cc6318ca) (ReplayFast.packedGroup 6 0x2e0c5bd87e10cf6147c35b5285a8d22f846538d991b2a21ac7a38c4917b22fb49c98e35226e4a14898936f18c62fa46298bd3262a2f2c61c867d28d94a0ea408ee1810a0b747705451a8aa48f43ff886b28ea51f4436827d0c36218c2699469289a4f4c6cc8d9528a24a0ca3b93351f622164775948909a6383ca438ce52901514691e87ff289a5154435886d0c36218c269886728a221a4760947b0f5e43d48dd940d10b1522e247907ea9130e3417782411f95521e7038f931d7e438aa3bcec128f643d4a068858a47b51d4a26945510d64f0436886dd10ce21b442f861b27ca218ca3e923d10ba111442c940d006a43d4a3b8ec0a90b34bc69d9188a47f092c150523d8dba21b4435947510be4f94a3e8e0f0c36218c36893c1289a4f4ca2a947b10b2219c9d6843d049609f470e8353247a3c848148e07254e458c91f92351c6e427408f8e0b1d5e520e01882a2a90340a49539066a8ff454c8ac547d90ca1f8433d86a50a3e3ae2a3dc8690f5e4bdaa3cc32511360c9aa3bc85d247a4a7442f812127ca383c99754759bc637c48604ec19d8221a2a39cac703aa2b22a38c1d915362b24552934aa8df218c10a80b5238d51b63d790c0a8d708540b182030146134c0fe54699bca37cc8605467842a028c93a5465a7a623ec43184db250d518e7cd8434a8c327cc4f885910b1e21e2a2fd45910b627749258e94a8bb111c83153459c124d14864545b9d3a51664da92dd136d515e5538abb27fd51566f08ded21814f4e96c93d310c54fae04393eaa8a74af45c354518c364cd496c8862a89f021418e4fb190ce3ec448290b0a89b218430b885ea89721b421e838d254951260b19447888a418a85dc8651f9e3c4a794cf29120242ea9dfc349277d43be19c870f21dd505642c80f5282951166819414a8872e3c7d68b90a883021ca1c543f9d522b44572543d971e4ebc5c8543b85b2381aa1cc31d11a60c7aa1bc121213d50d630585f6a86704ec8734f3ba2263cec7ed91e31d0a44245fe4ea9a2263aa2885d11322153f968898fe49d57444c755511fa226447a728d1131ca139568898e54a017444c80552ad90d2123c1c3907ea4c7498c956543184be3c4aa17c86710163e1aa16c8f70ffd50ae4338e0b1dce09148495429a64e06c4430519590d2381c0909194a84f12cc03f8320a1df43bc705519590d246547ca8f00a45311649145425a84a4a843159188a84b3834950862d2311508e16c913d84a242ba942cc4910d64ed46299285227a30f48988c391f02318aa10c86304263beaa0fc8650e8e3ecaa0ec48d1c4d506e43184d3250d5066783825d04b24a5c435541790b6021c9a9541590b200bc845541385be1b4c433524f9e66493c6898d5ea82304f41f34d13864e344c18e540f88c63d4a7e8cb891fa1503642e80352539502e8098bcaa40b2b54804901724094c369868fe91c1543c6878886ca70714649c15409a542217aa03c447087a3722a02c86d088a058c833528790c64a1c44f91dea7131a949c4540394ea184c53b51f7a3ee217aa00cb8f0d8e2e429ffcad315363a9a9fec447087a410297ccfe925f14dae6d7936b209947268e4865310b54fee352851f2171431643590bd120e4312976cc5b18ba1efc97650f5a1ea217a9fcc62110bd4fde8b591b6a5f34c3497c5283888e10f4222928310b94fd642e86050a263752696c861042a41746968fd6a4af21ac92b845927e734bc83b53f1817e030414c53efa34a3de2722c51b1c894fb6436844502c63de29f5c2151fad495e92b886aa7d3216c430807b042a3d2c68c905ca62321ac09e9310a7cf01ec7a14d3590d604d469a4e4b90ca41144478e4aa7cb187c3108e08a7c7164c315860121214c5e1ac9316a2272bcc9238af0a26b44d488993e114d5444e8898a82a7c329d453b88b714c54f7e5d393c117494bb662d92ed18b94f7682093db920e3e0a8d2d2a9234a218a9ecc5870b1a38329ebd23f1ea14f5621e8241053147761cc91dca7a7187442f53d1832e064c43b517b99ca3384435917b095204ec74553cf94fe40ac5288ea110ba29fc540920f14c644129e6cc490f32312a9e5c863015a080c7a64efd9c8608548f985f89e9b218c7a68efca793219c39e90aca08719543a288292085476e8ed8862a78f4b7477a872aa78b317c6278c3d27874dbc5f48beb20262f2c8a94f118e0e3c427bbc5231eee216a9e0c2df0da2219a9dfc34d10ed39163298e44a50721a4403918b25164bec2ca9282a77b1b5c3a1872aa233218c7ac88a12071447688e9119158e2b2455f8ab3117a2ac29ddc86910123e0a9dcc1b524fd4ede47c87fe9d333a6426d886c9d3320ec7ac526790c605c493352bb9b6636b481952739f3649ca7fccff910d539f673e92ba9c6b38d495d51339c6a44ca754cea91d3139067208a82a26b444c54252bba57644d29dad2bb18853a3e79d8be517f9442e92f91e31d0a3f6c8854e979d2e478c7478b76a55f3a5c5b952bd9d2e2dc279dcf3b25793a066008e80a47f400c4365247a48e082c42c524790ba192442f530ba616218c0578efd0436491a729cf5510ca21ac3d287a10fca394c15e53879b264e1a673cce7247d47f667991fca65f40b47039029265d4a2e9458868a5134a244345313a62621b2960c4452581355608e8d54a3f3209c430882323f2)) (q (ReplayFast.packedGroup 6 0x51c609a8e0a9c3b3d9470e947125a1540e4f989f12a0647b2a9cd1f10e3e36eaa9bc36f29f154d639c873f0e694c6e98d8e0aa2fb055c8be4f2f93e627c42c785911e5d54ce80b8ab29f9b316c62e8f47081a102c7e655319c3a4f62774c86326663ba40558e46a6134c2442d552f958e3ef4564552d958e2b24a5ec1d52979463e8c78dc8a29b3f949a3914ca53f366c6ca8d99253d481e5598ad127fe481c991552b958e2b2499181d903aa4032a94cac7159207640ea8eae9a1334248445527a76a314aa68c36304f65342a92cb6510ca2dec80c94ccaa4747ec94d4d63971e2e44a008d62aa431a0494b5207a40e3d9296dc8631f2638e29add4ab26b64b6aa8fc863015a38e2a8ecb832a0d546e5ef8be12a330cdc19e8876a96737c4a595517820a4d3aa8acae91d55544e38f91f09abf316c9868c5ca567129c7038ebf2565344e6898d051abd544653f94a6aa1f0574a1952c9858a4b22a86c2151de1542e7768ce6a9f30bc4a7c5509a01e29daa27c2f1289d339e75f8ce71c0d541e5cc94aaaa0b00d499055039c364f62a80ce5923154bf6a6592fd053153fe15782b31ffd53de56894f6a9fb44147b254fb97be2f84a5d833d066e4c6a840c2c5210153e6041831ca9ef2e0c5728ea916d9535ea6b8c5ca2a33d945534f379eca3a9a877cbdf17c248348775021a0423cdaa26d44d22a153d68a7943d22a153ce5b78b82a1df1c5487754f1a6de2db45f48b8329df2f4ca76cb9929562efaa75c5170bed53a653a8a7725a23864a5854e797a64dc2a72cae51d51538e7b28aa71575538601982cb0539537e0438d2ca9bb0964857538584f64e12a6dc2a1111a0a7aa6cc7691eb9535e205840d1c15535662d925318b9534e43286bd23b145ce02280a122e53cee79d8e06a29700ac8a554d185d60d3c0568344a613021c98454cfa2a653368a79150a9970d3c14c54c98cde1dfa942cac7250a2b2269ecefb1a7a3d629d0c86327a6185c9d08efaa227444c8838bcb20264562a63ce371e11531610a80b51df54fae9f58860a43319cc90c4dcf9cc2383428b8dcea98719ec35e90a2a98318cc43c50cb90ba18042c990caa96f298c87f94b6a97f147c71654bda50a382aa5dd20d1c1652e65ef833917c152de7b2925b1fa14bd65ef8be1241a4bd47bf528b90d2364c6cb859725154126434866f209152d625c84ab1f393e1e3368f86a967379c74254b18c16183470654af8cda45b2a56c4b909521ffa91ccac715a13d562d18f549baf38647064dcd9b9a3ebc6eb9238a21344244314f0f893648c2841c027210544260ff821120713f6e3db87bb10f13a164328eb911ca429a8f1c60b20d9358e35e8e0ca77f4efc43b82a11ac60d1292fd15922263d245da4f3b9d7e3f2a886d10d1e6d4dce22f9270a8b3121c24588769fa33f44a2c9372a7bf4f7c7e894591e75442e9ef94591fa2442a889d3df28b23f44889925f23c63a147ed910917ed49f67e8945924f945469ef91509fc33f44a2c91131fc143f6a2c8fd121f944a69ef91289e7b4f7c79e4fd9a8b23f62881d3df28b23f448899102a20351647e89100a1f751647e890faa20f4f7c7e894592226441a87fd45921fd4afea2c8fd1257d3a36a2c8fd11d193a56a2c8e949d2751647494f659fa23d9287bcfd128b243da88bcfd1222d3a1e7e88e87152e2aba8abd3df1fa2516488991569edf3dbc7874f379ede3cdaa55d3df175d52a67e88a94a94f3f4454954a5a7be2ec2a51c51d2171420e01c90829e5321ac2d087b11e514e169df9384a943048484e500b825a427284fd09f1af241ea72acfd127be516472a91512262402a929d30d1c32494aa4fc035211952767398ffea9373b9c4335499a61a41e2988c4b32621525e2908dbb1f6543e687c8ea8a927217401a9492a92b232c14b549390ba0484225902ea92334cc8c4548f90b61d1c963548d86da3faaa06c53d28a15226430813d231151de097811d213951b62258296a2632de49ad8b7a9edf3dbc898886b194a20b46534f6f9ede2182898cca5096a329a804cac120114a1631781d910c145f6090917c9fa34f4c54552a390c22acc55f92a2a7df43c49f74ec19a02382a88ac03305964c7a9e7c0331f113a7698a8c52a8a31a8c3528e08a8fb43cc14c50c19da63d7299ec3532679412643487af209151d6431821526f640eaa41c35329053a26434824b1d11468e0b391a2a47b48f442f544da29e51a68a68fe4a63b382c018931ca47b48f4a34944d27a651544358d991b2a186c431947527ca385433b90c921823e34436918b0f7a21a421e947d10d651d49f28677247a51546cc8d952182462c43490c91f1a385430d886328d2513441e871d1eba4a0c42c547d8ffe134c1c6906702ee05d442c948b1f623baca43548b90d2092ca45528390da10f41a992cf00564a0aa3ad4590c2e2acc30d8add247a51d4a2693d3151621aca3e9451107a1fdc4368c6b192621649438a631d3a444489a8a6b152a4f3c88a8a931556447455f8e5125462ba47558e971d823f444368e0f10c64eb413e843d25053b06431945510d621a4760947b21ea47bc42e816325e53f465d39475172251a45f0945510d62ed47d88f5d0c4a1c8438d871d16ca2b2454d8bf5257a2a948928abb1e7a2b445728ea916da3f445d88bc3225a4a145df8baf1732) (ReplayFast.packedGroup 6 0x579e259831eabcb38dc0c485faabc70a1443655e1806e42228efc86323fe477a9e8c4b109424f4280ac7e1202a21aaaefce73285d53f601994fcabbb21b47a888b120ad576e21e8cfeabb310f495255d790da10f4a4055d58eae40faa7ec2cb232152dea5b94fca5ff218410992feaba74a9c7a855d1871e4e5aae7c23b2279573614a9044ab9747fc999507390d641dc4569072a797218c26b93caab933c5c9b55517a1e60a6a9a7d34f2a2e03fc7ca55c7842a47fc77d531f888a4c7aae2c7471c654c960369324a1c30974870550590ba1114a824f1790d21664404918c9fcb3f9478b820ea1cb01b48724def8b322024829523f887a48fa6f2cde51bde428aae1c83f10c557066748ce31d7e12ac18e4f7d8fa63df2adfc2cd0d8e2192adec86d088e419aaddc1630b96218a8d2d1a520cd56e61d283a709064b6aa7eca6310ba293c81594fca7e74fcc86755b7a006512aadacf070d0e0c82ad9c30d17bd409642d80f906c240926b9c4d31ae6217aad8c75710d156be8098bb6ab5b514490c55aba1ee5392781c7411e053dce5f5936ea1331b444338249213134166828f72a79f11146758ced279d56a62cc93baab4f3b6c7048ef521d94c6e19e931aa4d7118c13e926aab4b21a421f9437a86e21a28fed1fd039e075c43b50c19fe64302ad1c45b24d54d9e3e89366aa7f4fe48b84f4585f60c048464fcb874a3f2a9c7c85906a64b52958d2b1271d481655292a315824812a4fc8590406527a6c2ce370b4a3f5a9ffc86b0fc24ffa6c1c86b1b06361469c8e0b082238647a24e5f9eee148472f50f7a8b644445359511154e43dca9f885eab4321ac12e839b2621567e4e59546ab3b31243c48c4a9d83115483150f9a1f643e282dcab3257d3f6e7ed8c5a9a5f216c4ee924b21fd4b46968902b10b934ee69d8d2f20b541be83792cd1d81566e9e9861b1c7142669e0832d213156669e9942122de2182abfc3231e6642e2695cd2b1a6e416aab2d56510d93fde7fb957ea6cf1cec9b3559790c204f47244daf9b5e3c8a8fcc7ff27a647e2acac8690cde51eaac9cf3d225556467179288ab0b10e41648ffe9b9321a42ca87b11b9141564349055101e5612974c75925d13c8e434918b20a64124791558fa4e23e6c150548d89625232ac6d01f1b765402987c86b027a4c3a6a8cd5d1aa1562e1fe83f710ed35466a89078ab134dbca778be8a65b1b349965587858e0a6aac2c86925ee1eb482a53dba7b64ff2ac1c1cd24e156063a394511c65399ea288e66aaff42fc43c5071833641c2984c85b009608849844fe798d63f9a9b6d36d18b53e0e9368e08a0ab21a482a87d110d241544088f82aafb129443b557b90d6129c92c5579a8d25492a80c7ab0f5a5402abbc4a52919511e0ad9446aaeb2a949a5d34b29c94f9e42d80f327cd55ce3e99056a613216c1b79308a8af515c62d557180860b2c7b350478fa2411aab7c363068955b61c69056aad72b447555567a8b6559a801d00310d9517e42c89cb28bd55a65ce94a4a4bf51a480b885ea207440c92f55679d425442a82d50510b955961c69396aac7028c9165405a1d606ec0de9404aac336447bf540590da3b2ca02534d954a4d32a8ec86516f64064a8e52ad87e24ab2aafcf8d24f55576430861710bd3ab6149838f20cd47ce8f99354a693028c9a44f6f9ede3ab2aadc4ab1d7e12128e4d2dd0146472287ed20d22b154ce43286870e964a5a87cd0f92a6643f2aacc5211b754c6e19c931a9d032fa47405557814a4df29e5c86302c64f2aaaad2af170d48e65f58e80a1cb06e487253199d7e4c6279dcf911e75472e38191caa6934b749a44d138552344a9a4d3490e653a469668e0aa5d319b497452358b4a48d2751cea31d214ffe43585a527fd45168a28716a81b216ca069354a89f12aca275207a40e48e29ecc9f327b227c2aa9cd6b10ed55467499104a2532e74a54508f8102423aaa0d541177d46a64f991a913e15006a8394ab2802453c9919468a6370cfc19b931aa7ff21ac4158687218938765ec8beca40f2acc43092071c3a4ffaa84d50914e93a6e62d92f918b952c653a94b114ed3a5e28b85f8a16b383476690b4a67f338c670933ea23f447c74b4e519ca23a5a890ce5122413dbe7b78e9a9d473dbc75154a5a94a44a2aa7d4a5178952a6a528bc29c833904a545135a26a52a2755caeb1d55529e54094a6aa9b12d4435882d09722182a43d1ff290d5206a40886ca7134e24432524f8e86493a9d0c61b274151ae0da946aa6234c444355449a89221b28eed1dd10d94fee9fd8864a7734ee4431554ba1e2136c83453879b2e4e1a821c7e720853bf61098efca3fb33c48fe4fe5a48e08328a5c0a12295508e11e94229df33be44354d55873a355273ad0f51ce9551eaa38fe4a98310142038ec69e7f216c07a8f3e9d53145c80f553193e627c4a9891ec9fb73f6c62e52bfa57e3f92a6bd4d718b5515e3db8c5c9a233f5c6889058a3cb2f648f2553faa7e515a87ed0fd1d513ea65638ac91f5253027b2cf651d49552675394e91ec93e2e39e83531f15471e4318215036a471aaa3ca9b257d53663b394d8aa8b485c7405543831a062c71d54ab973652aaa68c4d529a1524e42e820302ba524aaa0cb6d2a3954fea998ad0a5d74bac763553da7a6185c80d4d139a260c9aa9dceaf0545)))) (q (q (q (ReplayFast.packedGroup 6 0x4f2a687cd0f1a323e928e2d1c510b5410ea399530a01b51cc8069322a0d3400c8344ed5891e3b52a48c13129214236081806f2119469e1a9803522e9426e43384910686426a8dccedb23714b060e790d0a72b4e54436500b823e402a99dd33b07ea0fec96251eba8a21d0485c500f94ee29d45638ac9250a18ec80755ddabba47ac7a85115888a09f488a51799c1645e40179320a46b48d443551e19b76407c6d98e0ca407480c435516f9ce6092c434918b0eae431a81ec13520e936969ff9468a8032e0ca8394011721503e13e940ea7ff4a149ff53cb848a0a7a777c43d1ddd3da687887571ed1547e435845107d241caa37c6a31e0543a64358459073243a29bfd37f1c0e3afca6ec24129b93b562538ed4a02b21b40b190149b7f216c2908dbea3330214acb556d90da10f4ab653db9efa4f6a9ffd0172646218470b94731c1535d628b86051d91338e055802b19c53f1621e886c9a07340c6b08fc51ae9375e67e8dd725a143167238484aaef1334abb55538dae46e2a60d4c125894d360da885f15364d326bacd752aa53c0e78188649c4f08147134d819c1219fc9a2507b90d204841c5907a9a8335046bd8d8110ed3db6430954d094e3db48664e3b807e38ea861c373204d52867039029294143ce09281809c5b111401a90109def18247324e6f98921e1462554319e0e50c291bc86b070a48da9d8d0b11dd6422285bc859216e421401b93b09b53390c32990589b471d046d186a50dae36a4399886d050a1a1c6c58d870a3e1f8485c86b7059a39bc43487571dee111c222885d239e38b442c90f324ee0a7c73995a910bd3bde28f86a50e821a1c3f08da30dae36a4399886d050a3bdc73788690eae147c35287410d0e1f8435b90b91b461b5c6d487371076218c399886d050a136441181790b86418c42e8459218643149ff85ed10c246649e9946e9def545c1a788589cdf147c35287410d0e1f8485c8da30dae36a439b883b10c61ccc436828509b210f48b28e6f050a3bdc1a788589cdf39bc2d288612a3e170c42e93cb10b1547e3999517069e21626d4cda30d4a1a1c3a0916b1b5220f4436951f0eae21a421e851f0fc242e413e93ef2a2d547e35286870e82547c6d2903d0d4a547c6d2886d22de45ac13e82cd0b862174222829b006a216281ec7e12171558eaf4929aa2df1a1c3a087e10d6d547e436916b1b461a9434387410a3e1f8471690b90d6e43cc13e82cd2a2e46448eb8447088a39cc42e95a910bd36a63f08da910c6186c42f4da99b461a946d4886d21b645ac34387410a3e4fec71686b72a2e0b34879843d088e111414f885d0e82368c8b58d891b0e4b9c86d86871dee39ccad4885e9b5321b42e4886302f236246d18d8725ce135c6d493d32a3e21626d4cd871b16473c42e5517a1721adc71682cd2a2d56a6ad488689def135c35290f10eae3aec4348179087a4a9428f87e127f60abc7168859006e46426d1c6a50d0e1d0436b8d8b1b124b742b592451b46218c42d8ef70e3e21b46d488b309a645bc4308087042a217cab18869237243c481e87e1217136a69e986a525ba15ac6c48d8b248a368c6d48ef722d621b442d886310b2367c343874123c21f849fd86b704fa0b349608861234e410c721873b1bfa40ec43393b11e8540f681e9162a37323dc81f55638eae202481f5401aa0e500435e8b8e9e8748fc43452c18ad636246c592451b5221b442d88591b3e1a1c3a0808725823d0a821cef70e3e21b482195629def15ac431874110da3bdc26b8859069e0a146c48d8b248a216c6cf8da91b464b74352868723721f849fd937d1bf210f422392c110d221849d891a71c8646ac9314df98e821a1c4368ef7050a15ac43184d71bf236246c5924510b6021c7a14df990c2185c42f4ef78e8221b46c48d8b248a216c42c8d9f1b52368c2b586a50d0e3bdc41c8837107a558c430808725823d0c13e87e121713d0e6c48d8b248a216c2b58863042a21646d192dd0d4a383c3f093fb0d6e0b347a1903d10c63ffc9528d4b23fe40ec06080bf05354b0642f92c1248e4f4c93f503d857640f2ab1cd891b16491442d856b10c621646d48da30d4a1a1c3a088230dae1f8435b90b904fa46e48d385a50c96390c2fd95631bf221747888fc7243e3f0c6f88f250f524594ad851b99b12362c2b5886310b2367c6d48da302e246e4985906310be491c9604f118a763c4437d503d856e40f2affd36f1e922fa2afed3d3266557ee43191ff250d57e696e863f1de157de436839d1ea157d6110804b031d490e0249242aafb1264abe4fd190d6097c8b054b7a8b652da93ed27d1fa22172af9c25f2bcd526e6788ceb27821b44a4d9302a3ab115c8ea53c9a79239cc14c55f190ce36446cb8ecd0d9a42c2af7cd991b2e492c9ec885aa8fb09f4a3e51d19eee14848e8903c9f0b35cc7c24e419c8229d489a8e9f14a2293c45a8a76abdb217430481aaa56321ac25a882ea1ef217422787d4a18343044334daf9b5e2172ac7c27d2b1d43e687c885eab8f571c4314e8d9d1a43da671cce3256156ae74695aa9bdf37bc43455a3ab4621b2ac2c27d2b09511ea23886caae355c44324ead9d5a21b29a4c0ad2691530ea618864a1cb0b9c87251e785e206f405491e6a4d749ac4364fcb85de3f2a9abd35710c957ae6778ceb25a157a667a8cf125a1) (ReplayFast.packedGroup 6 0x52a689494a922622e0ab39cce31c0d33de42d808719ed3bce6ce84a11de54e9e21e93a69cdb216c0238e6ca4bf0b1492f5671a0064a927f2d2710539350e03f84a103ae4172779c1d3080e3bca68acd151a863f92b37c4a106514e9e162824705394a6694c82ad267d3f967f293a6acdb491c3218f58acd7390c3278efaa4ab05dc92a5335836a4cd2aecc38508b209f4aec566984fa21ac22c8385087a4a94431861b10bd599e0bb9486a08b2194163835f20894f86434859910261f449ee4e89a1ea1664434848f1d1138ee42d80f51c7552663c49498a94f4edc9e9901aa9b7091ca6d545ba8b65444a5393e12209599631d81dcacc72a6c42f943f29ca405c5598f36acc34a84319863d0d7221e2a64ce0d23165322b2fd5111c9e3a4ab2ecf371c9e3a9a698c86b08b241caa82d5051a624bca8f7d24723de3ebaa91d5232999596e43388152161596602585f4aa6f129c12f9536a947361c43294512945595e811921eacab4dfc95156539dd63ebab28d1051e6d58ae1b9962a9abb35748eb4d098fc21a1c35b534b96ca44a4a54929b170657a4a398b6d22a24d2a686cd0d1a113a4e7499511294e4f84aa85123ac8629aca53962514a25542ab3c85d149e40acab356239d4245448158a50a22f445cb114e519d4a4dfc88e92a31ca13f66b218fd8a9532e7ca54554f973e553aa52cb9f29494abe9579122ac9f4abc5c452bda57a448ab26d2bd17113aae5698eaaa9cb2b4ca724e419c822aa287cce4115553a1e7208e86a26b44d4554537fa26a2aaa752d1351d0d49f693e8ea49d4f49f47534ea1a4fa2a9aa2dd45b1d414446a2d91109d273a4c750503d888e400c82b5345a68a3822a19c4d7235655ba8bcc15922f14f6e9ed8868a6a34d44a19508f99be423aabdd57b10d9435e6c790d69a7721844358d3b20793606a288d809ddb3bb49bf4e8d9d1a43e2a09c6d728254b4e14692d2a70321840439380aaaf09ecaab4df99bf221b28cec2d72339526e36b949aa9bb09e4a6e4ed585b63b52931c34f24c5503ea07886ca187087486155f9a7a657e2671c27f19c53db62558f6ca64b0b7499250e782ae439a841c0b3050e05dc84150379c8638ac070903699df094c67752e98d964ba2b1acd932c6959165b29644aa7729acaf59510ac474474b1153bba1ea4eea748d2d51a023a44a9d56278406589ab25c2872c930a0c8ff4e51aa2a3942b23d029272d588eb118e50ac8b591489a945b222159167438a9b155244748908add0c36217ab21ce93222140364308ab1202e5802a01c0f300de034aaf5d2852bd6500c806525f848e3ffa6fec2d91bf953eea7d819d033e546a6a9cd531aa20a5a873c13921cd43ee87d925ea087235c8fb9028a0b71f849c1525fa4be416a8fbc24b267941a643490690f5242f483fc3f120fd528630d885ea347468ca50519d869646726adc2531ab60c7a96bc86110b6021c10a94df25ad4f9e42d80a3042a4f9a700ce011e693cfe42d80a31e7d3a4642e8245088a3a42825c037006a412a930c869102a4982a17ceeb00da50bc42f52bfa8d24afc8fb90429b5b36b485c50cda19a21829adca7514ee57ac30694d4aa3b54749ad9506a66b35cc99a5331a66221aaae9c86d09a6574a8a7cd7307321212a55d507295644c48a75557869e555a9c6c35904124e327f5c37708ce3faab20c86d02ee3d7ab1fcf070d024c42abdd02923814e6671b85a5273255eab1ec86b026a0fbc7455433a3fe50cc703563b90d64e6c92c52d389ae4b4ab1cd2470c8640eab1bcea309b63dbab1acd9b281158ce8788385218d58c630b885ea11f47fc847562f87a23f5ab16cb7b10ca40648934f9790c212a47cb562b84463faab14c0f5008203c291ac8252469504ea0986d1064a0cc4433562782c63d32b12ca6320565832b11d2052a2937666ec8dd30bf5588673994caac3f3df4735561d876a0edca654da19b4236ac828561b88a2115c43b4f7b90d20e147bd56198e8e4ad2a5bd4b71d4d5246a488860ac2f09646a794789e8755347a14f7190d63cd47b8545da8ba21b2b0ac8650d0e1f849fd561395662aea892c2db1c0e391c9925123a24644948988b86a58f4b1c42d50d790ca1d1c3409451217157061b7808704b2570289ec251227a356c86b5105a8b64412b08c23f25c9583e436844520c9481e90394e4a69b218c56e934d29c95486a908864ac1b29aca88560b98b63e041d48868a9bf537c430560990b200d41a9938f203942be14190ae9e3f193478f4dc78062475a8ced5e323394206143933ca763219c7ae873d276133be67a8cef210136f66de8dc71e4d581e108821710ed4f769ee8868a4c321a43ac9260ac0b400ca24530fa61e21ac8398e8b1c6e5812837d08725aa41bab02d00308b24e44432560390ce1b247ae53458cea19ac9a250cd8ca615048665601957e2b52985c7c10f8e21e2ad8c64d0cb621e29f1c59f27c53c9687890669baf500c6eb4df1a87a541a7e1c0a91f263b2c11f91b69e233e3413e9296a4c70d4c433916b0da21cc2a23d44710d9526e03f949aa88f118c13e94469bf309f4a24537d90c212ac9f54e019c02160ca80558dab1a216a840cee7048a42027a1c82527d53aa642d918b2a023aa26fec2592309451e8a38546a14f39cc14f4dad9b5a429a7d2c86d08b20a347a853cb858a)) (q (ReplayFast.packedGroup 6 0x5ad6906943caa7739647064e4f9c9e516aac1c1d32b05595655996552a765802a0dc863036a506ab59c2d1052d387e6af810726513e0e9228f829b6b43bc8f44db19b6236d284dc86704960d4c84d5661acc21aec9504e059c0a48bc70f4e4f9c9e5832b58cbd32d1a53b27ecce931c9e3f628d8d10d1d454c6661e9318a2732d9495e53dfa20e2fac9ef4e8f97d23a3a8add15b18c14ed69da9138a1af4ed462a5315a62a44e298cd31518a956d65ec8beea25f2f5c897511b97ae2fba752cea522354476752911c9d0f3a1c88e513f992644fa887cc93221d4436649910ca6074c0cada5499aa9a526266fccdf263145e68bc885ca7b710f49ed502788ae409ab56d6ad10d133e667c885e9e33117c78c4e7f9cfe217aa3ad47510c15316a6288629a2b02f468a54a39b12528a6c6cd8d21ad5a9626496a4a7d30b849f45255851e49526a1cd4310c158ae258962aa4f349e443655d9abb221b293ecea124f937f613c8dfc99c7337c6714e3d9c7a46c2750d45b1d4148961719224a3a327745278e9310ba272ca2f91d0aa233c1c7454fd99fb25442b57cf3d225937c66f88bbeaaf7112cabd544d87fe1f2c7f4944cad5b19bc3e59040a14b21943a590a4a3d747ac43251a9a3520fd48f6509b9d5e49c4037909a9efb3df4832504f806e0a62ab1ccfd2ac536d66da904eab9357248dd56ab9bce3c4ab54c24b21013ae643290a312063ae28bec1b122f95a9e230967aad4b10ec24983571c4d5a8e037833123f9409e25690269dab391c76a524985ae578c92451a9a3da0fec8d45683ab562db2addc3850966095c1f695baacf35a347e6536da6da59e472c9682ad432d949095131a26251a2a67d35d299d5a7ea8d9158a29b4d749b0914caaeb2a6caba518fa3da3a52824c869102a41248c5918ead3b08fc79d5583ab063abab4dcbdf17c252e4a34870f27fd459e9b6967910f150065598b7910ca2f2c6a38f3716da50045c1954f17ae459ab49d6932a8d55fe7628eecab6b2194ada957ea42b0eb490a5699839a4162b4bd1ff20355a5655d8ea12bd24542a8ecb6f17065472b49d68b19ea540ab48c86b04ae0fb483c568f959258d45634cf599ea33cca21568d9b22364c6b1568b9b32366c6b14ceb99d633b4a21568996ca36b2b43c06f23f95a16a3495031d4d5a0e62d8c5d26da4a043e4922ea11b423442c4f0d98ba50fcb3fc7cb27fd57a6af49530a57f272c88288591e6e4afaaf6d50321fe351a847c03506a6092c8d388cb28d9450e24d8484aceb21745278cfd2ce933e631b85931f5d3d967b29662aad752ac5df565f94d6597a83ec49120f9351e5598d46a41f590cb2a8eab241e21745278ea12ad5471e43488150cda4bda755d1511d553c66265948c9f8b541caa753e985024612a26d29b28994746a548ea115753aae5598abb1bda3aaaa54d43f2bd6598a73fcab31cfe21826d6cb6d1b594d2e559886116ca514c9a594a919fa598c5b64d47a2a2351a956d1511ec936b6b2794a8a6cb2f2c9b24e7f9536473473f506990da4e6cad1556b95662aec430956b1d5657ac6f6ca9b1e6d39feb3195eb287d40868108c6b1cfd599e43583ef070e04d42548e8aa8eb06d469655639d4e51a45b294cd2ac63952b09c85f1536185c5529612a42f5334a399285288551369ff944ca6df4dbc5e59216a8c740648944d479576598a6b4d4cd0e2a50f2a7cc4a3092e21daabdc24b054533864368ce519c2057cabd55e790d6116c91b564d96da5932b2ccf772cb1528613e8dfd254d430e4308eaf1a8649c27c2c2db1f094dee4348759218d3e5e7ca8e0b04ae41ca6efc715260d363e0de92a6a0ff51a4af595469fc72dbc7f156819ae65a0483f8d8f10c606d41098171266621626c7c61b10bd5a06430861710bd4bbe0b88862a0ff41fc9778862a0ff21943f08d8d20fe216c29090d6a0ff41fc4308215036a5a042548d8f1bbe0e646b988651c2a3e5c41193eb2702021c99383d907ae4dec86194a11e661d1c9a995e729f235a46a38d7f254e3b2ca3154a19c2a4dec0438215036a21943f086811ae6548485c94a11eee51d478588591e9602f4b334f97a0fe218410a81b52d0212a46c78ddf073221943f087630d0235cc70a80871b0a3f5c82e8f970f520f649bd8ded20d236b4a0492ad20fe5a0443084a9042a06d46c78865010e417470a8f9726f6377c1cc8d851fae0f6483495210d021f8485c8f771e96351c8e88d651e2634b49f48fad0ec61ea46f68dad281243747398d730cda21a47e290c328b2121ca508f1903ba471c67c914303c54ab643392ad10d21dbc3b682db294251d47859247254e3ebc775908ea287450caf650698ec635cc70a8f330e820c74a1c94f908fe219c9539068a0ff185c42f4fc590d23f1483f52ad9ce63f143b892aca0d339cc340866d10d23f148344d8f90ca362c6c68d8f2b4d5a06b40967f10ca1a043b187e11e1a21840da937d1c6e1fc485e4f0d904a3c32b40d4a110c559fe43287e11b1a216c29090d6acfb123c862543b85ba50ea6e1c8630146370aa84cea71e6e4da4a844ef190c63bc4459903aacf712c4861547590c651d40ba9118ab77116ca084e3d9c7a56ec42e567998b61f2462e4d639ac640644325677a8b65894528544184be12cc1b79440aceb554479b512394c6448a898cdd71e6d) (ReplayFast.packedGroup 6 0x4c5489f8f6f221a553c98c937117a65cdea76935d26c25a2c9a39548ae672f4cb995735a6e25cb2b99d3712e6338d4b965541903e38a2aa4d51d29da5524a344ea396f22edc43394e52d125c048999137227e3a8c886954f1d3a5514a8e94692d1e51cc94d9540a3634ed48d8572fa9723692b94cbb52a3a2f4cada93931cfa5ca4b96d527227644fc751972ba21a553c7f39377241537c65bc945324265a24a529379226e44fc751910d2a9e3a746f89392ae4b5c9488656b5a2b22f7c5f094b92d695ca65da951d17a655828d8d13f2a9e46c2b5ac7150e1e5ad2b6cca9b2db2217a8adcc5f26ee456ab93d12916ca514aae6c86506de54dc12f95cd2a155c9674e954eae075a24b8196daaa3354647d8547fa41651fab6cd3712db25b4a9bbd37718713a1e7439111a22243e2b91d65f21f137c68f4911b17be2f849068bd30e2a37c2b90d29b2b115c7e9569662ae3b2f2c7a49719203244aaab0cbb52ac15256125844b292a45d2b88d71110cd5c6e54d911cac2b21943a096149cdb0854736571996f240245b29212a7772de4a7993baab07218475781312b064162b7dcab31f8a5bec9dd5563a42e57acab15717a01244ac909935d26c24d1ca1f5715a6ba4d8467a8ceb1f5559866ca9660a63b18e47fb4e4f9fc655aaa6ec39505de5372a05d6f529d944b6896940b294935a65bc8865176a219c740923917be48346b49152ada72f2c9b88f7317be2f84a5c91530e1e4ffcb6b4eed837606f47765561aac2365cb69551d96f25472a6dc5211dfa36142fd54fda9fa54a4a6d952caac32ed443393712ac25b4e5bc96d310c939867e388e31cc143f697690fd22b55ad69ff96b49c0b3f74905963728ff317c81055c990ba21a482b95dd2ae65722a26cadd1a8e2f2c4318b792802484c9c990091c6a3a7489d944d26e22f4ca76956b221733d4b458da49ac72b7443191531d1e482c7f38fdd2c6e408462f915b24223a6c6b19285221551369058fe71fba58dc8108c5f22b65134a3f557788ce085cabb4f3190ca4554a928fa314c6551a9ddcb6529553a165b28f649bc33d2489654b3a9663ee48638de11d09439e87393bb1e6155065b295409c070bbc8704fe1ae024e4a746ce8d21f62dbc7f04dff9bfe380c7025111a222393cb3b565fa246590cb2f4f4f98ca3d3a7f3cc651fcd443e631910eaa9f318c7f3512f987e313a8aecc3d22b9593e5b7964ea27f31ac89f4fdd98d63f72ab4d569225d5296a52912e9e7b3cf4897512baad244aa804d4a5225544b6a52912ca2a3454480454aba956553a7b2d4ab1781541ea838bc0abc3578442c4f6783063d9ab11d6231ec940be817885ca41f3f6490756e3adc64c72816d02d10d55226a448860abef57dc4365655acaa2182b2ed65d296d337e6728cdeaa1f06c4a8756239fb2588a88fd11f2271445ea8a911722715c4e9ad8f3728993e1e43388151f0d5c46336965aae1f200440e87feaac72de4ab18864adf75becaa3570d8fe6188430f93e50cda360290bcb792a8e485cb6b5563aac65b5ab85d2851abd4f269e490b0ae131a8ca5757078366499a8c0d18126a1595e30186072cad513662d8c5d242251327eccfd92ced579ea3992f4ad2f5684b4b4ced99e233b443581332bcd46669cd960ea00f2184109886b027a12cc436845b087a0e1490a92a5200e0a1c76591ff23315c16436845b02e20e147fa5697ad2e2182b81d473287d40be21f83bb205d39b6736885aae032f2c7a491e8adff51a454d9650adfb4bd48f4562b88be58aab7dccf52d16375ab7ccceb2d1a5352b5ccceb2d714d4e42d821526a55bde8948dad19ea5a2ca748d469d433a8455d56f59a8e484ab79d4cd2bfd40b6259828f205a04ecb1d56f198b6357c1e38d10addf316c6af83c9284d56be9b895af2bfd52261099488a4fb51a480795469ecb3d94815900f14a249f2b76c489092e453aaa2cbcb1e925512b75cf8110d15ba6ae19392a28712248a15377a6ee30daaffd1552bfd570e7a48e1c9eab21ac3d88f54adc30d74b7052efa74a20eca0792ef10d94e969d295c2adcf2f4c67594ecadcb174c7644e6d816639b281fc6cd207d447689a911c9b6b36d49c956e3887a09f412382c5054137d66fa8878adc30d1c1a256df8a723c9a722ce451db55b76b289468a9d71834a75565194c65942b6cd20d2db1552667a9548adb72de4432951528a65a24894943f2d1e4a6ab28c85d149e40acb28551daa3a2efa8a3d1471cf1440e3f085a51e115ad65e58b7910ca4564b5a9102a4771f8491d502786ca409aafbc1752bed5b66a5c92d0a86b1684a1a50d7987e435ab6bcb651ca9525e432949710b55b56a908c4aa6ef3c6c9bb56d3a6e23dcc90694f522a55b462d287e10a42194c7845353810e3d5c1b0935319ee03f4a6b5677a22259da6a1d43d1a864dd2b67d0f925455b3607c885aa0634db481856cba48a4d52b64c86700de0cc4849562f879e58bab63c6e321d9520e1659482ad8b4f4c30b9596ad874434b1b5131a7fe44c2b60d39317a6446aa10c863036250829ded24527795afe435813308023be27b3c865032606440c3818521863d9ab41d6831705506e30d886d2836185c4304e278916389a760c86d08723b02b5ed15726e15aee6eb960ca4fb49f4a1f56b9a99a4552b5bc7f90fea1d7c3ae92450e55))) (q (q (ReplayFast.packedGroup 6 0x5742af5d1af1dc2508267ec9db2aa2272c42d92bf19fa57acaf49468a84321b40b8846322c6338c814517d872245f2b42cbcb1d264734a1f8dad24265c049c98d4326e22f4ca76956b19ea5a128d7c61710c13f868948fe0ad2b276c749969510b557a64ed885b1e6e57a4b2e5771a836202436b886d28ca5752a7bce81221d350e436972b2632312478d93b4ad8f5144368977321aa1d8cb635361a6c238646a1513198b6317420587bd2261375e5bc9453149e3a7c42e88651e922f2c436959326f25aecb809393221e316c62e87bd081a102c3df8dd725365834a7b56bb949e3a7c42e9689225250fc67a968b2d764732bb6c86d0146186c10d976d10ba49d410181712ee206c40d98353088a00d47659403235d5dc630b8860aedb5db4bb894212c2a5daca0d86d72c92519443656498c4246e2a10d76b2ee25db4a0d886d02e25084aa990f10eae4c4c4345421a8ca21b2bb5c61710c15dc630d941b2ee25dac404976d0c2e2184a109649186e21b45b2919d17ea4bfc54d80872d4e2acc3ab85991f023d245e58bb70146086c0b88add2a7a3124acc84c927a649a493a8201149e3a7c89a8d2d149e3a7c89a88650c3e1884a288bf50fc22de47a48bcb0e8e52cca90929727ca473c9228f0724da1cac99193c12ace58047729117239a54549ba9593287e5d6a696c9dd1d2634b2a10d46510d95926436917316ca506c30b8861233a2fd497f861b15363b845598f4917965dc45db80a3043605c456e90292c9254f45278c491d3e44d4a1084db272e21b430d817101465db430b88611dc245cc814942109b6092c21e8353233a4bfc43287e10c3e5dc43a385211b1a4914a51539793ba3a4c9029117239a564cb819701272638d4b95937117a6517cbb25421a8424e5a8cec4d723394bfe30b8861010e21b4b5380a3043605c430d846300960dbc07892ff06a609f46e184c9083a4b2476381312bea34ac0cd84a12589370e436827d02e2452c10d80a30096021c1b780f101ee5a9c6e191df1d8208146ce9616a5ff086c051804b0c2e2184043836f01e203e407b886d08c63b84b538171229609f46fe967323fe4a9497f84a11f355dae43688692ed63b8499288d72d5240a2992c86d264a21a40b89312a6c34d849ba8ef328855dae30b8860a64b21a443693251dc25dac46b96a920515dae436861b264a2a6cb5388692eda5dc4051821b2ed6135c26d91732a7a3124b248a4f0c2e2acc88e4d2da40a445c8e68f21ab265c0cba0511d90ca3a7c88e8b6510d221b45fa8b792d4a30e47a48bcb28362edc30d8add1e423a7c89a945b24093c86a8a911f1e422de45db861b15ba514cb44912926ba4d849a3943f28b64732790d5932e024de49c9910f2e56316c62e937108161efc3de840d17a64ffc94d94ed242650fca2d91cca9474f4c31093e528a2473c7ea94a326b249349e08f07006e3c8485782971c0e402c7d65649a4ea59248d3576b90da3b8443480a302e250849cb53258c2e2182ba6d4ed2e995c968f49724aedb54f443554f7a39a53dcb755771814621b40b8977109a213249e9861724d25db4025820110c2028c10d836f010e03c407c80c1017e09f49e592731d8e1284a6f576da8365db4368886d2ee2136c310977710da21949e993252ed65db4368886d2ee2136c310861f28a2185c430808727a6135c051821b230e52d49f2977325fe34b4bb78e3b1dcd5dae434976b22e640a2bb5c61b15ba5dac5278e9f10da05c4051941b2eda5dc426d9269153644d4ab386172546445ca8a8ab3239a4f4c9928f4917962de4432820110c2188426484d109ae217430f902b22e610f41258b6528a65c5c9f886d11016185c74f9135254654545bc94532a7a31244308865010e18849e98bf510da04dc97f8f43296a1ffc61c876326f25dcca2f93532ee94fc67038ecb1c2a41949f897732a855ddeb0a91b8aeeb5004b925773a48a5602bb8c86d02e2028c30d9598aedf1f84707851f28764c0abb6d53d10d55a5e430969710d55dae051886d02e2080c93457698c4246e2ba5cbd32e955d567409754aecf37849bc94ed2dd2443abb1cb792a3a53ccae18de12ec53816aa78e04a7c71ec49f1576596f252a490996c29d57449c95e8cf52d16375c7554fc1a0523f02bb1d3792e495d869b891b0aebf368c366880b2e1a5752baec38d2729466622c9198aeb7514c90996eaaaf34ffcabc5759a39e3daababd0f125495d56899910f9d3a4c5488756eb9e922f2c7e29701272638d4a7696eaaea72de4aaa9718ae77393cb9d5751a7763f827b7d4ed27262f4c7b75733a3d2484c9c994ed2e655d3e9b8972aae9b4e4c5e9937126324ed2ba0d3792e815c9689b9724ae974dc474091b0ae93539cb955747a7265cc2ba2d39323634c648d85743a3fe402aba0d1372e025c9689f93932e4a58dab75cbd326e25cb49d2972aad875474a768cf52d1644c29dad3b5221f553c88796c2a3635cb48d88c491e365baaab1cb652ac55cfe559886120fe485c742573d9d1e5cb2b9dd1e927265ceaac4d3932b115ceea73972cab135624b96554597a6570caa28f6fa6e238d4b95573795362acc8e68b7910c2217c90392132e6d5caea93913b227e5cac7b7514da9da4534a8e5703aa2a5c0ab9ccb7928a62a6c55991cd10c23d2442f8bcb2dee481cb8092132726) (ReplayFast.packedGroup 6 0x49a49f294892de23bd420e8f211aa62edca5e91ef0d461b9439a56bfaeda216c4368e9510d659d409e8dc709663b849ad886513b6185c30d8add149e33b4b1d941b2d7e1a8c35293e4ad7f21b49888f0710ca1d1cb21971b1d264dfc9519515223e56848038c3717ea5864b5f8e9315662a6c8e656bfad7e2edc3688e330e6a158c371917121924f92b5fc86d10d6116c259813d1aae49946258f212d7e59fc62e563bacea51944365243815649a26e3d41b0dae33b440486171d2a21acb3a813d04265db442d886d02e2186c6e388650a42490c259963b21e20e741cd91f91f264f4c30f86212b32499c68892e728a21344213841d0ac649146c0867f1ce642947ff8fad05a20b4c0e991f4ac773a54b3a886d0426185c9e9963aa48759d4a32886c9b8f3a54435967510da338c6e38ee12735371e74a8fa32ce956bead7972a99db3a54435886910da0e1430b9675027a084c22d976d10b605c4ad084b32cd233b443287470a420d4c1258eef1f1a0a1c8c991ff1ff63fe47d68dc6ac7721ac988831b2b2d40b643584b3027a05c4816963b0156490ab5fcf491796564c5bc8b652a2a514c432886d10d6116c625943f1e42484c62e92112dd65afc94d535b99c658eab83c0a92e0d59d630b88609ddf3bbc436565f8802316a752c9db2c863a9489092bd149e3a4c61b91cd287e36b4b57937913b6597c8e6943f186e21a442d886d149e59d4a348e4f2b864e4cb96910f2bfe48449ad95311ca959d64ed8a4f2aa259d4af45741979621b4ac98dad2e813a5643681710c363a5426b80ad2b313a5643681711d2a080c8d780ab24d146be54d886d235e57ac43497711dc23a54b0892bb28365db442d917d0c2e511c432976b176e3e0461b8bf513b6590cb8d8ab30c362b7489a916f2eda276cb21913510da186c8d78e95245a4aeca0d885b22fa57ac43487570c2e5dc4a2388652ed62edc3a380351f02202461b8bf506a65c6c559821302e22b7493a92dd1f8604dc81992e51c5a39cc9c3947b27b24ffcb009515223e3c848e689cb1fb145be5288e9325464734a8a911f1e4158460d891ff1d965842819ce1310ca21a43ab88091f1a109c9e3909d1b16146c08e8edd297e176c94595a91f9e39cc8eb522d86a6084c943922d03623f0a95dc86d1d2a080c0b88c49257602ac93452bbaeda216c4368171235e185caf588691d2a511c43282130a424b0c09e8747088a00d4770875710120d4c30d90692736381c8ff8f8d28ee427499392751ff63b7487a8e2b25ba3ee47d692bb206650948eb916f1ce609146e090e722f217647d7544790da111401a82031dc20d4c109817104fa4454671944724d64f2c972931f09a2132411f82c9058e59cc8ff8d271a463eac9e881809d2b45f48d795eb10d25dc47c0941b186e2fd4b228b650c2e2accbb689db2c86216c30d8add149e3a4c9bf92a32a2a4af474a88652ed62edcac78a9b10da46bca0d95eb10d25dc462492c3208a1324268976d10b63a544328521186e2fd47a48b652c8a186c56e861713b6590c5278e9326fe4a8ca8a92bd179645f4bb58bb72b264de45bc8ee11f022acc8e697032e024e4c98a913f2c6e4434aa7931926e22f4c3f08d8d2e2a383c9f257159566276c5278e93239a12cc09e821310b621b40b8861b15ba4e6c70391ff213a5c54a4894ed242650fca72968f2a62272c753504590da186c9e99286ab1f3c8454d91cc9d2b2d94a0d96450c362b7430b976d13b6590c5278e9326fe4a8ca8a92bd2bd621a442e917d235e5dc47708f4917963e043ab8809186e2fd41a9821310b621b40b884632032338ca088c491d2a2edcaca976b27a62dec999945309a213248959379221e4e4cb808fc52426563c13e8f751dfe4ffc12982452089563eb09943e9d2b46bcaf58869283620243ab97711dc2338ca088c4910da2d94b22861b15ba185cbb689db2c86293c749937f2546545495e8f4917963e0461b8bf51566564c9bc910f27265c046d68e951536473274ac85b149e21744ed861b15ba50fca54968f28e654c44e58e94a08b4114ac7541190da09f423184b304be4e6ca0892a52ba31ecc8dd517da35e51944364f219e922f2c5b28f2110d957ae8d7886d1dc257ac8d3917d1d9557ae436861b235e10f412590812bf6136caf588652eda216cbb58bb72eda216c8d7824b10da10f4af588650c364204afd84db2ba2506cb428a9b13b6590c30b971b15ba293c749937f2546545488f885d1dc23d245e5874717ea0d4c5b28ab32b2614843f0861f1b1a4914967886d205210f40b8845b027a4b0c25990651c0e47fc788909d1e0e0ecca0852cf98925514967885b248a40a43a389db02e23e341418ecb0e5647fc09b900b213a0ee484c89cb231d4b3e9678037297e1a949f254bfac3238248e794beaa8b3d245e591cd2e065d94aa256498ec61d9492286212b015a16436861b235e10f412590812bf6136caf588652eda216cb42976b176d5a1661c95eb10ca5a1435186a527c95a165fa976d10b646bc125886d087a57ac432861b210257ec26d95d11e92276cb2186172e362b745278e9326fe4a8ca8a911f1796564c9bc885d0e8e2de45b28ab32836586454d9521252e187c8e7867b1f064c8c4e59684aed7187c31096c6aba3506c36b8da30c4246e2afdc86d02e24a1cafd81b10366)) (q (ReplayFast.packedGroup 6 0x3384ae095c31abe4e4c67596f32e553a86b3b8a6321fe3a82a84ca632a1249f2b75cf491796564ca2992132e8259e4b75521b8e8e3bd49e3921b1c7140265e594531e92484c8048c3710d25d04b7c96eaa4b721a461c8f1b1b8d3a86750925b29c53f867f08dc6aa13298caa894b72bde5422b4ad69523f6538a87ecc5b18ba3efc976840900de0cc487e90d101fe21da87ec06f068243f2890c51b1d91556642d87472ab143ae9d293d30c8243aa9a6d12315ba4d32743cadd1d0e448488892a32a2a4af455991051a8e59346d695c128d22a6c79b55c19fc6393c6f095c0a00321ac22c9000a5df551c7f157078a7e473a9a6d43f269a43acacc4db5a25a2f2ca778dc719d636d2702d4ed27262f4c74e93711c095706b748dc6a2173f1488594aaa1fb04048684f4f987221a47b9920b1fce3d3cb1b902121fa317aba5cc391e922f2c804937910d253bc7e291312e025334ba54e6d90b639b405182152772570476b8e57017a521aa0dcd751c1953be5e58fc52ad2371c9c9970122362ed4a775771987221a478d9379262a2f2c56e8a63149e3a7c42e902b2c1a3a74aa78fdd2c6e408462f920b26e22f4ca769213287e2a6c8e6574b9eca5d2aa73cbcb1e92539aa32d50f25b53386a76910b1c9d470e1018163238633847a6838f1f25338e42d80a31cda571a892c17702ea4492accd12314c62174527902b2aa2538a74ac61b10da05c474a84d7015a566274ac61710c2084c74a886710da05c430d8ce310ca5194bb8886b2836080cb8392ef248641a2a0dd41b10b94bbe7c68287050657148ff9274a83721b40b8861710c2506c74a88670da24bbc4349465250e5dc4435813d08b6338c43282132d8a45ccb4b56c590b64f4c30f86212d8a3fecbb99451010a1d748e3866d21925714a168f072c7e5264213924127354a1e436861b27a64a1abb8d46519c62de44328b6525de30dc434941b1d2a219c368861710c2084c559880b176a21b430d8add0eae3e04bb88f9d0c42187c5e5954d27a63e8ca28885b13ba57144e5924b294e537cb2192751c763f648e88a9b189252ecb8d913510ba293c95196132426517ca8a911f2e065b0cba995a0a8cb185c430946510d95bf6b4794732dfa4e4a671d2ef10d2506c74a88670da2185c430821310da05c430d846319c609f4b8284db09a21324a568203006a111493597071ed241a4a1686210c3e21ac9e995f924d25534051885b1f4655c47b381812922348c70382591a96353c8db8fff249e498aa56c86d2e0a132426884db04fa40642318b6525de30dc434941b2c8a3a5443386d117ea185c4308213176a186c56e8a4f1d3e52b44358c491f025dc47ce86210c3e2f2caa693d326123e8c5bd9571224e580405189db1d264dfc951951528a644a479e8dc7272647a4a5d958302625a62b00d0192836591474a886725de21a4436970509b652b443587570c421b4430f861710c25dc49848fa316f6449c231827d2ae24f4c7ce954d1796202c42e95951f0231245278e9f099213445b28c3717ea084c5598bb502e2186c56e92691536080489a95832b26371c9c991e92252514ca8a92a32c023a4ca9493ff13b6094c725558388c64834a5d951b2b06521421c90709f47461cbb954ad90da338c30b8861042652b47d1939b010a5b12a56c61710c204f4436970509b6338c97788691d2a219c368821310161d5ca5693d31fae0214a08570590da185c430861b27a64a1aad1d5932b454bbea0d96451d2a219c3688bf50c2e21841098ab3176a21b40b8861b15ba2d94977886516f25c144358c492bf6136c26884c92ed24f4c30f862117965144ae2926924ea2a6c100885d149e3a7c89a920f0c42219430f94510e8e5484bb9520f90b6277471d935324963a4c4e5945f25464734907934b1d565d9479e8bd322364e4c71a8dc72e5630e49b894b529be52eaafdc61710c221b40b8861b2bf60a1c99f818d1ea556ee9c9974eae0b4bbc74a88670da2185c430821310da05c422d97051dde136c143828323fe3e341c28861027a219421e95bb2036565c7fd885b0a4202143a390d523263b2c719916b1c264adc80592451c163eb4a908031052e0ebc93257698da2368cbb452ef96ca21b421e941b2c8a3a5443386d117ea185c430821310162ed40b8861b15ba118c9779019281e5764989942104fa1344264886b189243c47089707036640fc30f942d1536080c1008bcb2a9a293c98480851fae3a7c098913521863ffc73983ab2c1630e4a2d92a32a2a4af48768b7b2ae2514ca5d91292256568e8f4902da726371a876d0ed2ee5371e4369379221d56865e9975590da446cbaa5675a7265caaae2c0a325ba571442d5589a6f25622b92cc4910d621b47a38f7f2e495d868aa9760ae6b4e4c9069734aedb2edcbb34e958c363a54056886d02e2135cacc4e9590da3a54435976d02e2186cb3a86171dc256846e38203205a0e747c99268a05b216c436886b042640b443285210e8e5684ad193111f1a0a1c7658f0723fe4c9c85c92751c5617cc96e90349b8f3a5443596751b8e12cc43695a11dc2506c67688092eda276cb2186172e362acc09e821317ea116c625885b02e2186c56e8a4f1d264dfc95195152c760d4c803935b186e219488f87472d7e0e749cd8f931d96383c0159241153647349e9861f2b32) (q (ReplayFast.packedGroup 6 0x4cc45bc80a324961b444058bb517ea134c8ed946b036a12a476b92a9149e58e4aa8971f2d125abc71c93f9139643eca8e8e1d272638d430b8ab32ada312c3fb861f1cce51445b29563295e54d439a91551c121cec9b893f51b3e435c6ea90cb0c0e537c94d911315923ea499186250fce37a48ec4e3990da134c42d8215036a2a6c4348c390c2e2acc71c8c4b1396219c8098e9513ba448c5319723240a445c5da95152056216c436946b149e5544b8f96892d5e2fd49bc8f1b226e492c87d951d1c3a4e4c74e954f1fba58dc8108c5f24164dc4ab19154aadb219430f96811b46382271cc86510da187cb4080871b4643747048e392ad944be30b8860a1af21b486b912f22763f9c7ee963722b6408272bc85b014621b472b821526ee2b7474a8a6313ba5c8c891885b10da395c54d92052a2a445c5e5924b10ce2ed45fa902b28ea4b5c4e58d2f2e3e5a2479e9745274a185c55993b5042a028c43693d324e94ed652790fb2a3a2f4cada96d9272638d4b958c4b1f024ed4b5a90d6ae8b2f2c74a89dd2246298cb918add10b621b472b8a9b240a445c5da95152056272c697971f2d123cf4a3a80a324962fd4b1397450c2e2aca9bbc85d27a649d2b11ca9b1396588aba2ca4f20562a6c5e58867176a21b487d97452a3a4ddc5e995b52db24e4c71a93b521ae5ad65e58bb510ce2d94ab191532d694b5e4e5861715664b5c9d28c3910d251d474a902b15ba298c4ee97232246216c54d92052a2a445c5e5924b176a219c5fa8d2f2e3e5a2479e93792642293c87d951d17a656d4b6c93931a8534564348f1b18722f2c6da925b29e64e4ca3495e7a3d25a3caf352d790da51d474a8add13ba216c72b93310146492c5fa9627149e2de4531972322462a6c902951520565544b8f9555176a5a2488b92d7139643ea711cc4b24b55d169bc97472e8a312a96bcc3917962ed479e937910d23c6c5bc886729e654746da8bd3189656d49c991b116ca5582a3ac85b1cae021c0518215204a21b499884b310ca219c368880b15ba3a5426991db28d606d49dc83991dae4aa40bb91bf040a3afcaad947527f2185c9be938125ae38dc6bd8f3306e6187cb0d8f9b10ee514482b8e230506521c7758d1523de3d2c3fb863b0c6618f47bb87351da61f9c2fd90b92142378c90f547597963a544ee912314c65c8c54d9205222e2ed4a8a902b10b621b4a358a4f2aa25c7cb448f3d073206d42698ebf040a08540519639010e409425988652496219c368880b17ea21a461c8f1b1c063c3c9bc94872c363bac68a956d1396505c7a58f8d21f63ccc7bb951d17a656d49c993150c2e2acca3a937d27025b6471b8cf926324bd4aa78fdd2c6e408462f920b22ba312c8ac8edd20b6454c6f493232dad395e30b8860aceb21b42699404a663216c9988add1d2a298c4ee97232246216c436886701462194b3a8e5715364814a8a911710d6368c8098c4924962ed45fa902b1cee5da49d29627149e5544b8f96892d5e5c3453189cb21f55c36b868c3926f221a45bc88652a3a38749c98dc72e5a316c62e93710f7e10348aa929b16ca5332998d32110b939de43588651b465a049f24e578c2e2182ba3ca9b17962ed443390fb2a3a2f4cada96d92e8d5d1654d8bcb176a219c87d951d17a656d4b6c9744aceb21b442d96751cae1fdc56e8e9514c62774b91912315364814a8a93a50146589c527955110ba40acb8f8bb52d12445c9258bf51cee272c87d4e7797962ed479e8c4916ca5ca272bc61710c1501643681632b725012b3acbcb18923a5453189dd2e46448c42d924b176a2b74b228bf526422174527902b2aa24544a8a913915365c7cb448f3d2cea216c72b8087042a21b4433886b2642217474a88650fc2028c26991db036a12ac95496391b0a416c4e58e770c2e16643ab929f20ba502499b87f1266139de5e5964515ba3a5442d886b2642217481589dd2246298cb918a4f2aa24544a8a9139176a21b472b8a9b2e3e5a2479e8bf518724de4434838d09a6028c8ed8177042a3b5c75f81b51e1e021c2558d8510ca4aa482d91bf18922de492590fb29e65474b738bd327263a7489d8617156651d482e8e772ac6050c8a98fd31e9e3864b3256758c2e2acc4e590fb2cea5474b608e7caceb2a6c5e58bb510ce43eca8e8bd32b6a5b64b3a4e578c2e2182990c0a310da185c43082152c134f4c93a52cd90ba080c966960926413bde023933e9f1345ac96a8f889c4f0d6422484c71c4d4c163f093052ce13a5e3028e969e8349dc14d559995662184531885d149e5664aa894a8aa27525c7d987252a2541ae01882cb008203d48358f411ded5b9e5e58bb510ce47a488d96e721dd4ce643084ab036a0e941d38f9309a6216c67193b9042a537c20f93391cad41a656e946915363cda921c2a71a614a8e54d9650a1a33a545278e9f2c4a40ac53191051a8d538e7278e1cadf32accb7c4eff9dfe51cc94293172dc53bb616391f49b1f53746c78eecadf32a6c8e64e399c223b2a93ec03727915b367bb85212d9a3d8ab79ce430ca6395c77896f310b5452e432885b0a421d1c7c68f1126b219ec8f0556582c6134ca0280a92ac9380e1418e029b1f363c8a5540589a65012b79cd1519bd36d66da968d29dd57065da8dad24265ac65da886723d2446cb588f7ea9573f8ca558de126f2) (ReplayFast.packedGroup 6 0x38d4b6b96d92e8e454c86b8e272d3d5aae3378fb92d564bda73fc61710c14d7eb5690e89d2f51443688e971f061aa43ae935eab234aa42e19590ae431d1c2908db92ab236fcb8892449be32de49098bb52d1221944338bcb1be2570479e8c5b18ba4e4c71a8fe92e5a4bd4b904ed79f0638329a6c86d02c62194881886b070a3fd480a955f235a42847848de32ab7167c8f04e5796f2514c5da88672d12363e9098db4a5b321b442d80a325b2219c6c7901310da395c13e8e9514c62774b91912310b6028c92586d1176a2b74b228bf52056556c9a693e7042a2a6c90295151dae39fc61b90eb1896185c5599609149e5664aa892af1e6e2d946d696af214e371c9c98e1d1c9e272c83f52d9a5b22172853c86710163a6c6af85350e0657c401882cb1f16429ab04d60910d943ae73f8c371dae2b7474a8a6313ba5c8c891885b10da2a6c90295152ab640ac4338d8f2026395c80c80a324962ed4b228bf50c2e5d7c9968b7b2c5a4e948758b65149e56646d692132d5e53b44e593791c3a43ec9c995252ec139fe76b8add1d2a298c4ee97232246216c4368a9b240a5454aad902b10ce363c8098e5704fa4064925880b176a59145fa95d9087a4c844358c49149e185c3ab88232ebe4cb4aa88ab31cfe48f45bd962d274a5a24b578b6524be484c9ff89cb29da441c8ab8e1d24723dccb984ed790b621b49a68e571dee09f430b84d310b64ee410280a3036a46fc10a8ed706de021c2558f191d7e4ce4a0b902520ba121406080bf1af649ca9a6c61710c1556eaad964515ba3a5481589dd2246298cb91886710b6395c4349321149e55448a89515269a2a6cb8f92af042a4f9caec8c491872363c80990190146492c5da8bf506de33dc4e594d721f6593c89496af1b8e4e4ca2c8e1caab7216c72b886910da4d3410a8ef704fa028c269838d289606d476b845308be46fcaad545994c640ac87d955122465c7c5da8b651c9d556e42d80872ab64094a2c534d8c2e21826c7c86d10b6028c6c78e5710b60dbc436827d01464d3474693e7010e505c80693a509a213248008087042a0dbc13e80a310ce1b4430b94b527a63bc4a6f80c1017e3b1c7578d5b053d4006435845904be57cc259933b200241e420e813525d540364e5934d1d2a298c5fa8add13ba216c9258e5720320dbc8068e8d10da021c79f93e71abe5c8c8918a9b240a54540519627149e40acaa8971f2c8a4abc30b962b282e03dc10a9025179609f45da90fb2c9e44a479e9537176a2d94727553797a656d49c98e3527a649fc10280c1017e54dc043836f10da09f4af993811afe49caa9bcc492e5a371c9b88c372a3610f4164829a9b1f217496cc61710c2085496c92749d1b185c430534d9d2a40ac8068e5710b60dbc436827d2032298c4ee97232246028c9258bb510ce2b74b228bf510d230e4aec843d18924d349f382151e7e505c54d94d7240a54549908a4f27a6185caa88ef11566351c06080bf255e272c87d964f225236d474695292a5a091c151534d8c2e2182806ce5710b62f2c4368e9514c62774b9180a32496219c4058bb515ba59145fa84d3280a39b442e8a4f10c22ac4806902b202e4d34a8a92af1b1e21a461b85992a6e21ac9f18b651b5a3cf49bc8b65202e55445da8a9b1e6e272ca348e8d1caa393cb589155272630dc4348bb510da21ac6248f811d3a44dc5b2954f1caa3f748a996371ee651faa9bc86d2732134c1b78ef704fa028c22c91dd04be0e64a9b84a72bee5774ae995cd2566339c75f913d20d601f47398e0b27b6495a6c7c86d2732134c42d836f04fa028c1c6843d29ba363c713944b272a46949538cdf2006114c22f81750106342cb7992332cb24b147b14e579d2a298c4ee97232246216c051924b10ce2ed44368add17ea21945bc8e57202644bc42e8a510406058cb3a95512a0a4cc4baf8c4b1cce589c54d93a509a2132490291170c2e5454b118b6515665cdcb448e1d2d5e4e4c71a89cb2e5654249b891552a46485a998c86d225e217474a8a6313ba2944aa8885b014659d44338e5720264cc443297232246492c5da8add17ea21a461c8f1b1536481488b95152aba589c9d284d109925da430b962316ca312cb9b968928d5399e30b8860a8d73874b57902ca25f219c72b901310ca3a5453189dd2e46448c42d80a324962ed44368add17ea40ac89782151536481488b951528d6399c4e58d2f255a5c7cb4496af2ebe312c8ec93a50c2e2d9455997651c3a4e4c71a972b26e2455486593d324e9476643388651cae51ac733975f1896404c74a89dd2246298cb918add10b621b48978a9b240a445c5da95152056272c697971f2d125abc051924b17ea589c52790fb2a3a38749c98e352e5a185c9b88ab322aa432e5278a632ac5399ea358e9513ba448c531972315ba216c8978a9b240a445c4338e5720264cc4432924b176a2fd473393a52ed2185c5b28c4b15664734b8196af24b64e4c70e9765139643fa733d46b15ba3a5453189dd2e46448c42d886d225e2a6c9029515222e40ac72b886720264cc4051924b176a589c52795512e3e5a24b5786171566272c71ccc3917ea4de4815886720262ed487d951d1c3a4e4c92d8c4b23624dc4ab19154a8d72b7474a8a6313ba5c8c891885b10da44bc54d92052a2a445c10a902b10ca395c3a088672026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14d43a3852110162d94b3388650e8e54843fb9772accf312cb338f07235a380ca4392a71f26341c77892951a760314061863b21764a6c8eb91ef1ce657c4bb8566798962fd45da8add0c2e3a5453196772d9e54546cc8d91264621b48698e431cfe06d499981632df250fcb44964522722de4aaa886720562acc52791051b2e41a4a79912d1efe547470e93931cfa14d4af7886525b2599c94d94cd153645549b890d722b2444c8a989db179615d42b893810c7642d27ebc8650e8e21ac30f95210fee5dcaa8fc8652a3e1a8c35293e4aa3f21b473f90d31c863a5496c94a91e7221ac1c28ff902c605d40bb843d0c2e219456e96772a3e5be47eb90030fb64aac2f585f105063b2c8ff8f930c3e2acc4338e95153659445bc8a632cee5b3ca8a902b149e44146a39555176a5a24b2291391e72312c435865b2c062a6c721963910da21ac1c28c4b15662de44058bf5010a12cc94a8d3b26de5a3c2c98e5d2c6a33e4a3490911dd653cc1f8876b21c644b483983131a294dbe4328bf51c1a4bd47c196af16ca5d9470e93931cfa496cb9694af26dd3f5e74a92d910ca21b473f90d31c8652a479c886b070a3fe43a38521214242e46f1921f2bca187ca5492d910ca1d1c43386d110da3f5c96c88650a421d1c85c8f0710da39fc8698e4310d60e147fc84250966433a7ebcfd71c2a491470492772ca649327ebc86d10ce1b4496c8e7f10ca52a48698e4310d60e147fc904f0c2e39249534f9797965ca2b29c03727a939260428e48a09f05d40bb843d0e8e06cc8ff8ecb1c2a09049228e0924ee413c9264ff990da4e54b25d64b2665547e96c88651d2a52a479c90d31c8621b421e86170e8e148473f81b5266605d4a8f90030fb64aac1418f932c72187c96c886510ce1b447fc87f70ff64864bb94ff99cfe21b4721817505063b2c0bb92d90c9a196c432874710ce1b444058ff90b261fdc39a8ed30c6a594ca434ff99d2a4b644368f3910d639fc25481b5070a383470b8ff9026a21ac8f38f96aa3f06d4999817510d612a47138385214242e47838de32a3e487caf28e8b1a223f5c86783eb1f2a115c018934f215e4a9c7c98d07237e4c5c84250af85de09048574f3990ca1d1c290861f0fc23f1ca288d8d21723e0c79c50d38c422194869861f28a1434e30f964515ba185c74a8a6310ce1b4496c8865139659dcb679515227239fca5490d31dc6312c4358d971b223dfc6cc93230a6a3864b6c8ab30e8e40ac4058bb510da2fd45b2946502c6293cb7c9105287e5c0c83496af2a3a5ca470e8bcb272638d42598ecd2be2496cb968f8b1ce64e448018ceaa72321ac1c288650a424e4485c8e371e0e4c3aa32cb7915ba185c74a8a632cee5b3ca8a90d325b2219c5b294532c8a44e44368e7f29523b8c43583851896365c6c88f7f1b324c8caf796d9156621943688bb517ea4e54143828323fe4ccca328a9b042a293cb7c96512d76276cb90943f2d5e38e468a4ee39b323644432852123361d1c43386d11016187c3f08ee31d9251446c69391243a42e4bb992451c6e1e543c588372a261ccc9e99657042a1ce4a128ff6a1a72ed456e86171d2a298c43692d910ca14843a394a921a621ac1c2923702c6293c74f96252d9e5454815843d2db23ecc95591051a8e5a2473f8177050647fc0ba8f931d961f9c80196452272312c8cd8ab32c06487c2ff8e3710d612ccb4893ff16f23a54531886d02c6293c74f96252d9e545481589cb220a351caaa8bb52d12591489c886b070a312c559886510ce2fd4259969127d6433ca8189db2a8e2d94a8e94f3225a5ca45e590130626387491193931c6a50f454d96bd2e59580e5278e9514c6219c8828b792056202c5da8bf51b363654b458f7f2d5e5a849c98e3524b65cb4337937116ca484ca768bd322aa2f2ca668ecd2c061ce439d8fa91bda51a2b50c8671b3636547bf968b176a3874b5094ec9f6721943a385211f66187ca2850d390ca187c3f094511f655b66310886d071a3a5496c88650a4252a48cd843d0c2e2acc3a38b791cfe40ac43386d110162ed456e964517ea298cb6c8f1b09521fdc3fd861f0fe2434c7ea977328a22d9496e96812cee1cd4a9a940518965b3cb7c873b1f52293ca8a9703287e441489c9453242644b490c969f1b2e364470c85351efe41a4a8e8e1d272638d489b8ddd20064aac7fa8ceb050e05d4a938ebf2a9e3f74b1b902118be482c61c97210cda377cb884ddd90ce17e485c96571bba3ec2b4fc6d110ca48648b5886d2d0238542548e27071a06d474a8521233610f43a3880b246e507c95390032d3e487c70685ff0b2638dc6e88dd3219e3c1c78990c91ce61b8485f91e71dbe4ebc718530fa61e433c7ca84252bb548de7fa939520063e347d94ceb976a54745bc886526e24554a668ceb253604d491b569f9c2e18142ff8e3720ea3fe41f483eb1f2a0794b03806b02023fb2ba3c8650fc24a5c3cd9390adb32194435861f2d021fdcbb954a98c423a542e092a910da10f430b8ab325b221943a385211cfe40ac4338bb515ba59145fa8a63239e514470a9521139621ac6259677070a49e4b678ff5050e5454801845108ae46b48ff91391e063c1c339933328ca2f2c72182150422293cb7c8a9b09663c244ed9105295233f471b96892a3a3a2c79e8bd307da56d49ff95032726) (ReplayFast.packedGroup 6 0x4e549998f53071e0aec99f91fe9b471b446d186871a124f94864949d859a5272a40d2d910da3f5c13e8e7f2902513c435845907324774b2095f72c3e21ac3a3886721d2187ca85862128a1542e434859904fa1b44b5b94072b52497473992452a1649dc8f392912619513e43392d91cfe3f5ca408869230e513c35293e4a89f187c4338869230e49143a387f71c655206436827d087a57641c6944b10d63de415a82af056e187c0bb90af1ffe52047398e11289e368cad34fd790ca3f5c35186a527c93f5eb228add1d2a4b64432874710ce3f5c9d2967714c621b46b9952b0c2e5b3ca8a913915662de473f902b0da22ed45fa92b51c665714869856316ca312c9e993e522e2514c8cf94af17965c0c43386d1274a21943a392b51c66158c8b8886d1ae64f9433690c9295e3a54869886b096650b48cf861f18961cd439d916b16ca5714b2289cb2cee298c30b96cf2a2a44e42cc852120562fd472182152952276c958821103ce390c783886b10da1324268843d070a58f48509003254a41cc8b08ecb07da4d3c7f6908700d64b7a850c86b070a10f478390a11e1238dc90490cf1d160b4421183b11ffd4ac661b9289238e1f3c6fd90610fce4ac4a30883121fe45246a38e792062395ab81d2751536584c52796512e06441479e976528022f4c9c98e7d2e564dc4b979560a0c34184850552b90ca54ac35186a527c954ae4368e9514c64b64432874710ce3f5c9d291112cee22cc6b98e7f176a2b745fa8e3316ca434c4358c4b2a562a6c9029515222e185c55991cd2e065bf480996af24b64e4c70e9765220a293c10195f8adfb21a478d8c39176a219c5e58e571e7a50fcb7e925aaa5721b44348e9510ce4e94869886b1e36312c36888650e8e1cd48b58b652b8a30e44e596771ae62de48158bb52c8a2fd4531821503ce276c30b8ab32d9e545489c94532a565a249098e57225a404c92d93931c3a5a84a768ce119ea540c87f8a9b2cb954ae55989cb2cee298c6a3959921fe27cc4f891b30b1a54acaba50d390ca1d1c95a861f2a425dca7ebc6211fad451e4328edd247647827ebc8651fae1a8c35293e4a15b14d48564fd79fae30dc434861715662de44328e7f1d2a40ac96c8867176a21b456e964517ea298cb3b96cf2a2a44e48a390d31b2e36446cc8f7f26462d94a5496b91d2a298c5fa8add25b2185c7eb886710ca59dcb2296cf2a2a44e48a38e7b10ca1d1c8e796d523a539ee43490d316ca36446cc9323186e148430f87e12a8254cc90e8e7b189237c4b7c943ead7321ac625964b149e5be4882943f2e0641a4b57951d26f238749c9972d221e4dc4b5c94d4a953219c3688e43042a187cb9050d3a28e591456e86171d2a298c96c96772d9e545489c8fd71cfe40ac5fa951f10d6312c8e990d31d2a298c5fa8add0c2e3f5c43386d125b22194b3b96452d9e545489c91472a3e312c8e9886b186e21a455987470a4239fc4058bb510da390c10a88b92336507c4ed87e70c3e52a40b181e503d65664b4484b32c06487c2ff8e3716ca37c4a5793bd248a3e0c9f287f324ee4684706924d2bc2417c6e98eeb232e33e2a54c61f25b23a545318bf515ba185c7eb886710ca59dcb2296cf2a2a44e48a3951f1896474c2908e43283e400c73f821513b622e44358c3710d22acc5bc8bb510da3fd41cd839d25b62d9452796f92b322a6ca2991052e06484c6f89765225a404ca578e1d26f23e0c9c99281221d434eb258a4f2df244146a3861f2a2a30dc4348ab316f221945da886716ca514cb8192131be244b480994af1f064a046e393931c3a2a6cbb2564b90da058cb25927aa3a75b3ca8a88690b3230dc432902b10ce170c2e091cf251252bc2e68b65149e44146a38df19cae48446f851479fae21a42cc92d910ca39fc433880b036a451c8e988671fae21a496c88650da239fc72182150c3e5c828e9c7f70c3e5dccae2866d2c723eea8a3cfd710d2219c96c88650e8e5adc74a880b0b325aac73f81b50c2e1484368886d243e547c43583990952451c8e9861f1d2a219c432886d2a3e21ac1cc880b0e8e21a42cc96b72d56487c77e90031fea148472185ff1c6e12a40ba817720ea480ca4392a700d61fdc97c91c72ee5474e99991d320061fdc30f97731c2a471c33692a72192479c78392f920e5474e4348865214242e4af28f071d16344486792f9275e106c212949d25ed451e435886910da3a5495485c1239e3fd499991c7295e400c9148e43042a41867848dd31c1a41848a391d2aa3f21943a38f392a42473a7ebc62110ca3f5c35186a527c93f5e30f8fd72c8a2b7430b8e9514c6219c36892d910ca59dcb6795152272547c6cc8d912646365c7bf85351c32434c326865b1c8652a4436843d156639fc815880b176a2fd45b293d32666058c52796f9220a41a4a1f97032a3a5abc70e93931cfa3e5c73d8c4b2e52496cb968bcb295e33ac3818e09084a49f49264f9790d63124a998f969cf736646cb88650e8e1b443f095212a664a5cbb992451cf61e5c3c688370e663dac39c86072cae4c7478e4fd78c3e39fc436886725b2547c8698e43036a4ccc0bb81751fae12a45fa8bb515ba185c74a8a6310ca272cb3b96cf2a2a36646c8932302c65be4a1f96891b2e3dfc8158ab3149e4414834951d1c3a4e4cb22913916f25554a79912d071a)) (q (ReplayFast.packedGroup 6 0x36547bf936316ca42bc77f8ecd246a2fd45da9645224e564c9bc913710da2b7474a8a632d9e5be4a8a943f1b5a484cb508e04a8ab21b496c8e7f1fae21a4aec886b04fa512c21e838d1ef205dc0ba94dd1d2a56dc8d28e61036a38346e7921f0a2e390c32995e52afd3b366ca886b10ce2f2ca4388231d9a3baca2a90b0a9bb117c2298e27071a06d421e827d10ce202c29a94dd1d7e3e4ca438f0f237e4dcc98b88771ffe46441af8e730176546484a53ef9d2a21b473f8fd710d2470c5278e9f2c4a57644358c49087a30e480c96451a122dec893827d25b2219c87893ef2eae4c1473087fb1c8a38a46ca8d991efe4d8c5b28eff206d38a656e8e95149e3a7cb128a6310ce4b647eb95d910d621b421e90f1260a3914b6795152df224247148c4920325914893827d0da22fd48888d910a6a188476d8fb90a36316c62e94571f9a48743dd82cb1da6577c7ff5111a5b23a54436843d1fae576443590f1260a293c74f962518924064b22912704fa2b745fa8a631b9e487c3298f6b2d9e5be43c0951518ba3ee2722c6151c8940de5da8add17ea3a5453196cf2df25454a1f8dad206d3bfe22f84531eea3bfa7dccbb510ce2d9492f945327fe44a4a1f95fda426479689694ed29de371c80991e4a15f10f413e8241215e0a947ff5037ad5e5a848164d099a121a8c35293e49a1334242cc92d910da3f5c73f88670da240dc43595d92bfa4aa47dc8447083e4444a0395a924ba39cca408d910c42187c92154819fae21b496c8e7f2902342481b827d10d649ec22c95fd1f72111c20f92a9222257644338599280e202c8c6925d2b5239cc7328b650da21d1c90f95c90c8e459c3f38fa8a2cf1ccc2b193e49ccb3a5495485990a42219c3688dd91cca3644310861f2485399690f8e0d20a2144c9f252438e8e09f49228e0924ee4934948803724a6490c8eb511190ce4b643a3875f0eba49143f98e329f5339fc43387391d2a1f6c7d4886d25b23f5c2cc886b2bb2111c56e902b2cee298c8888a4f220a4544a8a9645257a30dc6258bb517ea413473286450ca6459c5598d471f4e36b4b578dc7272638748348e4e9ccb21ac7328e37096649627dcc61f1cfe21b47eb827d206e21ac22c95f71cd60e6c7c995fd02ee47fc8df939b1c223424aec886721e23a549548c4b0b32520496c87470da2202c56e8fb90fce1f6c3548da32c624aa443386d11016390c10a94a903ca3a5ca8b866f233e1f146f98f5d2cb649147698f351fdd58c681d963915360814b188dd5251e4cdc6e586311da5375643386d110da09f493d8e95156659445da95d91cd643c45b2902b2cee298c8888a4f220a4544a8a971f1b5a202c3a38e111b46591495e8c3717ea37546cd8d951e2e37cc7bf92810fa25364b5787391b8e3ea49c9946929c53756aec8e6b21e21b44436827d24f61164afb839b1f2658e440587471c22368c2cc921f26d637543b48e49291a00dc8648135248a430c7a04fb99d2a219c96c886d1fae09f481b886b1a12576487895fd02ee4e6c73f839b23fe1164afb8f93255216643a3852110163ee46f396392c6212cc72480851c6e579482e9383243e4a8499b4e018b321d1c290886710163ee46f34f358b1e523aa8bd21f1c1a374c7324da3a5ee471c73992451c1249dca3e924c9bcf52a490f8efc9f7319bc7dc92f71bce1adaafec86d1fae09f422c95f724f6576468485991cfe4b64433880b24f251747fa90f10736501c8c6925d1f263d3492393f9239e4daca5495fca06f34242cc92d90e8e3a542908fd71cfe219c368886d0c3e1f84aa091870eae4914719873324ee20dc39c903710da09f421e8da3255205dca8b92a9087a09f415794ff232239cc1208037254e493470895a6aa2f415c1d5902928fa3844a8b5037a06e1ce43f085990e8e1484a0387ad0f563cd47008f1d2b62396c78491a1291e4f4c9d15037a06e4aa490e90551ce651f492693e4a06f3a5430f92d910ce34248c392450eae1f84aa085990a4221b47eb827d1cfe3de483182bb29fe4cfc7398d4b25f641548ff8e010c06193472d9333206e3c249d1948eaa2f49347044da390da10f413e93951ea60eaca7f4d099a121a8c35293e49a13219c96c86d11d2a3f5c43495d910d6187c5b2964515ba5b44531886d1cfe470c5278e9f2c4a5b3ca8a92bd04fa10f492f8ab318924aac61c94810e8e148480c902b176a2fd48828d471b5a59346848e952bb221acb688a631d3e5894b67951510ce1b445b2902b139644146a3964d2c8a4af45598c4910da09f421e92ab0e8e148480c880b176a2fd4721821513b6368c74a85211c863c2410a88670da2187c3a3827d10161d8c9f796492eae1e449228efd2a7253fc35b927723e6487c73995171bd236dcad34da39b465cd46c895ef0a6a36fcaa393c91fc600c47e694eeae6b08544ed852110d6390c91d96d114c63a7cb1296cf2a2a2d9481591051a8e59346d6925f156631245e58f3d26f25c946ca8d752a064aa48d295471ea63f8ca7f960b29dd3426684843d0e8e09f43b18ebb27de5d5c92282af29fe49dc1209191254e00dc708924d1db534266d18bcb1e7a4de468492a91f8e5cd46c88d9926463dfc834973aae6b2ed45e58f3d26f23a545319105189221ac43397251b2a4ffc8348e4f1fc62f4ca7796b12e6a4bb2684c86d04fa) (ReplayFast.packedGroup 6 0x3b0c61b8f811fae4064b228d0916f6449c436827d1cfe3a5481592d9176a2b745fa8a631cd657f4433880b27de1d5c71e86172b6e2d942cc8ec3186e3e047eb90192c8a34245bd912710da09f473f8e9525b21b445da8add17ea298c01a816324f65814b138c491cc2028c4ed91232d9e5454a29912924c2390c6e78d750a6a3dfc9e496af0e064d946e35261a7a64cca735ca4f1d3e5894b6796f92a2a514c89490d1189239ac93c926107360f3c1e881771b2e3644af791ff26463dfc9f5943f2d5e276c909937929da38749c991b126e24554acf9524a1a33a545318a4f1d3e5894b67951528a647948689212a3cb2ed489491e510cd49863ab880b0b323b0c74a921f10da09f4735927907360f3c1e88177254e47fc9308757101616647618d930b424e1c3d890910cda50249f28da9224149867068d751c863922afed5b727de1664433886d0b8657f4223926127c957f695495b727de21b47eb827d10ce49e462495fd0b8616642e6926127c957f643393ef1c7a185cadb8b65186e3e047eb90192c8a34245bd91271d2a40ac5da8add17ea298c5278e9f2c4a5b3ca8a9453225257f4a0dd1051a8d38f643395b716ca4fbc3ab880b0b323b0c61b8f811d2a187c7eb90192c8a34245bd91271cfe40ac96c86d1176a21b456e8bf514c606d471e93ed149e3a7cb12941b088e4f6ca038dc91ce61eb43d58f231b22185c29a862126463dfc55996cf2df24a24a1f95150a365a2490996af29da44149bc8e1d20d24e4ca92931522aa4dc498c954f1fba58dc8108c5f2416457473791592a8248748a98ed31d9e2f2a791c80b1d863a5430f921f1e4641446ba85131c864a249998e1102ee05d479d541b9d2a3f5c9f68a4f1d3e589471e88672b6e2d949f78757101616647618c371f024064b228d0916f6449c436827d1cfe4b645da8add17ea298c8ee8c4928364f8c6c8861726463dfc55996cf2df250fca8a968924265abca7693791c3a44dc9c98e9d2a9e3f74b1b902118be482c9b89155278a54929f1d3ef0eae219c40585992b6e3b0c96c8e7f1fae38f4a0d93d910da09f48ee8c491d2a4fb45278e9f2c4a06d45b28c371f02187c80c96451a122dec89386d1176a2b745fa8a63243e4f8cb67951528a644a470685171aea390c32d864d266605dc0ba95ab27ea3b14af29671074a3e447088e090cda415439c942f290d3b167628e152e4d3b1674a8d751c861d5c40585991d864f8c7628e06a78b4a8ca3455ab96f62d9456e8e95149e3a7cb128a632d9e5454a298ab310ce491cad593b9226e276c9bc9599242644b2ad5cb651d2a40ac5da886710da2b7453192472772272c4ed95ab2a8e393ca9291552b6a4e4c74e954f1fba58dc9e29020ae4f4fd49f2541b836a21b413e8e951c364e1c7308e73200659c47ff9063074a0e9c2408eaf254e3e4c91153e38ca64f8ca0d53ed90da058cadc93ec9c7b219cadb93ef0b3221b42e18e3d088e49849f24e3d9d2a298c73f81b525524ccc10a89db2e46448c721886d1fae09f47af8c4910ce56dc5b293ef0eae202c2cc8ec3186e3e0480c96451a122dec893902b25b22ed456e8bf51c7a4694adc83a5074e293c7c991052cda454454d93f92a2a5c7c8e789cb28a65c9c909866d238e44b4a7693871f76462c9bc93d90a2e44dc87d8f092a4a16948aa8ab32b6a4e4c74e954f1fba58dc8108c5f24164dc480996d2ab6f4fbc3ab8e951fae4064b228d0916f6449c73f902b10ce202c5da886d15ba2fd453195d9238631245278e9f2c4a56dc30b96cf2a2a53746cd8d95247a3dfc4118b651796514cac991052252351cb9954dd95ba3a544368e7f1fae470c5278e9f2c4a298c43395b70c2e5b3ca8a96f915665764624843d203259146848b7b224e09f45da8bf516ca497ca2993ff225250fc909912d29da4f0ca9292a328d14f0e5da886722aa56d49c98e7d27865cb2adbce9510da39fc7eb91c3149e3a7cb1295d9189210f49f78757203259146848b7b224e09f481592d910ce1b444058bb515ba2fd453181b5071a512cadb8f79234a39840bb817529ba55fc6ca86171efe2d948578eff15665b3cb7c8ecd287e545488295932d125a84909939329da39f45e9937121ae45648a9952528d22a6c79b557f82ea05dc74a827d2b6e373c90f8e430ca6238caf2957ea7df3f5c80c96451a122dec8938e7f10ce202c5da886d15ba2fd474a8a6310d230e4aec91c310d6293c74f962527de515430b96cf2a2a3efc6cd8d951b3248f47bf882316ca2f2c91a4fbf95ba3a544368e7f1fae21a48e18a4f1d3e589453188671016576443593ef28aa185cb6795152df2312421e8c39203259146848b7b224e09f496c86d1176a2fd45b2925f1f72514c9ff8c5b18ba44a4a1f840d242644b4a7693791f7e40fc70c96e31d5e3bb281fcc5b18ba1eeca2b886d087a09f443386d11e8e4bb46ba920d0cb6193470e8ed327265cb49b88bd317961d0c81f88371fb639647f990c1293a42a291ad4532b2644a49bc97249ddb45ac7ff960b9ce637127dfcc5d18b610247df95d910d621b421e827d255246947a98391071e582c22f8f931ffe3bb47a65455a7de3a544368e7f1fae21a48e18a4f1d3e5894aec886b189210f461c8d0916f609f480c92d910ce1b44405838d289656dc7bc91a502ee05d473094dd28aa))) (q (q (ReplayFast.packedGroup 6 0x4f564368fd704fa219c368880b10d210f4aec886b27aa364470c8d992476219c9ea8d971b223dfc29a95ef0da221b46848d731d2a3f5c43495d910d62d9430b8c49087a30e413e902b10162ed456e964517ea298c01a93212792276c381912317965b3ca8a92bd2b263d1c8f493931b8e3f349e794e122d6582a91dd23b18b631747e6840d05963bb4b714f47ad9e54546d68d47139643fa9eac8670da221b46848d731d2a3f5c43495d910d6187c9d292d916ca188430b8c49187239fc4058add2c8a298c9ea8d9b1b2a3dfc7a390371fae21a4aec886b27aa36547a388671b363dfc4368d091ae63a5430f93a525b22d943108617189210f461c827d203239fc5da8add2c8a2fd453180352642276c89196cf2a2a4af48dc8d8b0ac65dcc5bd945322524794b57921326f25c945e5874324c653f4b09943ea3733dfc368886b16ca18844368bf52372569c5e58b7b246940de5278e9f2c4a5b3ca8a92bd1bd640dc5bd96492b5a5dca6f5cac928e64a1431296e322d637aa9eac8670da221b46848d731d2a3f5c43495d910d6187c9d292d916ca188430b8c49087a30e413e901915ba59145fa8a63243e4f545278e9f2c4a5b3cb7c9515257a515c56e886710da34246b993a51fae21a4aec886b0c2e3a5453193d5149e3a7cb1296cf2a2a1b445b2827d087a497c9ff96f9287e59345da8dad2c8a4af45598621189230e480c902b17ea170c8dc8bcb1e7a44149bc96b110d2576443586171d2a298c5278e9f2c4a5b3ca8a8b6510da09f421e925f27fe50fcb269645257a2acc6248c3920322fd46c98f4723ca2a6cb6e8fe2ad6341a47278fe317a64794b5892ed27264834ba75457a8ae3a546c98e611e8e1f845bd8fb8a8af38346ba865b0c9a48ec62d8c5d28ae1eec76990d528a22dec714942d0f061e1c7b5523b95ba21b46848d731fae21a4aec86171d2a298c5278e9f2c4a5b3ca8a8b6504fa10f492f93ff2df250fcb269645257a2acc6248c3920322fd48f293c5a78a3f8a9eace95243e21b46848d73274a3f5c43495d910d64f4c96c843d116609f456e8203006a4c844ed912327aa219c3688e9510d25764435861f16ca591430b8a6322465b3ca8a92bd10da09f421e925f2a064ffc5598621189230e480c8bb517ea170c8dc8bcb13963a84a1f8dad1e7a48ec9bc95a716f63ee490995c125da53b49c9920d2e914f569ea86171d2a298cb6795152c2648ea9eace0d0a2e35d47218ef12bf202a40559029260a3dac71b91a31c2a09049ea93e51ffe498c28982cd0ade42aaad3c6d10e8e5144ad387351ce6401291dc8671d2a21a4aec886b0c3e2d94b2292bd0c423124436843d187209f480c8bf51b263d1c7dc8b7b0a42560491d8e432bf134264368fd704fa406443386d1176a2b74b228bf51d2a298c6848b7b224e4fbcadb886b1896576493d8c37149e3a7cb1290e916ca4f0c6cb8d911c3236649918f7f0c2e5b3cb7c951521a250fc853968924262f2cb7396af2b114f0e9f78fd72b6e21acaec8b6521d221b413e927b186e312c80c96451a122dec8938add17ea4f0c6ca92810c2e43429e1d3ef1fae56dc43595d916ca43a473f886d04fa49ec22c95f7186e312c80c96451a122dec8938add17ea4f0cb0f945d073605dc7c98e0723fe185c8688c5b1d360f2c1e3807700d6344482f81e51a323fb29e1ce95243e4b649f78fd72b6e21acaec8b6521d2219c436827d1c7a298c93d8a4f1d3e589487c8c371896166480c96451a122dec893902b176a2b745fa9051220a4544a8a9453225248ac5598d4721a2484c74d912d29da4a149e190692a4948ae2cc86150ca6188c944851b0a2648ac70650e990ce39fc7eb886d04fa4fbcadb886b2bb23a5493d8a4f1d3e589422c95f7186e312c2cc90192c8a34245bd9127176a2b745fa8a63036a0e648ee961f08722d94874935f1b2e36449918f7f0c2e2accb6796f92a2a50fcb4492132d5e53b49bc8e1d27263a7489d87fb280e56a4739904d26e2482c7f38fdd2c6e408462f8c5b29aa0ff494895771f964c5c7c991bea09b2ed456e9155278a5492874c59910165ab4874535f9fae40645da8d0916f639fc9f795b710d657645b28add1d2a21b413e927b149e3a7cb128a6310ce4b6471e83992c3e4d7cb67951528a644a455991dd186e312c2cc9645224e40ac5fa921f209a4ecc4e593b9220a276c6a39213225a53b49bc8f3127de16644338fd710da09f4adb886b2bb238f493d83992c3e3a5490f9051006e413496c935f21ae4fbc3af92d90eba49143fa8fd720322ed46848b7b1cfe56dc43595d916ca2b7474a886d04fa49ec5278e9f2c4a298cb67951528a644a41cc8c3708b2312cb22912717ea386c90895ab26d2540c75782551f1e34c49318d5ca1af3834289862122e13cc6a038f3110da21ac1cc8c4b24221f34ad58d3104aa540a798d3d92b563cc474d95b5241a4a149c9937121ae2a6c889535f8b32202c30a86530c464d7c944921f1b16146c6d0922b1dad38f643684590b3217043109590ab6f4fbc2cc8fd7203259146848b7b224e4b6443386d1101621b456e8bf51d2a3e043ab95b7186e3b0c5b28e3d0c2e57f47358445280e1eb43d590d118925674737878f1f3a55047b58f1f106e3b4c90f9023215939aeafe886710164fbc3ab8e3d0c2e2accadb8b650b32) (ReplayFast.packedGroup 6 0x1d5c3ae8c4b2ee62dec893910522a25454a2991292d5e4de430b8ab31a8e41a47278e1d209a56ea9e2d3b70c3e2accb6796f92a2a50fc95e8dad2c9a5abc9bc974d18964f14436827d2032219c3688bf523ca316c62e90a71fd22f2c79e574d90da2fd47c0932d1f462f2c5bd91e924265d3273fcf6f186e219c368880b27aa5b8c5b28d971b223dfc96c85352bde21b468484c909a222cc6b98fd704fa406473f8e9520562ed456e964517ea298c01a84450c2e4f243818bcb2c125b8c433886d088a202c29a8fd704fa1b4401a93c90e062f2c6848d73274a22cc9ea8f690c3e50b430b8f6f186e2d946cb8d911efe4b6431095ef20323a548158bb515ba59145fa8a631f023e8c9908b7b13b6449c8918f472b2647a49c98dc72b3a4f3c2e98deeac1321ac62584592c1e0e6c1ce8f932c12085410894a913b64c5c5bd91231e8e449cad14f6f90ce4f54b718b651b2e36447bf8d9926464b64310886d1a1235cc9d28fd720322ed456e964517ea3a5453195d910d6312430b861f265a3e8c5e58b7b224e564c7b78bb510ce5b8c6cb8d911efe4f5468493a510da35cc7eb95d910d64cb45e590192c8a187c96c86211f462dec89395930c2e31245b28d99264657bc74a902b15ba2fd4531932113b6448c7a391e9272639f4b95937117a653b49099613287d3dbe5278e9f2c4a5b3cb7c9515287e57047b756e3a7aa21b468488b31ae64e947eb90191cfe3a5481588670da2202c56e964517ea298cb718a4f1d3e589487c8f73186e2d947e48c4b2b0e36543379281220a4544a8a92bd1be6219c43584590b3209f440590f11efa5ab412f8d309be74edc97b8ab31a8e37ccb26965b23ca18947f18ac92dfd561e4368fd71f9221ac22c8c4b1d2a4b649ea8f7316ca30dcb718a4f1d3e58942cc8d091ae64e9480c8e7f2056219c368880b176a2b74b228bf514c6561c4368fd71f9221ac22c8c4b1d2a4b649ea8f7316ca5b8c68488b31ae64e9413e9019176a219c56e964521e23df4310875d0ebe487c61b8a4f1d3e58942cc902b17ea298c8b891cf2ee636848288b7b1f064ef49159127220a4a04b678d472a2a36b4b268d8eab0f4edc310942d0c3e12cc9e98ab32d9e5be4a8a92bd2b0e2dec290977328a219b48e3925d295e54d486489cb283637ec3e787d117963c1c3548dad2c9a56c47848e371ba641e49f593d91fd2276c9778f3cab0f3a545b29645149e3a7cb128a63274a219c368886d1ae6202c9db96cf2a2a4af49e9861f285a188490f8c370b3240645fa94532b0e383470b8e9b149e3a7cb12902b14c6506a74dd2131d36111c92e92891b4249148e7926c9d3721b422c827d254a0e741cd8f9320322ed489484c909a235cc9d2886710162fd489694ed23ca4de462d8c5d1f6a3a6c1e583fd241a5bc470e81e70422581c9c9927102025cac7ff8fef26e239cc5e9960b1f61561eb479211287e561a79ecbb51e7a4de443394ed23ca2f4c90895b525ea56ea7e4ce9525b24f547b98b65186e5b8c5278e9f2c4a16644368d091ae64e947eb90191cfe219c4058bb515ba59145fa8a630c3e3e043ab8fc90c2e4cb476186212d9e5be45e5921f1f4654545bd92bd28a644a479e95e7189256749e68793238e5d62af3d1e51b8e484c9c995e7287d3dce74a96e3149e3a7cb1293d510da34246b993a51fae09f480c8e7f25b2219c368880b176a2b74b228bf514c610f4aec886b1892185c310861f265a3e8c55996cf2df22d9492f8bcb16f65454893945322523cf47b98d9b1b2a37ac7bf943f23d23dba7b9cb7b16ca2ed456e8bf527fe50fc90994ed17a656d49c98e7d2e563dcc8a99525254651a27b7d2131edd5b8e9ea886d1a12132426888b31ae64e947eb827d1cfe4b6443386d110162b741018035088a3da4b7192d910ce21b46848d73274a1b447eb88b327aa09f42228f690c3e18845b2942d1016185c2cc84c909a240645da8add2c8a2fd474a8a631f024cb49908fa31796276c5bd9123224e5b3ca8a945322523cf481b8867265a2f2c80c96450da221b413e84451ed2187c3108fa316f6449c5da8b650c2e3a5453191232d9e5454a2991291e7a50b45598035040616644058bf52bb231249d38d9b1b2a53247bf87cf0fa247a44e58f2f272643fc7508e7d2e56481ca7853a790da4e9c5da8b6514c6448cb67951528a644a4433932d17964ffc7e68867265a2f2c5b28bb51b26584ca1f921329da5b9c5e993931cfa5cac9b894fb21de48ec0c04fcd9c1a385c7e695c124264e4ca768e7d2e562f4c9b894fb21e652ea81bcc371d86487c9e791e51b8e484c9c991e929724ffcb09943eadc721acaec84592c1e0e6c1ce8f932c125b8c337903725ed5b8e436827d006a111443386d10c3e18844358211262e2d94b2286171d2a298c10a89db22465b3ca8a92bd1c86576461b8459189650b4aa6859920322fd4b7188670c2e3a5453196cf2a2a30dc30f86210b32364cb4792111d2e5dcc8e3925d0b9a545a74bcb7b1dd95b8e70696e32ee63a5c2e6925cadc75b8c5638f7527fe06fc6a88fe4adc73f345bd96e2a06f37cc9d856e3ac9a561e90991e4a62f316c62e8fb526520ff498b95869ddb2d94b2292bd20322fd4a2991e52426584ca1f560b8dea2f2a9e7cc492b3a4f343c98def0b9a3daa7e6d1232c2650fa91dc3bb29c1)) (q (ReplayFast.packedGroup 6 0x4e9401a820306a63e3421395c5286e4222ab2c86910da058c01a820306a645d4ab2886510d2405443696a50496058c222803504060d4c7c693591a1a0e4409095a51fea3c040c0909f1e8a35c469c86091a0235240d481ad28da450416795bf05a2340c8ea8d82aacb524c6865321a642216a8b5c86d0c2e470c430543790d2092c222806d060250dc7654fd790da2b74b228bf51d2a298c433880b1fae21745288203006a11140b19505253a43d48b59565274a557461b954b203209f47b493ed1ef237e493d86171a4621ac62488611f023b0cb1380a31f26276c6a591232d9e5454a7f8b7b2c5a2d947ff9453058a272c8f291ed29d25a0aaa5c61f2a964edc96c88650e8e3a5429088671fae45acab293a52aba30dc41c883710da21742228035253a43d40b1820314a21b444058add17ea298c72b886b1896557ca2d90f9220a399c6918d21251a3fd454d911920724b7480191ad240a445c72194b32a2a54e49aa948f16ca52c49b6971f25b5399e7eb885d2aca4e9472b886b10da49ec1418f932c4e399a72bd54b276e4b6443287471d2a14844338fd722d655949d2955d186e21b442e8445006a4a7487a8163040641b4528880b15ba59145fa8a631f02185c761975f230e21845598b65248a589c05180ab13b6448caa896cf2a2a44e4792927b1892395c90389cb2d293c9643287e11f1a0a0c76e91ff2072390ca1a91e0aabb21b442e816329265574b239626aa974edc96c88650e8e3a542909565274a45ac4368fd710ba111401a929d02c6080c52888670da22b745fa8a630ebe1d5c3ae954b1e4a21ac62592451f1a46b4914945b24ee378c87c8b65220a353c436885d02c6080ca828445006a524c81796471f6d353e61b8d0d1a424a3454d91192072481488b95151a9e3a5453190f9240a545488b88650e8e14845fa8653239247848fd92111cae4ab4b314d4f9c862acc8f09355239a484490392db8df2395a686c283006a3b2c68692daa76f1fdcab2d16b10da3f5c42e8445006a4a740b1820320da541452892d910ce2b74b228bf51d2a298cab28c37276e406413e93ed0c2e188430f886127a62d946a784d109924c5c43688671fae21740b182032a0a111401a906d253a45ac9db93ed25b2188430f8d4f099213445b2861715664064ab28c3714a22ed456e964517ea3a54531932d26423e8c5e589db16f653ec8919551224e564cb6793792a2a514cb7b974d240e272cb4a531790d6312c22c960f07360e747c99275042a08444ed931722465544b679515257a3bb4368874728a23e2439a4eed96f6514c77691e5201e5bd26a7c86d02c6111413e8f690da250b4aa68f792b3649ec6fc8d2310d63e4c9968d4f1a9635346898ffea7db21b426993eca76f55948b5886d1fae21742228035253a43d40b1820320da541496c88670da2202c4328747276e21b40b1844509a65014adc90671f1a57129dbd3b710ce21943af875d0c425dca9dbd3b70c4250b430f886127a65dccac094511b1619b492e921925ba57e4a5787352a6a486c8638df72762085ca54873b099237ec87b931b228a1f5aab2d16b10da3f5c42e8445006a4a740b1820320da541496c88670da2524c81783ad076655948e086d110161d1c7d1925f0da21d7c3ae9773248a38447388ecb27ed497e9db86210c3e21849e9977328a2362c3368735243643249fb8f07084641ca8e0c86504fa57648e08f6922c6185c43584d1099250b4aa984532aba4f4caa6925f29c23ffc70582a9054a01fc18f8d1d252634fc82e4fa38c42187c7d1516b90da3f5c42e816310d2524c8b593a52c8e589caae516b9fae217443494932aca080c43681632a0a111452892d910ce1b444058add2c8a3a548b58e190c42510c720827d1d5e45a46e28e731ffd39065318a9b1c82219c368880b17ea21945bc8747224e59dc88292052a2a4bb44338bf52c9221ac6258b6528a63422976d3b70c3e584cbb99451240e2d94a90964d10d6312c684516b9fae217443494932aca3a54531820310da058c54d8e411872111401a929d20da541452892d910ce1b445da8add2c8a2fd48b5901904fa5764990886b1892276c891955127a6185cb09920510c2481ca8a91c316ca4abc6d6964d09a2132497688670da22d94310886d17ea3a5487896491db64c145bd85632426479462d8c5d26c60ebc3c0860d25fa36ac7b552eda85a554caa68bcb29f6564c8f493931b8e316c62e936325da10241d787830f0e01fc7f294eb1a8a4a528b5ca6315363904434886d10ba058c2228a5110ce1b444058bf510ca2de43a39677220a4814a8a911722d654545bc8865176a219c5fa964910d6312c5b294531a1233d4b45943d27fe53a490692ad2e3e5b6c90996af0c2e496c55993932a9238728b5d3b70c42187cb098fd52ee651449038b6525ba548439a964d10d6312c8b58d0919ea41bab23c86d015202acb234d0990d23c6c61c91e524265c7c807943f239a185c559556590da0e34ab24fd7a5b2219c368880b176a21b456e964517ea3a545318fd7203234249d28d7327aa5b8c6cb8d911c32366431093231efe2d947b78c371cfe293c74f9625278a3a545318e7f149e3a7cb1290f91ede30dc43393d52dc62d946cb8d911efe366499192d90c4221b46848d73274a3f5c80c902b176a2b74b228bf50ebe) (q (ReplayFast.packedGroup 6 0x460461b8f20ae8f21943a385210fc236348e79746a68321b401a82031fae519c9a080db21154d060d881b302c600d4961932a9e23185c4304f0d90b621b478693d328cd3c3630b88609aef47847bd886d202a35cc9d29321176e3f5c56e8e9514c6108c2138d771e1a3a544368fd70c2e21847708f109e1b3c344369015084e108c143886d202a13242688445006a080c7eb835326823adc69292749e1b276c8918f0d0c2e2accb67886d05060a1c8ff88651f1a58642908445006a080c1a98ef91cd2158c75991711d96187c9f28d551b0219fc7398fb721493c3630b8860a40f3a5453196cf2a2a2acc625886d05060a1c5fa8ee126a22a6c8e6920716ca402277cd6452a2a44e4625886d05060a1c5bc8bf51dc24d447658c3722c204ec54d82571df247345b28f211e1a40226bbc86d05060a1c42d8d770c2e2182692cd251df24cec84351e1a02a4e94435886d1ae63dec3ab95531fae2fd47c08e9506a600d430b88611dc23c448ba8c3718924c845db964515ba298c8f089db22465b3ca8a913915663c8454d91cca86b390caac51e190da185c43093d328cd3c4643287e102c6111401a82031f1a0a1c1418ecb23fe384ca33927510b6390c29087471e224d646c6867b248a47848a3943520d93dee43690151ae64c8401a8fd706a62b744348f7b10ca469c74a852110d221b401a8fd706a61f848ba828705063c048ff8ee124ea3b2c8d18e43298e524a7bdc86b189645d454d8869176e21b4222803504060d4c74a828705063dec4ed94b713e64da48d99194a96f405c7709350a32b3acc8ca4f018c2e21828d3cfd710d2469c7eb886d202a109c101885b099213440b18f00a02f298cb919123240a545488b88691e3630e45bc886d17ea21845589017239a50fcaaa96892ec651a44e594b69ef71114434824b1ef60d4c101803528060a1c141942b19ca50548ca542b850e0d4ca018ecb00da034c07a943b285535de8ff94669e0321a422280351d663b2c0908f01030235dca60908aa02b4c844368fd715ba4054acd827d27da37e48b5927b10d63124ab296450c2e3a5453180a313b6448cb67951510da09f4894827d006a0abc98f5129ac5a2dec4308f81186e40645db803517ea2d9498f94532a5244a4bb392132c2650faacdd01510124c845db886d02c6111401a82031fae0d4c56e964517ea3a54531886516f2566c05180a925ba02ac42d89db0a421d1c8918d2324f6557c9cd82831d963fd4709900308a2115c91491ad1bc63c1c8f1886115665b3ca87964b1e4a04ec8ff9515186e390c1088c4b213a2a6c89c91f31b76525c8f090f5239a38aca58968f242250fcaaa9689278e218409d941d2d6e45ec25487cd20be4c046be8e732d6621da9e3d76328d23cdcaa88a511e12170c2e68dd3278e1fcc8294d2390ca566c051885b0e8e3a5405592dd015240544368163088a00d41018fd710d6185c4308f2520ce348c72196112665348e1a9803510ca1f84051885b22ea55043ab87470a424b7440481630406523c6dd8fc325ca348c73992f325ee4f84a8051e390b6194c8f0859f1e12478c2fb4f2590ca216c2908f8d05063c448ff867b20723c9472191471f41566e43681632b354056434916b10d221b40b18445006a080c7eb83531d2a219480a94950a421d1c8ba8f8d050e0a0c9ac90b91bc63de405180a925ba591ca49812103024d3414388650a425b447928860a69b21ac9a888610ca64d327bcc86d02c6566aa4ac86d02c6216c051959aa64321b40b18445006a3f5c1a986d12642525413e8f6927da185c7bc93a509a213249e992e505fe470c05480ab03da3f0c884886d04fa00d498f82c7059211141a992c9222a50b4aa6932d2c1e349c7d55109a33221aa8e1c20321113de6a4a932127da185c430886d02c6111413e8f690da2202c01a82031fae0d4c7bc8df9238649ecb13900308be21ac05180a925ba02ac42d9541265a20dc98f92e51f86584416382a9054a39cc17e82f905ee348c81c9109271a51e497981811c8649cc3a195a925f63aa471287cf1bfe3b4c8e5532da85a4cb4aa6931f25ca0aa415282f905ee0c9aa4ad321006a080c7eb835310da2194a4a9449274a34349d28d731f4621ac30b88610e8e1b444058163088a00d410183531f1a0a1c1418423084e571486a96191c6647fc9c790891d6e1b8c2b192b71aaa0bfc68f91711f6e0a5ca16930128625114a4c4d0da5ca0bfc84495c50d461a949f2544990ca52543a38521264221b40b18445006a3f5c1a9944910ca52543a38e950a424c84368880b10da058c1018fd706a63e3414382831a1a452c1ce8ff5200646b49148de3286e028c96e95c5269220dc41c86e30e721b9430b88612c9647fc72192b7258e47846e68ddb0fe64c2c980543790da058cacd5449a4f6419ca24886b20065594aa086171f4645d405180a925ba02ac4308837286e058c10192e52c2239cc81c92fb1c865632a1bd29d1a463f0a8a5c86d0406058c7eb8353292a21947c68d0d1c260a0c14387471d2a1484990803510d6461c78892450cf655940518f5510c23c948ff8fa12072390c8a34f5590ca21ac3f087570ca620947aa914aaacb21b4b13861710c15256436885b0146185c430821527a649d2990c0351fae0d4c74a886926425254434803506a621b4432956522ea) (ReplayFast.packedGroup 6 0x47fc5598fd710d2092c7c68b7906a62fd45e58f491dc23b2c8148e132016365c709964515ba3a545319015149e3a7c42e902b2c1a5b3ca8a91391566218461c886910ca58643a38fd717ea08540438a9b285221ac62496c72a3e4a5c33d8bb71b222d946eb4d9793b65544acc95552ea6365c54d8edd1896496c9c98b652801365eb229139187221a443296190e8e21745fa8e9514c621ac62496c72a3e4a5c33d8bb71b222d9454d8dd69dbb2194b0c87470a42547c76e95211b2e3f3c92294bf006e475a6ebd3231bad3b56432886d05060a1c2698ed5266a218276ad6d11daa21aaa45c86d05063f5ca4592a70c2e3b84430548ba02a522c4048add1d2a298c52789dd2aa2216c4368283050e3f5c69e861710c256648ff82152a1a491c6c286d72baa21ac7708087264e3b2a6c2ca9b16f23a5442e902b14c6293c74f960d21f24544a8a955510c208544368287050647fc5599645227221945fa971d1dc2021c7659429189252d45db8b652a8952d643587e10eae218442e85990da252d48c393f91b0a41749f291cf253e147c9fa8fc725424cdc7064d3d90b621b426993a0a91721b41418fd729164a9c30b8ee110c1522e61c88692c8a2b7474a901510ba40ac5318a4f1d3e583487c89dd2aa24544a8a913910b6492c4368283050e2de47eb8bf5291634f4268861710c22accacc950d2aaa2a6c86f89cb21f64eeca798de126f25da45db951d2b864e4c6a195632bfd437e1008b79149e3a7cb0690f913ba55448a895152aaa216c430821510da0a1c14191ff156621a4b528c39249621945fa90df010e4d4c9b08ecb28523124a7794f31396551abb4d55115663cdc4328bf52ed221ac6258b6524b65cfcb74550da3fe543269ed3a110b5388e711886aa91721b47eb8869202a217442d8283050e233443284d3071a391c77d95c71fea522c69e8e4310c235b472384d32d4a3a5476a8f8510d63db4abe91031c560d84b6650159fae0d4c4368203006a11140b1901509a213247bd827d28ce07bc0f686171f863abc98f546790da3dec0b18445006a080c7eb835328ce54148364eaf8596218401a8eaf10c204b408e91891a6e0602757ceaf1dce430c037807f258303fc960506da0da09f47489086a8cf3f5c30b88611dc22b7474a8a6328ce276cb9196431fae080c4368445202a4e946b98f7b02c64c8426884c904fa34e430b96552a2a2edca9491992a5221b47eb80351ef609f40b1844504064c8480a84d1099234e498f907d0c2e21842cc88091d2a1484157960f273640a443592e52c2239cc93a93dd1c861734b725199a3325914b168b7b10da058c222827d1ed240645fa886b18923e04aa98b65211e2f2ca298c371e92564c7f055299ef63f5c101803510da111480a93a51ae6058c99084d1099209f469c94670c2e218498f952915ba3a5453189db2e46590cb2a951515662edcb22886d006a09f4222931f267e0ac4b168b7b05963a54891901904062fd49c78d5f15364734a1f955528c655ecaec8c371db2312cbb38b6524253b6670785991012187c77a90810c424f9476c8e730f124deaabdd6452c5a2dec4368163088a09f47b48bf510d63124aa98b65211e4022a33c86d1ef63f5c77b861710c2519c0d996109a7300d41a988691a7255ec678806f213603fc069507d90da216c30b886127a6519a69cc869049655ec75781250302067469c907d24e13dee436901526422edc0b18445006a080c7eb835315ba21947bd80a301524b740f781ed10b614843a3929d1d2a40ac05189db2246219442d81ed03de02ac96e80a916f221b426484d11ae64e940b18445006a0d4cb228bf514c6272ca36939b26a245d49d2886d1ae6134426480a9015607bc051885b13b64d449cd8e9522464b740b1803506a6298c2118ecb21b633a430b886115665b3c77c5175a54a45d430b96cf2a2a44e471680a32006185c40480ab01524e6c432885b0e8e14840b1803506a61d5c1e983d71f864b9498f8d11213a51dc7398fad26021e348514e2d98962d947e18e2d1c2651dc8f690ff1a8e402431092e6a8db3a5481580a313b6448c432885b0e8e14840f780ab01522de44368d73274a058c01a820306a659145fa8a6310d631243f096d12d9e2d947e19515227251b43ab955319d245d498f8e2d2012530caf6529daa0a41b494e901d10da294426484d11ae64e94765949310d230dc74a89db22462a6c5319723240a445c7aa8bf510da436c5e58f492b264de4a8a955116f241ec30b92071f022d94b9c501d9f86407468f806f211a527c9658d0e9ef721b422280351ef6058c6bb92cd1fad41ee30b88609eab21b486d885b17ea21ac6248f551f02218455991cd1e414d4601a835310d245d454d8869049621b49cd8163088a00d410183531d2a0a0c765935128da048483d8c4b1fe246a480b4ce999d24e94432861f0a421f846c6874725ba3e34b0c94bf239e17447b58e37234640caa36cce910ca1114434824b22ea048481491a328da3e340c08d591a0a586470c951e9ef7591456e8e9514c63dec8f08d771e1a3c449a089db2e46219430b96432caa545489c9123156621b480a84c909a235cc9d29321176e00d41018fd706a62fd48438eb3271e2a6c8e693d30c3e188493a94511c86084470f974718964b948c08e7322da4ef28c0c86d2586))))) (q (q (q (ReplayFast.packedGroup 6 0x414274cc85b0c3e219431094512a6621ac43688611fae4d2c7ea93d30c3e219431094511d2a216c56e8a63202a293c74f885d20565834b6795152df254bc7eb8e991eb24b9ca578b6515365d8a9a5cee125864a9a7eac61710c23f5443684d32a5e3f5c310956d10d64d2c43686212ada21ac1cc88650c3e51443fb87410a424ef470a867f235a3b84ae9534b90b64e8487292c3254d3f569e98fd4a95f2194a288b7914c6293c74f885d205658349de94af220a2edc9a54fd59d2a40545318a4f1d3e2174815960d2df22b74a978fd71faa2184770886d240a4e849538e1525864f94b0a886aa40b3f5443283530c3e1884a2888611dc23d245598e9514c6293c74f885d2056583487c8a9b240a545488b92470b321d045bc886d17ea216c4ed95332aa221ac62592c3254e49e4b35843d088e3c0c61b8f0520063c5401b95f721e24e6c99595a91c1e39cc9f2928916ca0a7c33f8bb72eca33ec789934b2d5e570c6d89379272653548874fd590c21b5c40493a52baa21ac259886d2586312c0f38ee115663a545318a4f1d3e2174815960d21f22a6c9029515222e21943a08b7906a62fd430f86211faa514488296512e3e2d94aaa921322165d8c043938129be50a47038e0f0056420c9f292e11a2e52bc61b8d5f28865db2bb1cb791d2a40ac5318e9f2c1a4414b8f921321f24814a8a9555222e378436b8809274a5754625886b10da22cc559886110ca1d045fa885b19fa148492294af0cfe2edc8d6951d1dde570c61b939326f25d8cb9597132bfd54be30b952eadaf3a144e596d6aa5f54bc42d9691274a21b414182871fae2184ae38ee1254d5986b308fbcaa5f185c43682832a5e4a9c7eb8ee110c15d4e5bc8bf5287e5554ba9925b272647a47e28b65242554be30b952f187221a4b4893a510da0a0c1438f8d16f2219474a8a63202a293c74f885d205658347eb8add2c8a2fd44308ab32df25b3c8ff95c72a2a59ac4ed91392aa2566454d8f372aaa3b2c74a8ee12e0d3b2eb8e8ee1266a3b2c709952110d6312c78d8ea31a2a4afc9dd552f8c2e405442e8e952d2220e441b93a510da0a0c1438f8d16f2298c5278e9f205658347eb8add2c8a218455996cf23fe571ca8a966b13b644e4aa8959915365554a9788650a423e34a9996cb10d554beb8e8ee11d96384ca90886b0fee21b47708ecb1d2a40ac79b88650e8e14841438f8d16f22fd49cd813b1fea400c91491ad1e123c1c6f1879b291654bc6258c3728d24de49dd94f32e024e4c6e3972d29ce3a145b29712aa4321943a385212a424a5c33d91469e0721943a385211e06473ca4b856327c95c1e7c6953310d621943a3852110da0a1c765939b1c263fd48018f03248a525cb8391f2ad9721943a3886d050e3e347708ecb2736384c7fa9003235a3c0c37c96caa91721ac1c28287050647fc77084b31d963a2c1d992b6ad2321b41418fd70c2e2184b488ee1254d5a46b228add1d2a298c80a8a4f1d3e2174815960d0c2e5b3ca8a913910c25a444328f8d291658643a3852116f23f5c4368ed521b654cc2b189cb10d645c42598d8129163e3476a953310d621b486d856310ca148426983991fea400c78193e49b032d9430f93e51b024d14a57867f1ce646b4b63901510ba21b4b408fd6ad8f30dc5db8e9514c63a7cb0696cf2a2a44146a39555189621ac559886110da0a1c1a98bf51dc25b1c765939b13b604ec8b08d570626540cb649547220252aab40c287050647fc74a8ee124293b56b228add1d2a298c80a8a4f1d3e2174815960d0c2e5b3ca8a913910da0a1c141886123fe5be4b488f8d29162de47eb8bf51dc23b2c7098ed5242a30dcb4096c713b656648bd8c4b2c363a5480a885d1f1a522cb48886d1fae185c4308ee11d96384c143828323fe485456e88652c32298c5278e9f20565834b7c96cf2c8a545489c8ed5186e5a048bd939b2d8e166440487470a421b44a9a977321aa19b43ae91c724324974372873b219250b46fd8df71e0e56c48b09003084641847a6922123dd586e5db8b65201145ee43296190e8e14843ab87e12a424a5c3cd878d248a52fc8e785fb0b9e37bab40c86517ea21ac6248fa31f0254465db8f20a42b3b2c70988650e8e14841438f8d06a6092c814900b1dba21ac259813b256e48541d9951123593b564368fd70c2e21847708ecb1c263d24b228add1d2a298c80a8a4f1d3e2174815960d2d9e545489c8287050647fc55996910b3220244328f8d291658643a3852116f22fd426996b71e563b5416d91db1e1612ac7c88ff5237e3d348a18c371536276c10b848520060814aa89599217252cc79b95551e0e2d94b40886b189645ec228961b289a36745db942728f25dcc1808d65238e4b8c986568190ca1d1c2909681228f49148a3569190da0a0c7eb9691254e185c7708860ad233f5c434948b1f1a4054527885d15ba3a5476a86171b2e54cc435969110da5b1c7eb569193b62de474a8a631d3e40acb0696cf2a2a3e3443289cb220a351caaa88692a6621ac78d886d070a312cb229139050e0a0c43091ff156630e43a3852117ea3b842598ecb1c26402c09d8a9b277a33f433f93bb29e65d8c8d68de1176e5a448f69768ad8f218410a8ee1010e50a47654d97ac8a2b7474a8a63202a293c74f885d20565834b679515227221b4143828310c2) (ReplayFast.packedGroup 6 0x4f929f5ce951fae405442e952f1d3221b4430934b1dc22b745318a4f1d3e40acb0696cf2a2a591489c96ef2d0e5a8c8cf8b651c1e21b4b518447202a2174b4388690b32591456e8e9514c6293c74f902b2c1a5b3ca8a91391fae3a64430934b2a5e2de45fa9009176e4fac9d28f5121e24c1a9f5d6452272362a8cfc86d25864e6c7038f511c264e948bd8c4b10da111c9cd8f51274a362ab51d68710d230dcb77964515ba3a545319015149e3a7c42e902b2c1a5b3ca8a91391fae3a644308ee110da4d2cb7c8ab325863d245e5952f16f22fd493c84d109925a8c4368861269649e49d288692c8a3a545318a4f1d3e2174815960d2d9e545489c8ab316f20d4c5fa919f16ca4fac015933f1db24cf4808829b189633eca96943f271640244ed8bb7010e038c17b82f921b14e2e0158b792aaa21b49a592790992134461b835317ea2d9499e829b242640245db82ff2716422454d8d6b04024afc99493bb1b694fae436885d10c24d2c93c93a51d2a298c5278e9f20565834b6795151dc212cc96191ff1c0e384c09d917b27d633fc4ed959899ff2d9443692c310c24d2c93c84211dc2381c43293a52c8a44e45bc835317ea312c8048bb719fe091417f82f705f21b444328747189621b496191ff26963b8470392b70276384c29088691012591489c84b306a618846c594512ee61f3c3e891ad2a6a43543ae91c71e0e1b94a168dfb1d16509c69a8d1b23de56c491092f899ff218409d8e130a4212cc67f8fff0c421d1c43494512ee648a48d6875d238e56fc78392531d15467e432886d10c24d2c93c93a5186e21a4b228e9514c6293c74f885d20565834b67951522723b842598b7906a62fd495290f12736383c015933f1db24204625919ead47216c4ee8215010e5544acc8a9b204a50a4aaa97191e6e381c84196a31d2a298c5278e9f10ba40acb0695992aa221b44308ee12586085404394291c0e420c7a48bcb2c8a3a5453196cf2a2a44e45bc95552e324d2c93c84c909a22fd45b2933d28024e4c7da8c4b27a658ba7dacc3710d240246e38bb71f6a357c17f82f923f95a8e9528451268e51a49dd970127265a8c9e990dcad47312c6e396a31abd45ee432852110d245ec6c6970aad0f5bbc7eb8e9910c23b8443692c32a5e405456e843d2d0e21b4430843d1dc24b0c777885b042a021ca1496a91c0d5a1eb43886d10c24d2c21e9279274a0e1412596451d2a298c5278e9f10ba40acb0696cf2a2a44e477084b325863d245e58b7910ca0d4c5fa85211e4247fc7038e13201604ec54d93eb13b65544acc95552e3234ec9c98e231b1a5c2c76e568790b6085404394292d52381ab85c6a527c934ee5bc955516ca5002777c86d10c24d2c21e9279274a3bbc77084b32586217474a8d3a9e4310f4b544d3b90ca1d1c2908385087a092c1a993d30c3e1884a2891ad1e0e4cf4703900b02764adc76e83b31d155bbeb228add1d2a298c80a8a4f1d3e2174815960d2d9e545489c8fd71d32218477084b310da4d2cb7c8ab325863d245e5952f16f221945fa90030fc23bbc6258869186e5bbc2238443087234ec43696ef088e405442e952f1fae3a64430934b20063bbc4348599186e3a5443287e11896591456e8a63149e3a7c815960d2d9e545489c8ee12df22de41a98bf521e24e6cad48e0f00564cfc7398b65053e33ec9838bb720123c84b85943e9a773d4469d886d10c24d2c8018eef1d2a21943f08c4b2c8a298c5278e9f10ba40acb0696cf2a2a44e477084b325863d449d29687042a021ca148e07267e420c071943904ae54b4a1f8d8aad0f4e9443287e11896298c5278e9f10ba40acb0696cf2a2a276cacc8d8a9a77134442d89dd042a021caa8959915364094a148d3b1e6e5554b8c93471c0e51a484193bb1dce5c049c98dc72d0e357a983d25d27c9362e434859916f221945fa861f0c42362c5db8b652011362e9448d8b2ee55bbea97886d1fae3a64430934b20063bbc61b88691d2a21943f08c4b2c8a2b745319015149e3a7c42e902b2c1a5b3ca8a91391dc25be47a48bcb16f22fd4952939b2dde21b44308ee120064a949cd933f0056383c878934b1dde30dc4348e9510ca1f84625964514c6293c74f885d20565834b679515227212cc5bc835317ea467c84056ef90b6277484195512b322a6caaa971916ca4cf4a00900927262edc6e382f705f25bba8cfce73048a2d9414d945319f654b4a1f900924262edc36886210c3e4f9417b82f928a2467c98389cb2dde540c4ed96fb1b693a6630b886d1d323f5c4308e1510c221b474c934b1fad385643596151dc24a9c70a93e49d333a64434952f10da3f54269975c9fab185c4368e9910d254bc7eb88611faa405474c8fd72a5e2b74ab64fd5a72a0e3c941556d90da591474a8a63149e3a7c42e902b2c1a5b3ca8a913910d25a9454d956d24963f52812c08720493f5643684d1274a293c74f885d20565834b6795151566218443486d716f22fd43108fd513ba517c8e889cb1e6e555483f94f327763784bb48bb7229a570c9c997771c4555b69d2886910b63f5643285210e8221b430f862128a254cc9de886b0cfe46b47774e998c2e3a647eb886d1faa2184310956d269621aa7eac86d1d32134c7ea93d31eb151bea3788649d33185c7ea886d10c23a6410a93d31de1414642e87cf0c0e)) (q (ReplayFast.packedGroup 6 0x4e944348c372c8a3a548158a6321f24544a8a913916f25554b8e886110ca028c42d87470a424b745fa886b18964b0c7c994291c564684793865b153634ec9c98dc726da1f446c54e2390c2219474c80a310b61d1c74a80ab0152405442e8fd710da40a471192010c3e506442d886d1f1a0a0ca9092a71c863fe2a0cd5d705b245fca0c862128a148067118e99015202ac43690291fae5a94a5a8f4917963a5480a8a63149e3a7c42e902b2c1a5be4430964515ba43e405189db2aa24544a8a913910ca216c3a3852125ba21ac62592c326963e4caeb8ff91fea04ec7c68e430422085c80191ad24523c24a478f071bc648046d9948b26464dd4ba94e23a96a218474c80a310b6405442e8fd710da2b749d288b31c4652fcb408d969c4707bc43688b3274a591474a885d2056298c5278e9f2c1a43e405189db2aa24544a8a91392b322de4aaa971d10c2216c0548bf510d62a6c69d93931c46485477754b590ca3a64051885b0a4252d4b0a87e11b1a4f92a5ace99014621847eb94b50dae2194051885b0e8e4b749d2872b0d461a949f254b590ca216c290886b23d702a4055886d2736028c42d92dd10ca4b0c9a58f9323fe4ccc7fa8e131c86400c9aa853f0df247aa74cc6171d323f5ca5a82db10da134c432968710d61f84624952f202a2b744308ee1266a06d443487572e32476c9be8177224a38dc7c891851e0e1fc485e571990da218499a88691f02591474a8a63149e3a7c42e902b2c1a5b3ca8a9139186e3d245e58b7917ea276cacc95552e322d949bc954fa42644dc74a8a6313b655444368861266a30dc5598b7910ca3a7c815960d17ea2a6c79b940127263a74aa78fdd2c6e408462f920b29ce272c67e973f1d0a4da4af794f4a96b185cb438c4910d63f5c74c8e9514c640545278e9f10ba40acb068add2c8a2fd4b679515227252d454d88691f0230dc74f902b2c1a5b3ca8a8f4917962de45b29453220a351ca009719205952d6a5a964515ba3a545319015149e3a7c42e902b2c1a5b3ca8a913915662184b43886b18923a64a978b791fae0d4c4368bf504965bac7eb824b296a591456e8e9514c640545278e9f10ba40acb0696cf2a2a44e4430968718923a647a48bcb2a5e2de41a9886d17ea4b8442d89dd24965664aaa97192e960e3ca118a632aa240ac5598a9b16f23a7cb0696cf2a2a5554430886d16ca576ca00952d272639f49dd574b90c23f5ca9794b525055bae61c96eb10da3b84432861f0e8e4a0c82182d922fe50643109450add72774aa895991536555479b8b652bb6484cb75910b2e962edcb3c8db4a5c321ac3ab885d0b3221b421e8ee11d2a21943f083530a425504a5f883725c248fc9419043006e0b648bf91a51e0e48748288eb90d823dc2a5ad64515ba3a545319015149e3a7c42e902b2c1a5b3ca8a91392df22184b438c4910d63f5c74c8f4917962de45fa93a5296a4e94b228add1d2a298c80a8a4f1d3e2174815960d2d9e545489c8fd71d322184b43886b189254bc43694bf10b6277492582152b324094aa28c392e5a2de45278e9f2c1a5b3ca8a955510da13242688ab310c221945fa820103d23d5c9b094ef2b3e53cab96d3d31de152d64348c371f0254444ee95512b322a6caaa97191b8e4e4c5b29400aa2321a47c08c3710ca2fd47d19510aa8b3f5c74c8add202a2174436952f2d0e21ac43093a5297e277442d8087042a55147a48bcb2c8a3a545318a4f1d3e2174815960d2d9e545489c8b792b325554b8c8a9b2aa24e945598861189221945fa924703d252d2aa2d3d31de152d6a5a8bb716ca5512a5fc8650fc2187c2908d8d248a4b8401b94bf0d4a4f92b43c6172d0d4eee5bc8e9f2c1a43e4aa891512a2a555454d8f3728d253cc9dd970127265cb4b6b94e6ad0f3f5c74c8f492a5e2de44328e9514c640545278e9f10ba40acb06886d15ba59145fa886115665b3c9a5951522725a1c26993350732476c785927910d230dc4048a9b2b7a3c5442d89db1c861484aa895991e122d9479b95552a0e312ca268bb72a7e3624432885b0e8e3a549fc953f28a2170c2b19496ad0f591456e8e9514c640545278e9f10ba40acb0696cf2a2a44e47eb8e9910c23b84436934b15664b0c7a48bcb16f20d4c5fa968710d230dcb5184430872420c80a885d1d2a298c5278e9f2056583456e919f220a351a8cfc86110da3f5c74c934b2d46467c20c8f4d153608045e58e95202a5bbcb438b652c8a2b745318a4f1d3e2174815960d2d9e545489c8b7928a65be47a4844308ae5c5c4328521088e21a461b8bf52426500c707953f176e40246258d8d27c9500e56e8a631d3e40acb0696cf2a2a2de4a2988650a4221b422188091566218496191ff2b8e59ac4ed8f092aa250049c9935d2a0e312a841c85b13ba085404395512b322a6c81294291e6e5554b8c8e071c1e00ac84194031012312c3ab861f23763bd4ace87ff274a4e82a01d40308ae59eaa01d347280651a4ba88dc6a8074ca46af8201280554fe43485992a7e4c1aa83c7570f1e46ea9aed37916f221946e3972d26525c4ca73935d2a0d467e80a885d1d2a298c5278e9f2056583456e919f220a351a8cfc8651d2a1484b5196872dde591456e8a63202a293c74f885d20565834b67951522723f5c74c88611dc221b49a5952f233e383c9f58c4b1b1a) (ReplayFast.packedGroup 6 0x410c61b8353259251cc5b2964d2aa23e0455990691d0e3f8c5db8fc51bc25d7c6e3952527263d9470e4e079fea31247eb901510ba3a64a30886115ba3a545318a4f1d3e40acb0696cf2a2a216c4ed95992e82591495787571f022024559886d04fa40645fa8e0728c21d5caa98839106e3a544048ff527a6216c3a18c491fae405442e8e9910c22b745318a4f1d3e40acb0696cf2a2a276cacc97411f021664436827d06a62fd47708dfd254e4e5483395bd266630dc9ed91bb1c862d9473987ab0f5a1ecc9488cef2a5a3c9c7548563260e3f42703cee11bfa4a9c9ca95bd186e4a2c78b93d916ca5934a778fe31396551a793ce9510b651843ab901510ba554c41c8b65186e20dc3a18ff518923f5c5318a4f1d3e40acb068f810b322fd429c922f1e4e158c7439307176d3fd67eb901510ba3a64a30886115ba3a545318a4f1d3e40acb0696cf2a2a216c4ed95992e821d5c404861f10da09f422c95f71fea0e6c770934b1c0e49e470791bb1dea1e243ff93d31f261d5c4048e951dc24d2c7038d292cd64cfca8391bb1eee1e147844ff590da11649a58ff4ae8359149578757101221b413e901906a64e94459955316ca3b84ba093a51dc221b4aec949b083a3b649cd549b8eae12cc12f886d08b21664404827d06a64a949ed91bb1ce61e243d992910ffe33bc1f3949b28e15d066249741186e092c21e91f72bb648fc99792c9205237f48b182a923fe0a948058e0b00fe504ca1c954d0ffd5d063ab95531e9259347c08bf529de5d049098bb71f462deaa30c6171d3221ac436845904fa3f5c43094612bee5b7c1cd8f9327963bdc9a595c6a8e751cc94292f12a594f2e4368e9910d6116413e946110c23f5c9e5934b28b94f2e74c886b2bb25b7c878901510ba37bc78b89cb16ca21b422c827d28c257dc1cd8add1d2a298c5278e9f20565834b679515156621844348599186e312c7eb835317ea3d247708e071c1e00ac98393cb15362edc9ff8ea52cbe3a1ab6fd46110c23a64435886d08b23f5c9a58ff4a6db216c9b696df25013f465db8e86a8c32b7474a8a63202a293c74f885d20565834b67951510c23a6443595d9186e21a4625886d04fa40647eb83532c8a2fd4a30944104be4b0c77084b313b656649578fd1083a0e749cd8f9300564cfc92a8b650536593415882ab16f650e4909807f1abe53ba7e8d64515ba3a545319015149e3a7c42e902b2c1a5b3ca8a8e991fae218443594612882276cacc92af0966097c43695d9189609f41a98bf51fa2495c055802b267e495477395f304fa01fc9e58e0aabe757cc19082b905562dec5b2829f20120bdc5db4fd190d611649618ee11fa2381aa30c86128c23a644368ef710d63f5c68b8ee12735345e436946101463a6468b8fd6a8c32b7480a8e991fae2184436886b08b24b0c770946101563e4c9cd8fd0a8c32184770886b2c8a3a545318a4f1d3e2174815960d2d9e54544ed9599255e216c36b93a52bb221a44048c37189621b413e901906a62fd468b90f1083a4e6cb8787ff00564cfc92a882120220a6ca968b6521020ac4b268e7316f656a490987cf0fa23f14a308de126f22acc43089cb220241fc54d94cd1eca570c8ab93932b5d345e435886109663b84961825f08b209f41a98fd124ae381c01592552796382c03f92d51a2e07a40f38ebc9d33405442e8fd710da3a544328e99014602a496e80ab10b614843a394b509a63a247c890f92da2194c43582db094e4b0c7c992a72cfa43147098ff510d23e7ca0690032d6e4d64a59955aa1f33a64054886d015652d47c884d310ca028c42d87470a42227c96e90151fae2b7443081b521f25c644328e990146216c29090f90fc23634b0a93e4ae330b6c2559719090a312424692c326963ba47fa8e430422085c22883d523423674190555baab63c2287ccb7915ba3a5480a885d2056298c5278e9f2c1a43e474c80a313b655448a895152b325554a5a8861036a21b405480ab1f22134cb22913910ca216c3a38521113e4b747eb8bf510d6312c2548e23186e453c7eb8e99296a2184435886d09a62194051885b0a4247aa8a7d71d05b64b0c9a59379229e3ba47fa848d1c86084410b84512342367419083cd18b62d94aa74e23a66a21b2a5ac6172c8a2b7474a901510ba40ac5318a4f1d3e583487c8e990146276caa891512a2a44e442d8b791fae2fd4acc9555296a5c747118869186e4adc7c08b65242633d44328e951d32028c42d8521256e1f846c68add1fae405442e8a63149e3a7c815960d13b6554443696f92b3252d4711942910c2227c96e934b10ca216c3a393d30c3e188481c91cf28a2390ca4b4cf59892371ca77939319ea5a2cb80950313965bea95bcadd1fae405442e8e9514c6293c74f902b2c1a3a6405189db2aa221b4b7c9599296a388ca148c3710d2591487c91512a2a44e45bc95552e3a2acc430886510b61d1c290889f01564b740548bf510d6312c9cd92c309664d2c7c991ff1fea40e409d92b72006114422b8e4304223c248d09559291e417c6998a9b1cea04ac7ef8e8321723e3493c8b650886484ca00939326b942e643287470a424d6485c8db31e0e378c7068e8b2542374c6be840f19e60772a14c8612c8a3a548158a6321f24544a8a91390146216c43293a52852187c3f0951122f63122a14c1ed10da))) (q (q (ReplayFast.packedGroup 6 0x573ca384fa78536415c8019229243a525c36282d50cb63e9ca6a9754aa37312c435951b26525d528dad1b521655a4e4ed885b156653b4b49956aa9ef38948fa5157a266455ca7b54d3a2aa53da820d4cb20ae0a6c739900324524104a4b94d30d8a376472195b11c1a58e494753bf88ae4efa961c86d0872114482b553fa1ca21b4142886b10c2135ca9f953b10d64b0c430553f90d20e149a59394a587439443684d7015a589c42e859910ca216c3a382851d2a187c770934b25864a0c7a69279248e111c9fc8f052a7e514470785c31b3e4e6c8ff8f14aa7754ec872886d25a6219a823c647208d3c5642d88651e2a59aca4b553b95ba2184872886d09ae02b4b138a4f1d3e3a54531885d2056583472896cf2a2a44e4433834b176e312c4358ab3050a54ec61b920d1796467416b8f4924924d2c928836513b6564c7a692792aa25664102820108725a249948a9b1f364d1c79b94692a3a2f4cbaa81b50732450a906c61f10ca1884a28886121ca21b426b80ad27a646fc90684390886111c3a0962710ba54ec4348599050a219c1a5886b25a2531491292b91f3208549548177083e106c9538eb52c724fa411f96e12096397478391d710ee42ec24f813507f641d2968ce9510c2439443684d7015a589c42e861f10ca1884a2893d30e82219c435885b0a424b44436920d10c2439426b953b050a219c43590031e2e43c49a58f50a5a351bc8e79245292e4d2cb354f17a1ca21b426b886710c202b4b13885d10ca216c290861f0c4251449e991bf0886111c3a088690b3220241a591bb1e2e56a473992d1083e3becb36966b042e3c1401b91d71b724dac8e7867f1e264ebc0378d6705ae424a6dccdb924423eba968d0e510da135c142886b10ce21849a58f50a41b4394436828510c2135c433886b269649e2a9dd0e510da0a14433886b10c2135c21e934b24f1439630d90e4a45f48bca9d511b979647a488d920d29722f4c968940aa1cb43948ee886d28c2134c74c827d1fae39b499a8ee1202a5a747b050e58c2e21828eed1dd0c2e21828eecfd710da51842698e9923ba028c872969d23b547768ee95d910b64056434880928c206d480a885d1fae21b474484d31d320d4c16d8ee12d3a4ccc8318211042e111c221843927b636747398fcb2ba611f47c890971c1e54faae9c86910da20243ab835310ba418c8dd87ad0f563a249ed8e730872110c22381b509a609f4ae993d7228655049b98877053e388401b8edf1e095a760bb81752d3a4a9a831c86d09a609f483190671f2200ac99f82ad05354776a308fd7266a21b2aeccfd710da51842698e9904fa0d4c43595d908b247747af93432c8221a4afb8447088610e495492a71c8e3ac47c9806d1c9a5bb4a7c8ee127324b1485b54f99fae518474c886110da134c13e886b26863d7c77092a6a58b03e407b80d9258a53e47f55399904e216c9cc90cca8c3185c80a94611d323f5c56e8ff510d230e4814950d10c23a545318a4f1d3e2174815960d2d9e5454b228bf513b65664957886d1dc24eb495395d9189209f421e824b29065a9480c835316ca420491f92c92876410cb26932f23fe0b1c26892a5201653fc7058b7b1c3201fc90994ef1eae073c87e50299fae3a64a308ff510d240a4a86c86d04fa0d4c91f8861042a3bdc05196a51dc24eb4a1d9043265e4a9c8ff84d12016543410090c2a053187c436843d06a609f4964923f0496420442d874329065a944308ee1275a50ec9979029254e47fc9d284d12016554c7738e0b0ec601bc03f9245277a4f946d3915f2582430a8afce4303da079c8af901e9feb2b7474a8a63202a293c74f885d20565834b67951510da5be4559886128c23a647eb8ff501463bdc10a8a9b288221847fa8215014651843ab8e991fae554c9e993a524fe4ccc8df88610eae554c9d2886d2c56107c77094a0ac570814430962b10d95106a20836f010e3124b1493e70eae2024436827d06a650fca9692c92ba233baa1fd64516ca4af454d8f8110da09f480c885d17ea3a54a1f97412c9a50ec61b94ef1fc65944a3453e793ba4f9caa895991e6e591495787571f02202480c886d17ea2d94b269473087a111c8dd8c371e2e1ecca778cef1b4a3f8aa39cb651dc221b413e901906a62fd496494731c1651a47f194ef186e4eb49979043254e5d0aa1dc86d275a4a0ab15c1751dee09f4b15836f1dc2021ca1d92a7047e0964ac28fff1b3a59bc9384ff596ca21b456e8fd7202a21745278e9928c23a544ed95991fea31247038e872516111c3ab843d1e2e20248dd87b319de4ffc61b964514c63a7c815960d2d9e545495795511f022acc80c8bf52c9a53bc8348fe2a517218477096451d2a298c74f902b2c1a5b3ca8a92af13b655447c08ab310da09f480c835317ea2d9482192c92c9a30dca3994ef1fc651a454d8f369d0f3a5480a885d28c2216c3108b650eae20247fa8823247a4f4c7038c491fae3a644308add14c6293c74f902b2c1a5b3ca8a89db2b325d047c085990c3e21b413e8bf51dc2410c61b8e87088e105c20f91bb25164ccc3d98e4319de4ffc6ba94610eae405442e8def0f561eb47934d759c1a35d4ac88fd09d0f3a64a30886d1d2a298c5fa8add1fae405480c827d13b65664b228a4f1d3e2174815960d2d9e545495788611fea31247a48ee11c0e) (ReplayFast.packedGroup 6 0x135c056962710ba16644358399095205dc0ba8ed1244e06d4142834f24a20d141b2926f0da2202c90e86a327c948764328e9510b6148443090e509ae02b4b13885d2552400c90e85990e8e0a141a79229292e1c8c82391f11c86196c81d94f72379525e954886510b614843a38737292e1ce439d8e430cb640ec6a091f520b2389478e95e4a83f3d3493c9247087a111c9fc941f251243c48dd939f26d64f4ca548efaa51321742cc886d24f210f422393f9283e21742cc93f9088e219442d87470c3e514494485631e29507e2e185c125113c569e98f14a3e3219442d85210e8e47c4a0f51bda37a0a6c7ff80371ce641446fa8f5ca4df187c937523190da135c1428399258602b4713944b087a48c41db93bea4db439443684d710d60a14a168399258602b41a7817702ea3b441a28861036a46fc91384a91d2a4aa4b13885d0b3254ec56e8a4f1d3e298c815960d1ca25b3ca8a913916f2276cacc955516ca484ca9f8bb52d1244b4432885b0a421d1c368880b18961a942b1926d249a272c01b96932c3a30dc54d87f70e6e1ce439d96e71d2a216c95488650d4a493401b856321ca21b426b886b050a50b41cc92c310c205dc0ba8ed1244e12a40da85210e8e0d3ca9d80ad0e721cecad88e9510b64aa443286a5249a00dc43090e509ae02b4b13885d0ac60a141a783450886421c0f2902724a20c646a0905cab63415c14d900308ae48a436282d1292e390cad894f720755b9e5e596e724a20d945e99133235a4aa443588610886106c7cd90871af235ec0f29077062a3af28d6d0570536404480191ad24520b5436294971bc653548778e432b62540c89b8e812c724a3c74e8c3710d22de456e8ab310c221b490b8d62a10f219442d85210e8e421c7788d651c86581c8cd9497258e38943f3858f1da550b64368177255254fc43290e5050a54ec435886109ae02b4b13885d285a0e1421e92c32556415c22b93a910ca3a5442d852121ca135c056962710ba4aa4142843d255648743a3834f0da236246c386a50ac6413c9269357292e00dc721865b053640ecb1c82d123ea38948de883726cd4ea625993a9254e47fc70893ab010a3bac8b8886510b61d1c368880b10c243940568e950c3e4f94a288f8724324d5c391873b1bce525c81d905d0cb659848f7542daa7650b4b848bcb186e54ec56e886121ca21b426b80ad2c4e293c74f8e9514c62174815960d1ca25b3ca8a913916f2276cacc955516ca484ca9f8bb52d1244b4aa88865189621ac55989cb2d262f4cada8a9b226633f46b48c5b18ba4844b89840122a64bd491c973c9ad344cc4369755221e35a45f0526f888e1884944570990ca5c249f2542d986e21b40bb8e95255254ec56e886121ca135c0569627149e3a7c531885d2056583472896cf2a2a44e45bc89db2b3255545b292132a7e2ed4b44912d10ca216c3a38285069e1b4443586a50ac649b492689cb006e5a4ca168e9514c62b7443090e510da135c0569627149e21748158b6513b656645bc92132a7e2ed443289cb2d26216c95486a5249a00dc2b1926d186e1664a9d8e9f2c1a3944b67951522725554b44912d0a421d1c14286d11016312c809926f0e4220dc41c936d1c3a44cc8878e8122aa3a2c22387cf299639cc7ae86fd0e021bdcad893549d174394142880b10c2135c056962710ba3a2c878841f2c4256a2745d0e5015a0a141a784d723560d1418b886110d612cc954886510b61484b13885d1d162d944ed885b21ca0d3c74a886109ae02b4b13885d2056293c56e8ab314c65ab48da8e7323ae358454d9503242d3a2e83b8e8b2006106c91481352bca0a6c3008fcea4df3a5442d92a910ca1a94926803710c2439443684d7015a589c42e856324da36242cc953f0e8e0a14a9d86d1101621ac93787390e76488c878841f2e1e5aaca658e732b5258cc3e795b12e42545a911d53b0da2219442d874710c2439443684d7015a589c74a885d0ac64aa4352924d006e49bc39d93d30e720a141a7886b2586488c22387cf207a55cc2e7829b26ae525c22b8efd05a256c4a7b8ef0a44754ec368886510b61d1c43090e510da135c05696271d2a217461b856325521a94936924d006e49bc39d93d30e7216642908285069e202c43592232a761cec39c8e9510b64aa443286a5249a00dc43090e510da135c056962710ba158c93685990a421d1c142834f101621ac820886121ca21b426b80ad237e589c42e8599050a0d3ca9d880b10d6110c20d91ab24a2460c12e83451ce641cc1b2958b27f9488e953904121ca21b426b886b050a4b0c43080ad189654ec5b2953f176a2b74b138a4f1d3e3a54531885d2056583472896cf2a2a44e45bc89db2b3255549099689225a404c9e991bf139655441a796f91566110c20d84b3235649441a2922315360d9418b976526524d1c83993f31c3a38fc8d4944322ad50b65e591ab24a22f4c1a28365285a1c8441b8fa7083e4e6ca6593ab1ce650baa16d0e5015a21b4142834f09ae46ac1a2836524a230dc0bb8e952552589c42e859910ca216c3a386d1101621ac39b87390e763e9c878841f273650b4b5594cb275639cc97b8dfb1dd656a46fb93c92b6236fca8b4fa7a552219442d8521189621ac436962710ba3e9c43592c3096621b40bb84430836546c10091bf25aa421c8ff81052406)) (q (ReplayFast.packedGroup 6 0x46aca19885b068a494443283650fc21484b8e886710165a4c21e95c110ca1f847308bdf17c23dfcad9830f06221c543028f3929b638447e091feab8357040da838d1c4e512c2559233237e21dc6b78fff1ce6090495394871c2202147758f3928a24c0c38a8fb0ab834394436834f10c25854af1917710b6135c056962710ba3a54954953b286621943f08e6115ba298c5278e9f20565834b67951517962de45b289db2b325c74ae088671ca24af4aaa9213176a5a2489691ab2d265d94433885b1d2a21943f085211b1a4394056834f2bc6135c1a28f332c4e21742cc93d32c72390ca54938927c95d9661c91332eca21b421e861f10b621943f085211b1a49140bb92a910c20e148709057254e47fc1eb8e111c9250d479c576598925d945598c5b18ba1ef420693d9253653b45e98e8123623a3c8a994cd1396551abb2ce9515ba2184872886d09ae02b4b1389db2b32298c52795511d3e2174815960d2d9e5454b7c8ab32d125d545e98a9b2ec95a4eb8e886710163a5443090e510da135c056962710ba54ec30f834f2bc645dc42d943310ca1f842908d8d248a46ac1a28f33255221a43ab85992b2a5a4c0da96391c8655646e75693ac2a2f2c74a8a6315ba2184872886d09ae02b4b138a4f10ba40acb8e8bb516ca0d3caf1917713b65664a198b79242654ec432885b0fc2219c4e5969317a64aa4730880b10d21d5caca93d91d3e5834b6795152b82394495e95552d1244b461b913315662a6cab19153247246c474794b91efe4ffcb4656399d2a187c42d88650fc214846c6924521ca02b4b1c93f91b7b3ce46de9336ad1b5a349ef571da1ca02b4436834f2c2a50cc43095e322ee216ca9d8e9510ca1f842908d8d09ae589c42e92a91cc22b744ed959914c6293c74f902b2c1a5b3ca8a8b792aaa46ac1a28f331ca22d9495e971d26963b847a48c49254e3e44b9f9101208645fc78393faa203202c74a886121ca21b426b80ad2c4e2174a9d885b15ba276cacc8b792426298c5278e9f20565834b6795152aaa58545e58869186e1d5c7c0959527b2272c88096fb2b415cfe87288612c2a578c7c8886d1dc24a9c9a58c4915ba3a5453184d7015a589c5278e9f10ba40acb0696cf2a2a39445b292bd069e45dc4ed959928662de4aaa971d10b654ec43287e10a4236348d583451e665544b9f904322fe3c1c9fd573f90d230dc7c090e5015a218443684d710ca2b7474a8a632c4e293c74f885d20565834b6795152df22acc7518a9b1e6d440674a902b14c6216c9ec89db15ba2acc8808a9b2e7d4fee9fd93e49f2321b477092a7047e02b41a784d723560d141b2925102ea05dc0da84ab1f2246fc7cd8ffd2286415c150848d27395856b0a90e51c7a02b443688611f32135c77b8e632aad38f6b0a8e3d10d244c4872886d015a58541a79432a263439443684d7051a4e541c88f53069e02b4ab792991cc547a68f48e8122665d548d88f572262533c7474e3d90c254ec411875710124f4c87280ad10da135c71e8efb042e3d34102962710ba59b442d966b2c2a45948df8599069e0a3436b92e9087a3d6c9ca8f532a823ca41c683ab08a6575491e947d05424e1439488371e0a0ab41548e250f9e1dac729922f1e5a4712974c8612a764f4c87280ad10da135c71e962710ba59b442d961525d23e7487292d310d93e76a68859910124fe43ab88230dae187c8728f9d1f061c846e59336a5d34394436961525a6219a7c1d0e51f3a3e0c39392e9239d38f6b0a90e5069e21b405694329f37107c8a18f9aa2cb4594872886d015a0d3ca195165a1ca21b426b916510b61d0c71e92d310cd3e0e3a190e51f3a188439392e91f0641248c584471b455856872953b10da135c056961510b64e84872886d2a76585442d834f050a45dab0ad61510ca54cc35193e4aa772184872886d09ae02b4b13885d10d654eca0f828d08b257dcb34836310d216641a783452866398c7d2945d1c1e43c492e93e49c7b439443684d7015a589c42e88690b3238f442d84591e9a3e947179247276643c49cf921f24ba187c99b92451b7950ce1469432a83f439443684d7015a507c142834f274245de26b91ab22ed507e43090e510da135c0568285069e21aca0f8869070a10f49ca92c320ae05dc0ba84571e3606d47688e271e1e46fc1a2835b10ed3c6ea0f886921ca21b426b886b1e3630e4a9d8add10c202b4b138a4f1d3e3a54531885d2056583472896cf2a2a44e45bc89db2b3255545b292132a7e2ed4b44912d2aa2312cb7c8ab32d364394436828510d6507c434838509ae10f482b8e95234a21949558f1b187254ec56e8861015a589c5278e9f14c62174815960d1ca25b3ca8a913916f2276cacc955516ca484ca9f8bb52d1244b442d8521202651bc92693e4ad372f2c54d8f372eca50045e98d692d365d52926ce9515ba2184872886d09ae02b4b1389db2b32298c5278e9f10ba40acb0696cf2a2a5a245bc8b652426219442d85210e8e0a141a78c4b10d62acc35293fb249a48a44e58de3006e5a4c8088e1d2a0644cc54d956329a5507ea9f885b21ca21b414288652a76202c435886109ae02b4b13885d1d2a1664a0f886121ca21b426b80ad2c4e21742cc953f050a54ec435817702ea50b40da8ed1073212a491391bf258649b4918926f20ae1fdc432886121ca) (q (ReplayFast.packedGroup 4 0x575ab0ad61517964e8480c8add1d2a298c43090e510da135c0569627149e3a7c42e902b2c1a5b3ca8a8b652df24aa41a795e32ade0ba488296632c9a394495e92d3176a36b4ab48ab31e9a2a6c79b8ce310ce202c9e094d106c654ec75d861f10d230dcaca8f810b32484c433886927f2187c3f0918728a238248e78e011c1e572a909cb7b2426446ca768bd32266219c92393f910d2217443690030fb21f7ca2e95911b5e4ecc94793370c063b4c6e55133a266312472f93d2a26744cc5e5886d221e5d5491c94b92af2454a9d0d0e510da135c95480ad27422b7474a8a6310c2439443684d7015a589c5278e9f10ba40acb0696cf2a2a2d945bc94532a7621943f092a91e9a2a6c1008205248e394495e834f2c2a578c5e596f91566216c4ed87470a425544acc8d8d1e6e5004909910b294a3a8c21e939524f23ab41c6839118924a0c4338bb5248a5b0c61c8bd324a2398c70793e4a4a32ed45bc886d09ae0d1492883651eae47a46b48be1297251a46f293fe9d47187c42d88650fc214846c68869186e3e049e992451d463caca9086a527c949162cc861f10b621943f085211b1a49143a393f9239e36f29e9c80910da312493c93d32a0e59ac78452a9a1ca0d3c43096152bc63a5443684d7015a589c42e953b0c3e4aa40bb817522ee) (ReplayFast.packedGroup 1 0x85f10b2439430d8862a1cb185c30d90e52bc621b426b80ad069e4aa49d0956f05d20bb4b0a8f532532)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040008001000000880001000000000000000008020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040008001000000880001000000000000000008020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040008001000000880001000000000000000008020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 87, 156, 175, 179, 204, 219, 234, 243] 0x8040008001000000880001000000000000000008020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
