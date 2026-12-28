import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x85)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xcbd9031e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x14224446889) (leaf 0x13783e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x128820)) (.fork (leaf 0x1ba3546689d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13a2540e815)) (.fork (leaf 0xf21dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12589a)) (.fork (leaf 0x1b6334658c3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbcd722e2)) (.fork (leaf 0x14227c4e899) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf25dd256)) (.fork (leaf 0x1d239454869) (leaf 0x17aeee2a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 7 7 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 15 0 (by decide))⟩,⟨(up h 110 [106, 102, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(up h 101 [102, 97, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 18 7 (by decide))⟩,⟨(up h 116 [114, 84, 52] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x610a212422843084)) (.fork (leaf 0xde19c2782f) (leaf 0x105603262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x123816)) (.fork (leaf 0x1822f45a89d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11a804)) (.fork (leaf 0x1b62744d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xeadce252)) (.fork (leaf 0x1ee3bc748e7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdfdb836e)) (.fork (leaf 0x1b235c69857) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc4581300)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12e8ac)) (.fork (leaf 0x1de3ac7386f) (leaf 0x15787e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 16 6 (by decide))⟩,⟨(up h 115 [116, 119, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 107 [108, 105, 43] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 21 1 (by decide))⟩,⟨(up h 119 [117, 115, 55] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x5b036)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x122814)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe75c738c)) (.fork (leaf 0x1e63ac738e3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x134838))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdd5b324a)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1c22844e899) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12d82a)) (.fork (leaf 0x1da3ac728ad) (leaf 0x181efc2a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 6 (by decide))⟩,⟨(up h 113 [115, 117, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 7 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,⟨(up h 118 [117, 114, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18620c21803)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x124818)) (.fork (leaf 0x1ca334648c5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb7d68236)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee5d53a8)) (.fork (leaf 0x1f23a4738e5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x20238440861)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe2dbe24e)) (.fork (leaf 0x3786e0db1a43284d05a) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc7d8830e)) (.fork (leaf 0x1762b45582b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfcdf23e2)) (.fork (leaf 0x1fe3ec758db) (leaf 0x2b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 2 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 17 6 (by decide))⟩,⟨(up h 116 [115, 114, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,⟨(low h 109 [110, 111, 105, 101, 77, 45] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩,⟨(up h 125 [127, 117, 109] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x4f01e)) (.fork (leaf 0x1d21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xcdd94242)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1a228448889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe65c5388)) (.fork (leaf 0x1be36c6b89f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdc5b124a)) (.fork (leaf 0x1d636c6588b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11d88a)) (.fork (leaf 0x14227c4e821) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf45e1258)) (.fork (leaf 0x3b8760eb1c43285506a) (leaf 0x17e6f52a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 15 4 (by decide))⟩,⟨(up h 111 [109, 107, 79] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 5 (by decide))⟩,⟨(up h 101 [109, 117, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 19 4 (by decide))⟩,⟨(low h 117 [118, 119, 113, 101, 85, 53] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xee1d439863) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd55a3246)) (.fork (leaf 0x17a2d44e83d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb5d64234)) (.fork (leaf 0x1422744d895) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xecdd2254)) (.fork (leaf 0x3d8770e81ce31853066) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbe15c27847)) (.fork (leaf 0x19226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe0dba372)) (.fork (leaf 0x3d86f0d81ae34863096) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc658523e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfbdf025c)) (.fork (leaf 0x1f23d4728b5) (leaf 0x18ff1862e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 10 5 (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 17 3 (by decide))⟩,⟨(low h 115 [116, 119, 123, 99, 83, 51] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 13 7 (by decide))⟩,⟨(low h 107 [108, 105, 111, 99, 123, 75] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 6 3 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 21 5 (by decide))⟩,⟨(up h 122 [124, 114, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x72064)) (.fork (leaf 0x1da1b43284d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd1d9c244)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1b22e44c889) (leaf 0x139842))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1298a2)) (.fork (leaf 0x3d0760e51c431052064) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x7e0dc17827)) (.fork (leaf 0xf61cc3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdedb624c)) (.fork (leaf 0x1b635c698c3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc2d7e23c)) (.fork (leaf 0x14227448821) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf85e925a)) (.fork (leaf 0x1da3946686d) (leaf 0x15687c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 16 1 (by decide))⟩,⟨(low h 114 [113, 118, 122, 98, 82, 50] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 105 [107, 109, 97] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 5 (by decide))⟩,⟨(up h 118 [114, 102, 54] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19222424809)) (.fork (leaf 0xfa1d439855) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd8daa248)) (.fork (leaf 0x388350660c818a30842044) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb9d6c236)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf05d9256)) (.fork (leaf 0x1e23a4738a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023e440879)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe3dc024e)) (.fork (leaf 0x1ba36c6a89d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc9d8c240)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfedf625e)) (.fork (leaf 0x1f63ac6d87b) (leaf 0x63e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 11 5 (by decide))⟩,⟨(low h 98 [97, 100, 102, 106, 66, 34] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 2 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,⟨(up h 116 [115, 120, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,⟨(up h 110 [109, 106, 78] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 7 3 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,⟨(up h 125 [117, 109, 61] (by decide)),(finish h)⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x87)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x121892)) (.fork (leaf 0x1822c456891) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3544e895)) (.fork (leaf 0x1a224446889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe5dc4250)) (.fork (leaf 0x1c237c6d8d7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xee15c1b817)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdbdb024a)) (.fork (leaf 0x1d636c668cb) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbdd742e6)) (.fork (leaf 0x1822844f89d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12c8a8)) (.fork (leaf 0x1f63bc7586b) (leaf 0x1538f6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,⟨(up h 111 [112, 109, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 12 4 (by decide))⟩,⟨(up h 101 [102, 109, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 19 1 (by decide))⟩,⟨(up h 117 [119, 125, 53] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x640a813024043084)) (.fork (leaf 0xfe1bc2782f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xd45a1246)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb4d62234)) (.fork (leaf 0x1762744d81b) (leaf 0x13a844))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12a824)) (.fork (leaf 0x1de3a473867) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x20230440841)) (.fork (leaf 0x15224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe05b9370)) (.fork (leaf 0x1be35c63857) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11f80e)) (.fork (leaf 0x16a2b452825) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfb5ef25c)) (.fork (leaf 0x1f63d479873) (leaf 0x18bf102ae))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,⟨(up h 115 [116, 119, 51] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 107 [111, 99, 43] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 4 (by decide))⟩,⟨(up h 121 [122, 125, 57] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x6604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd0d9a244)) (.fork (leaf 0x1722d454839) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb0d5a2b2)) (.fork (leaf 0x16a2744a815) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe7dc838e)) (.fork (leaf 0x1e63ac71863) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x14227c1081f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12681c)) (.fork (leaf 0x1e234466851) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11e80c)) (.fork (leaf 0x1822844e891) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf75e725a)) (.fork (leaf 0x1da3ac6686d) (leaf 0x184f022aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 15 7 (by decide))⟩,⟨(up h 113 [117, 121, 49] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(up h 104 [102, 120, 40] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 20 3 (by decide))⟩,⟨(up h 118 [117, 102, 54] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1322240c809)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd7da8248)) (.fork (leaf 0x1ca354668c5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb8d6a236)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12b826)) (.fork (leaf 0x1d239c728a9) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xee1cc33863)) (.fork (leaf 0x15a2744888d) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe35bf24e)) (.fork (leaf 0x1c23746d89d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x120810)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12f8ae)) (.fork (leaf 0x1f63cc758bb) (leaf 0x2bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 2 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 18 0 (by decide))⟩,⟨(up h 116 [115, 114, 84] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,⟨(up h 110 [109, 112, 78] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 22 1 (by decide))⟩,⟨(up h 125 [121, 117, 93] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x5702e)) (.fork (leaf 0x1d61bc35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xced96242)) (.fork (leaf 0x1762d459833) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x16a2744c895) (leaf 0x138840))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe6dc638a)) (.fork (leaf 0x1e639c728e3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdcdb224a)) (.fork (leaf 0x19a3144684d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xbfd782ee)) (.fork (leaf 0x14227c48821) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf55e3258)) (.fork (leaf 0x1e23b4758ad) (leaf 0x1548f8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 15 5 (by decide))⟩,⟨(up h 113 [114, 115, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 6 (by decide))⟩,⟨(up h 102 [98, 70, 38] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,⟨(up h 118 [117, 120, 86] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x12620c09803)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x132834))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd5da4346)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb6d66234)) (.fork (leaf 0x1ba2744681d) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xeddd4254)) (.fork (leaf 0x3d8770e81ce38853066) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x11e23445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12789e)) (.fork (leaf 0x1b235c4c859) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc758723e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfc5f13e0)) (.fork (leaf 0x1ea3945a875) (leaf 0x2b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 10 6 (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 17 5 (by decide))⟩,⟨(low h 115 [116, 113, 119, 123, 83, 51] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 14 1 (by decide))⟩,⟨(up h 108 [107, 76, 44] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 5 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩,⟨(up h 122 [114, 90, 58] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x79072)) (.fork (leaf 0x1da1b42682d) (leaf 0x131832))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd259d338)) (.fork (leaf 0x17a2ec5689d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1b627c4e89b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe9dcc252)) (.fork (leaf 0x3d0760e81ca38852064) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f61ec3983b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xdf5b736c)) (.fork (leaf 0x1aa34c62855) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc357f2fc)) (.fork (leaf 0x15629c51883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf95eb25a)) (.fork (leaf 0x1e23bc758e7) (leaf 0x1887092ac))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 16 4 (by decide))⟩,⟨(low h 114 [113, 116, 118, 122, 82, 50] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 13 4 (by decide))⟩,⟨(up h 106 [105, 98, 42] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 7 (by decide))⟩,⟨(up h 119 [120, 117, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd9dac248)) (.fork (leaf 0x1ce35c638c3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xbbd702de)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c848))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf15db256)) (.fork (leaf 0x1d239c64869) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023fc4087f)) (.fork (leaf 0x19a2744680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe45c124e)) (.fork (leaf 0x1ba36c6685d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xcad8e240)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xff5f725e)) (leaf 0x110a1f)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,⟨(up h 116 [115, 100, 52] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,⟨(up h 110 [109, 102, 46] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 7 5 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x121812)) (.fork (leaf 0x1622b454831) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2d44e895)) (.fork (leaf 0x16224446889) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1288a0)) (.fork (leaf 0x1ba3344e85d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x13e25c0f817)) (.fork (leaf 0xf21dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xdb5af24a)) (.fork (leaf 0x1d6334658c3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbd5732e4)) (.fork (leaf 0x14227c4e891) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12c828)) (.fork (leaf 0x1f63bc768eb) (leaf 0x153876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,⟨(up h 110 [102, 78, 46] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 19 0 (by decide))⟩,⟨(up h 117 [118, 119, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2402803004003004)) (.fork (leaf 0x1de1bc3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x123896)) (.fork (leaf 0x17a2d45689d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb4561234)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xeb5cf252)) (.fork (leaf 0x1de3a4738c7) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xf61cc1d833)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe05b924c)) (.fork (leaf 0x1ae34c4b857) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc4d82302)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfadee25c)) (.fork (leaf 0x3c4770ec1d034058070) (leaf 0x1578fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,⟨(up h 115 [116, 119, 99] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 107 [105, 75, 43] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 3 (by decide))⟩,⟨(low h 120 [119, 118, 116, 104, 88, 56] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x5d03a)) (.fork (leaf 0xda1ac3284d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x122894)) (.fork (leaf 0x1822e45a899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c728e3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe7dc8250)) (.fork (leaf 0x1d639c71863) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1422741081d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdd5b3364)) (.fork (leaf 0x1c234466851) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xc157b2f4)) (.fork (leaf 0x1422744c821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12d8aa)) (.fork (leaf 0x1da3ac668ad) (leaf 0x15587a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 7 (by decide))⟩,⟨(up h 113 [115, 117, 49] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 12 7 (by decide))⟩,⟨(up h 104 [102, 112, 40] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 20 1 (by decide))⟩,⟨(up h 118 [117, 102, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x12222408809)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x124898)) (.fork (leaf 0x1ca354648c5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb8569236)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeedd63aa)) (.fork (leaf 0x1d239c728c9) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xea1cc32863)) (.fork (leaf 0x19a2744688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe2dbe37a)) (.fork (leaf 0x1c23746d8d5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xc8589310)) (.fork (leaf 0x1d62b45588b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12f82e)) (.fork (leaf 0x1f63cc758db) (leaf 0x2bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 2 3 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,⟨(up h 116 [115, 114, 100] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,⟨(up h 110 [109, 112, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩,⟨(up h 125 [121, 117, 109] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x5602c)) (.fork (leaf 0x1d61b435863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xce595242)) (.fork (leaf 0x1101b1) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x16a2744a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe6dc6250)) (.fork (leaf 0x1d639c728e3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13a26c0e81b)) (.fork (leaf 0xee1cc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdc5b1360)) (.fork (leaf 0x1d636c6584b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbf57723a)) (.fork (leaf 0x14227c4c821) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf4de2258)) (.fork (leaf 0x1e23b4758e5) (leaf 0x154878))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 5 (by decide))⟩,⟨(up h 113 [114, 115, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 12 5 (by decide))⟩,⟨(up h 101 [109, 117, 37] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 19 5 (by decide))⟩,⟨(up h 118 [117, 120, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x11620c05803)) (.fork (leaf 0xea1cc31833) (leaf 0x107607262))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd5da4246)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb6565234)) (.fork (leaf 0x13a2544681d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xed5d3254)) (.fork (leaf 0x3b8740e71c431853066) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xa213c2684b)) (.fork (leaf 0x1922a444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12781e)) (.fork (leaf 0x1b235c64859) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc6d8623e)) (.fork (leaf 0x1d22c454889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xfbdf03de)) (.fork (leaf 0x1ea3946a8b5) (leaf 0x2b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 17 4 (by decide))⟩,⟨(low h 115 [116, 113, 119, 99, 83, 51] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 108 [107, 100, 44] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 6 4 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 21 5 (by decide))⟩,⟨(up h 122 [114, 106, 90] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x73066)) (.fork (leaf 0xfa1b42682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd1d9c336)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb255d2b8)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe95cb252)) (.fork (leaf 0x3b0740e51c431052064) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x620bc1682b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdf5b724c)) (.fork (leaf 0x1b635c69893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc357f23c)) (.fork (leaf 0x14e29451883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf8dea25a)) (.fork (leaf 0x1da3945686d) (leaf 0x1568fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 16 3 (by decide))⟩,⟨(low h 114 [113, 116, 118, 98, 82, 50] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 105 [107, 109, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 5 4 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 20 6 (by decide))⟩,⟨(up h 118 [114, 86, 54] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xba1340e80d)) (.fork (leaf 0xea1cc32855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd95ab248)) (.fork (leaf 0x10f1c5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xba56d236)) (.fork (leaf 0x14227c4d897) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf0dda256)) (.fork (leaf 0x1f23a4738a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023f44087d)) (.fork (leaf 0x15a2744680d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe3dc037e)) (.fork (leaf 0x1ba36c6689d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xca58d240)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xfedf63ea)) (leaf 0x1f636c5d87b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 6 (by decide))⟩,⟨(bitC h 33 1 1 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,⟨(up h 116 [115, 124, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 6 (by decide))⟩,⟨(up h 110 [109, 102, 78] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 7 4 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 22 4 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x4e01c)) (.fork (leaf 0x1d21a433849) (leaf 0x130830))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xcd593242)) (.fork (leaf 0x1622b448831) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14227c4e89b)) (.fork (leaf 0x16228448889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe65c5250)) (.fork (leaf 0x1c237c6d89f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x4207c0e81b)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdbdb035e)) (.fork (leaf 0x1b63346588b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11d80a)) (.fork (leaf 0x1c22844f89d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf3de0258)) (.fork (leaf 0x1f63ac5586b) (leaf 0x17def42a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,⟨(up h 111 [112, 109, 79] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 4 (by decide))⟩,⟨(up h 101 [102, 109, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 19 3 (by decide))⟩,⟨(up h 117 [125, 85, 53] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de1bc2782f) (leaf 0x106605262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd4da2246)) (.fork (leaf 0x17a2d45683d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb5563234)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12a8a4)) (.fork (leaf 0x3d8770e71c431853066) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xba15426845)) (.fork (leaf 0x19224444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe0dba24c)) (.fork (leaf 0x1ee37c6b857) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11f88e)) (.fork (leaf 0x1ca2d452825) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfb5ef3dc)) (.fork (leaf 0x1ea3cc728b5) (leaf 0x18c7112ae))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 10 4 (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 17 1 (by decide))⟩,⟨(low h 115 [113, 119, 123, 99, 83, 51] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 107 [111, 123, 43] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 21 4 (by decide))⟩,⟨(up h 122 [121, 114, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x6704e)) (.fork (leaf 0xe21b42682d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xd159b244)) (.fork (leaf 0x1722d44c839) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb155b2b4)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x129822)) (.fork (leaf 0x3d0760e81ca31052064) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x15a29416825)) (.fork (leaf 0xf61cc3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12689c)) (.fork (leaf 0x1b635c6a8d3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11e88c)) (.fork (leaf 0x1c22844e891) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf7de825a)) (.fork (leaf 0x1da394668ad) (leaf 0x1857032aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 16 0 (by decide))⟩,⟨(low h 114 [116, 118, 122, 98, 82, 50] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 13 1 (by decide))⟩,⟨(up h 105 [106, 107, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 4 (by decide))⟩,⟨(up h 118 [114, 102, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15222414809)) (.fork (leaf 0xf21d439855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd85a9248)) (.fork (leaf 0x1ca33462845) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb956b236)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12b8a6)) (.fork (leaf 0x1d239c72869) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023c440871)) (.fork (leaf 0x19a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe35bf37c)) (.fork (leaf 0x1fa3746d8d5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x120890)) (.fork (leaf 0x1622b45588d) (leaf 0x140850))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfe5f525e)) (.fork (leaf 0x1f63ac6d8bb) (leaf 0x2bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 11 4 (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 5 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,⟨(up h 116 [115, 114, 52] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,⟨(up h 110 [109, 106, 126] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 3 (by decide))⟩,⟨(up h 125 [117, 109, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x5a034)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xcf597242)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe75c7250)) (.fork (leaf 0x1ce394718c3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13e26c0f81b)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdcdb2362)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xc05792f0)) (.fork (leaf 0x1822844e899) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf5de4258)) (.fork (leaf 0x1da3ac728cd) (leaf 0x1816fb2a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 8 7 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 6 (by decide))⟩,⟨(up h 113 [114, 115, 97] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 12 6 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,⟨(up h 118 [117, 114, 102] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14620c11803)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd65a5348)) (.fork (leaf 0x1ca334628c3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11b806)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee5d5254)) (.fork (leaf 0x1e23a4738e5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xee1cc2b853)) (.fork (leaf 0x13623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe25bd24e)) (.fork (leaf 0x1f63746d85b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc758730c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfcdf225c)) (.fork (leaf 0x1fa3ec758db) (leaf 0x2b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 10 7 (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 17 6 (by decide))⟩,⟨(up h 116 [115, 114, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 3 (by decide))⟩,⟨(up h 109 [110, 125, 45] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 7 (by decide))⟩,⟨(up h 125 [126, 117, 109] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2102202402803004)) (.fork (leaf 0xde1ac2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd2d9e33a)) (.fork (leaf 0x1822f45a8ad) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb355f2bc)) (.fork (leaf 0x13e2744d81b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea5cd252)) (.fork (leaf 0x3d0760e81ca38862064) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1622b41882d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdfdb824c)) (.fork (leaf 0x1ba35462855) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc3d802fe)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12e82c)) (.fork (leaf 0x1fe3bc758e7) (leaf 0x188f0a2ac))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 16 5 (by decide))⟩,⟨(low h 114 [113, 116, 118, 122, 98, 50] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 106 [110, 98, 42] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 21 0 (by decide))⟩,⟨(up h 119 [117, 115, 127] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12581a)) (.fork (leaf 0x1d232462889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbc5712e0)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf1ddc256)) (.fork (leaf 0x1d239464869) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x19a2b44680d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe45c1380)) (.fork (leaf 0x1fa3746d89d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xcb58f240)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xff5f73ec)) (leaf 0x5)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(up h 100 [98, 116, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 3 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 18 6 (by decide))⟩,⟨(up h 116 [114, 100, 52] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 14 7 (by decide))⟩,⟨(up h 110 [109, 126, 78] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 7 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x8743cf493d8f3a24f43cf490d921a1ef44a687ba921b243420c48b58fb221cc3ed49678fc221d43f148bd9176153c45e8961112614aa45dc8bb12ce227c45a496792c214a244fc5110a26227c028840691071744441841305ea174a4b2c1070821258e171831092c3148441e852292bf16042c182d905a62162414c40d01b220a406e495d87a20f224adc4190736122c1ce4959861e103a4abc05910ad2556087841092a708f44a6841892a308c420e494f82b6081243fc87f05e2104a4a6c3ed081d252e161885892930adc203494783fe07f44294945873210624a1c2d505ae10a24a0c3b507620ebc1d98859059e0b44214493f8f120edc3c5493d84320f5420a48f7882604dc05b88f692770d0442a49398f8609443e2493786da0dac42c493588b2037a499c343069d24c60c08416925f1834311492d8236104a495c7ad10de1eba494c41302622422493c73303961cd2492c1990461248e389872090db1d74436875e923f1f1c48f492188da08ca438c8710fa1247e43887ce923b0ec41d78428923707ac20b4919853a0aca48bc23b046924561d5841a9227054c19b841892230b7c42c490f881a087c479490d8f7608fc3de48718f9621c43e64905920a101a485c2a10561242620980fd1205241e071840c920b0ac424382ae920704642094901830a105a47fc123082523f6205831d05de102c13c83d305f523ee0b3816110a523e6055820491ef048c231811c91eb07240e2885691e7037420648f1863e0c9421448ef856a101a476c37706e610a2475c2b9080d23a6126822c91cf08b4472c1ab0352214a471c1a50346214a470c189031e215a46fc7e90ff122a645486a291bb22a435048db91521a7a46cc8a90d3921ee43d85ce91af21ec2e648d590f6172a469c87b0b91234643d85c690ef21dc2e048cf90ee16fa466c8770b79232e43b85ba919321dc2dc487d90fa168a463c87d0b41231643e859e918721f42ce48c190fa166a45fc89b0b2522f6442853a9177221429c48b9910a14da45bc8850a6922d644885189117222c28448b39116141a446c88d09f5220644684f8912b13ac44a888109b922c644a84d8915f102402f81e9010522b620c833107660e6a413c82710a522ae35886b302ba105a454c69910c21a6a453c5a505ca169a452c0d9081920562048083102a021a451c40d007a105a450c40b05fe11fc17e489f8a22144c44ec295081d20f6030841090fb165c42f859890ef16d42db8879881a02b420848878b4a115c2d348838ba2174c43fc0cb081921ee2e188670b8922261528075082522662c185810aaa114c2ab483b8ad601fc2b6489b913615f42b5856d111e226c44988850afa20ec295853b0a9a226c44288910afa20ec2bf85630aca15542ab85490a722264294488f8a7e113c2a0483b8ada15ac29084430a45226e44d883b110a14f4449852f111e147c445850f111221ec43f8883110e21e443b87f70fea127a43bc877095921e643c84ba910f221c26248839106134a43fc87f09c521ee43d84f291132224280483b910a224c448888b111a15442a9853f0a8214ec295852d0a42148c28d850909f620ec440887d09b6137426b84cb107a132241dc4eb09ca139c040883a9137221444988910ace15a42aa8557112e153429d852d1133146428884410a25225e2ab85550a7e112c2a04895912a131c42d84c8912b21f4265483b857a1022442c53110ca14ca449c891111e1472448c89111262214440887d09da13bc27384db09ba135c265883b0991224e44684fc9123222c285488f911e223444484fe911f222c286488d89ea218c27b488b8a062174282488990f62214278487b90fe21ec270487f910621fc2684883910e220c2614887910e22243fa87f30939222643b84aa910f21e425c488590f6220426f487b90fe21ec267487f910621fc2604883910622143f987f10935221643b84a8910721e425b488190f621f4266487b90fe21ec25f487f90fe22043f887ef0931220643b84a690ff21e425a487d90f612f443e887f0fda1fac24a487f90ee128a43ec879096121ee43d887d0fde1fb424b487d90ee129243dc4b310f3100c257487787fe128243ac00908fa002a439c00908f6002a438c00908f2002a437c00908ee002a436c00908e2002a435c00908ca002a434c0050872001a433c005086e001a432c005086a001a431c0050866001a430c0010862000a42fc001085e000a42ec001085a000a42dc0010856000a42cc4050802109242bc40307fe108a42ac401080a1082429c3ff0806107a428c33f000d213e1758006909b0b74001484b85b6000a424c299000d211e1448006908b0a1c0034843850a001a420c283000d20fe1408006907b09bc001483b84da000a41cc00704d6001241bc00704d2001241ac00704ce0012419c00704ca0012418c145000120be0a18000905b02cc002482b81620012414c0af0009209e04e8000904b026c000482381320002410c0650009207e0318004903b0124000481b808e000240cc0450009205e0218004902b01040024813804a0002408c0230001203e0028021000d2036002801f000d202e002801d000d2026002801b000d201e0028019000d201600080170005200e000801500052006000801300051ffe000801100051ff6000800f00051fee000800d0005) (q (ReplayFast.packedGroup 6 0x23ba501c419131a265419882e110b121464ca8851128928061d983b510b1227644e840692ab10444d0844512a924d6206893511e5217e053885e93ff07e40fb885293fb039c0758856929b253411f841893f707741be841493f3249c39c49f78e2e1ca24fac6fb0e1927ce36c86e892df1b6437648d991b225ba4f8c6570cc9243632b866a916b18c432249698c62192a460c8c10c45220e44185fe918717942ff489f910617e2459c5e50bf1220646588810ccd232e46588b30cb1232e465889f0c8d232e46588c30c65232e46088cb0c49230646488c10c1d232644188c90bf5220e46888830bcd216e3fe87fb10b600e447d802690bb2174035804f01f6012a45cc3fd0615233e46788b892c3233c2b8896112d21622468c8cf11a222d42b9492b92562432458c8b1121927be3c3879093db1e143c849eb8ede1de24f4c76f0eed279e3a288aa93cb1cc439d49e38e5e1cea4f0c7130e45277e379870493bb1bd438349db92d61b8a454c6711151276633988a893af193c33048c78c5618f24b9c9730c3523164b98618917315c446848cf919e22e42a348cf8a86157246fc7d311bd235e3e987d693ab2754301488d93aa18024b9c9d512e61812469c8d30bd127564ea888d11ae233c46288c70b61275646985ec92e3234c2f548df8faa237a438c7c910e124363dc890c92fb1edc4be492b8f3624aa458c799125523363cb88cc927b1e5446648ab8ea222aa4b6c74f12d921b63a6886d127a1d5a436c86d0ec125ae357896a91ab1ab446a48bd8d5622f24b7c6a912dd22a633f88a891bb19f446e48db8cf6236a46cc67911b1220632a88b38c86227e31788c38c42232e30588c18bee232644185e291a3161c4b0488392d2220c46888c90b5216144604883910617524b4c56f116b150c2ac48b789ae22da4b3c4d5116d237e46f8967116a1f7a4b3c9670fcd237e46f8969116a1f724b4c9670fc924ae49587ab12d21e8a495c92b0f65233646687a912d21e82466c92b0f6122ae455893d0eb522ae436876492db25b449e875892db21b43b1496b92d625b445586ba92db25b4363496b92d61b4a46ac8d5119a22ac35c48cd92da1b1246ac96b0da122f645e88d511561ada46ac96d0d8522f64b586ce92df25bc45e88ab0d6922f64b686c092df25ac36648a9915225bc45e868a92df25bc34b48dd91ba235445e868891ab25bc34a48db91b6235445e868691ab25bc34948d991b2235445e868491ab25bc34848d391a6235446285ad1199234e44185d892c3258446988cb118616aa4b0c8830bad22de45b8961113e22cc44088b112e1274e173840e928309ec4bd840691cf107412688e692870ebc1d88943128127461e683dd0791273e20382b3090a23aa4e6c22d0839272e11a841c9393081420d49c790c20cb2437c86f07c527161d4841a93870e9c20d49c1875a106a439c87304c126fe1588406937b0abc20349bb8566101a4dcc865053526de430814690bf217c04f49b590ba012a4d9c173082926c642d8026935f05c420a49ad90d2057a4d5c203083126a606d840c934f035420549a5821210424d1c10b082126860868410933f05fc20b499d82f610524cdc179082926660ba8414932f0e6c20c4995873a10624c9c2f90815264617f840a931f0bec205498d873e10624c5c187082d26260be8416930f0e5c20c4985810a10224c1c083081125fe117841c9303047c20949758242104a447c2bf081121d643a826292f700bc016841504fe102a462c8c512f6162c2c685830b022264447897b0b1622642c085830b1a0b24204856d0ae2156c4ba853f11121502447c407011e10242b585710ab625d4445c53f054e15024bdc97b111615b42b5888f111615ac4c0897b12fe25d42ae8543116e258444f88b3110225c445884d5087a135a4c0c88b0ad625ec20385570ab625fc4ba488f8aaa156c447897492ff14fc0348540926f1ccc49b8734929f106c127841b0156253a4b8c97109d1222e4458574921b24343e0497d921a1efa4bdc88b0aed227e44f851492c3258429249798822017c09d896492ef0d4420a48958f4a0f843d348bf8dee064437c483b90d2215a45ec683117a1a0244bc65f0c821922442c1770829224e20a817b087605da448c0e10819226e10f80bb042122ee17682f310a922f645e88bb0282103245dc32b081122f62098135082121f6082810310a521de0c1841690f710640f782130401253e110894e910f216c138497392e6221c43d8877118e16cc43e88bd1176226c4488893110a164c2c085950a7e225c41d85410a7e160c2c085110a2601ec154840690771464296883b0a8214fc2c185810a42148c03e82bb081120ee29d85290a72153c2b1883b0af122ee45d8549117e22642af48bd917e226445e85630af6226c2ca4887910617724b9c5f10bde25cc2ef88870bc125ce46385af119e235c446c8830bb5231e463888d111615ec4b988bd0ac922362c8888b0aea15ac2b6858f0b0611542c0488b92e615842af889712eb22e42a24973917222ec2a548b9917225cc4ba888b111a25c444a4975913e145a4b9c9610a4d25c620b840d09ce00fc272496f8d1a21ac347496d8d7a21a435f496b8d920d2c365493d8ea6246c3aa496992d224f420c879f07b21e724b4c41512d224f420c879d07b61e7a4b4c40b0f3a) (ReplayFast.packedGroup 6 0x53c0f789aa943b1944088865294c7104c09980731421291e44584090ad6295446448d191162344523488b8a7e15044458a630811264631b8649132129865308a1d082524961268924940b017c5024aad954a1bba50cc47312a1234646888cf14aa15b24e0c48f0791272620d89ff02b6272248ac915091a270240ecaa90cb619a246dca5f0ee52aa655488da91b32aa446c48dd955223724eccaa913b122a655488a89207104c098890290e708e44394a5388260964529481b903620744b2496783aa065c0e94a6f94de259c42b4a5794ae103a529c41314a6112450c49c58c0e0c1c30449918cba18b445a484f9082213c4c849c38836270c24989c493a7274c207482b882204cc4d1882b12c92aae46985fd0c22189c3168634940b04cc4b24847908e284247cc41b044223e245ec407117a11fc5024aa98cee2a7433a49d593aa17d42fe49458e1606743844aa39546105a4c3c41905c60cd44c38493128925ae16582cd10b123e620d824b11f12876186840e916f03b407484269213242420948a59146229245ec407051e0b044a4492d882624b4226897493af275c320864c93d310242b5888b119d297637b86f9117e0d5420a4a2394462972455c8ab13d1236e46d88bc911b223430a49d593aa185a52eca5d116d235646a8a1d12d61b92553c8d50dc12a9646a86de92db1d0c4b64a9380ee2a4a551c22708192a86531829f08112a7e53182a708112a7654e840f065204ac2034a9d88160c9c2074917872210741c58393122e106251dc1f7147529ee53d841292a72a0c4a983e512a12a6e48984010671230e50988c2953324744a1832111dd2a5e3a0896c952b031c4d8c03b13612a4e03c8852952307c40f9885294ff29fc20c4a8f83ca074a546c07713692226037807110a5298e5318889080d2a1651189e8950f2a1c542842693cf279c206486d8e6e297e52f873f10d92a2e30380f70c112a2604882c9081126964d284109443101c477847f1291213e4278858901b203440585830b022884048840714aa1022542c6f7150a1be2543c6f90dee064c20b4a85832a105a49dc347127529c620680c914e12a0e12e83fb08252a0605e80bf10a529fe17183d11289293e2058279149d291e2038557148d285e49e8a5d142d29f61ac835b10a928ee0d1814902c228ea53dc9750892240a43bc41710ee11a44984a79880e0c8c203837b04f226ea53bc65114ae194a4ccc415110a119c4cc49d393a60b942054a7594ba1dd2539c05f14d929c610f88a494df081c1db841a9307260c223898494db06ec23481b892270544489841494d7029c4b24a6983d2105a44ec0511139272605489c8938f0cf44e34a67807a1022532c05f1309274e05189d30831298e03482a70811298607f841091d3107407e88e8948b065c03681e31489252e160894a93d710540a6899c9197022c046842692e3102c17183d1131d279e01f8416948f233c4688a470ad5288e51189e690db288c4364a13942625c246cca1d11b122f650e88bc944b284c51288cb0cd5235650e88d493b728744ed488d94262232469ca1311a5220e5128a131105275650989d4913f2894509889e9103284c51288809163289450988cb0cc923065098a25118123265098a25119123465098a2511a1233e5098a25119d231e46288c6912b2254458492b912a24aa466c895119924f644a893c916f22dc4f549e9916e27a24b6ca2312d922ae51187471155297e45b876a94bb22dc3b64a5b818a031c4294a59882625d422888fe912f225c316863494af0c5c18a885894ab160c164858094a7104c0648a51826225d2527c323131d29365128a130bea23024bdc18b031a109a4b9c8bf0dd61b5436d4a4b8dfa1bfc45f86d513e5259e1db82090835231650988c512ce17cc4538a4b12e5259e4468972914f28bc2ef48b78ece281c3b44a138b4a284c2d285a7116e229c20748b78146102a509c41913a6169a44ac8950836284c2064a25944a22dc4a08966944b102c51288b712f6101c13e8966944b10544b38031116d287650e8a250829288e3a58749144628e42034a4b91a62752524c3c1077e216247bc41300ce23da523c583011e1602522c1d703a5283e20382c304ee283c521c4831375290616282c70851283e5078406947f101c1918279120928f6206803b081a088405580c7114928ee0ac89b694730e0c0ee8414946f00a44d84a19882604c450c4a358c0e03d430449618bea22ca44cc7270e6d233e467889912c125ee4b3897b116d28ce36d86ea9463181c1818608945f181c0778608945b1ccc0e6873494571dcc3bf4a2982de05b44294a2781f203ec4294a258d4a244c3534a238e92077c3a54a218b06160404a809710ad287e3958738943b1a940a886a69437104c09b8a198192240a484c133121121064c788411321285e3ba87810f1d28560e7885694271e9411187a691ef104c09388f6908f04cc20448438c6a19224bbc407082a09dc4bb8843108e120c4a44a118826240c22e8980941f09dc1618948941b10641e7838b1405282e203838104f2101c1498323137d210e42388431375264e20382c1051a23ba501c4191402280a422c37506fe247241fc419132a280441f8845132526964d28459134528262038943140209d44e74a07872a10740fd839308352816203828f0582))) (q (ReplayFast.packedGroup 6 0x289455c8a7710d228d2443c349110d21de551887695f72bec20848639572218a4dbc19911ea0702548ca9110a623940a589b6937b030c0b58a369417101c50583230526121c4de486394ee10444318a1d10ad29fe20c838b14fd27a64ea888d11a6284c2f989e90bbd22462068891087e241a432ca3110ca28d243fc2ef10fe240c2064b1594fa271a4dac04d00a626d2589c77b074a1df2428c41905c60f444284a5f94be249c39b497f883a25fc4a84b0b92821052446c88d0c0e275446985e10bbe117c3044a1b8456286a543ca8708192a261648a88944b2894460c8c1161525564608954938f0e3c4e3489b82ca226a57ccaf9082d248620e8921139928b65168732923f104c07e891e926f20244038a349017203c4058a34955f23d4557482793262832409c8311026209a433c867126d28265048406911f23844804a6b882204c45354901882e240421f898a95670f445594a15922606ca516c735145a285242cc4091296216414b888e92e3102c1918970962303a407988a0961f08544cc4a87926a224401a8a869437103c4a6822912b20c5c4d1487d882621f44448a1a930b10240f48984933f214c52d803b01c91ffe0b28416900b20143ff88e5049a06da4e3c32f138d283e203837b141d25565858ace905b0294448882d12a92c1e20680bb043e2c1a4c4c4171546228c4c4846b133d26fe54e8127137d2c3605b840c9363214c47d8a5b136123be203829306f223ba55fc87f157d2bc614e8af09617234450985fd15b62642582c27907ae0c02458c641116128d63038609081a28d45824b0991c22662583c0eb006a24d2549c4131526289c4814987930e10624dec407070209e44de4afb80ba2bea488c41907a20e2c4884a87814a215a488c41905be0ed44ad498787d6261a559c419140226545598910930f10641eb8986951310245448a869197232c0444b0581e2215a581c8a715b5260e204803d0276260a504ca0912860a3c5104b0188320b7c1da899695ff091455e4afd80ba29b257dc411049602ac4b2489b842a226a4b0c8c312c22b12400c41b049220024c1c40903d2260a57cc035031e21da57bc65b11b92a1e049885690d71c045614a5d94ba21ac543484b882604140378a1095cb10540b38ae491b3190451249e188262a4c49448df954e1bba4bcc411049a04044bc49399272237a4b5c58312d616024bfc47512fd2a3e0b18a8e91af233c45948d58e022b1a4e4c05b1369294620980b714a11ff6396873891b7236c3c6480190021ff44e449d993b22352454c8a911a9276e45489da927324e446b4ac395862782498cac30e3d2b1e561871c911b223456349d593aa2b1a46ec66f11b92b163098ac4956b2ad420e49cf939e101a438ca9f10e12496492841c94cf105c48d838914ce24c242fc1f310bd2aee55d8406922b245420d485b817e216a575caeb11b1272e54889ca915b106457a841b10b22804456884b12292bd620d83b505d22452524c0b9016a214a458c8b111b12a262048a8914912bce4b2881f13412aa632d890c932319044c84a25944a2aa2578c38912d9272e11d88e313952bbe54889ca925f24bc4b44aed882604cc07e8a1095d718b44584a999532101a531c41304b603f4531496d891e0dc24e1c36706ca270a44cc89912d92b2637f8ac8959b096c5664ae98b06024c2c0485b80e2216a457c8af081127061e7838b1381260e4c1840893730c4c4dc4ae78ca2194c4fac11113e9217e05a885e95cb00a44424ae38ca2194c53b8115022220ea570c6510ca6045408888e0959b078c0b18acc956b2a4455a49458dae105420b86e7117e251256fc3b9148127a64f488d111ee155247fc12f11fd2b7633688dc95b7184456249eb831227aa56cc6fd159122be09d88ae935b06244d64979814e25e256bc92f0c6d2b5649788b492af23d44ab4a5d8dee1be452e835308512b4e36e86ea95a31bf456487189497292c5644957837e06ec0aa8956959f19a4554482b80be20aa4dbc157136d220644088d894df1e24537878a90bf040442f4acd834e076403681d29307017c4c1494593e625124b1c40f07d6258a55cc6511572194a502ca050821273e13a82c3139d2b2e206821f082d21c6151829d121210224facab910ad292e37384170dba1bac5254ab388320ccc559486590ca216248fc413024a04b44ba497d92fa247a526c48f06f20d5c555c29d07120dc255bcab71555222e55b888b149925164a289f4944b222c55b8a2493c325144f04923928a248a441c88b1105227e445889e9103222c55b88809163222c55b88b09183222c55b88c09193222c46448cf9116233a497cab7125d231e55b88c6918b2adc462862b0c7d24e649c8870923f24e448f4ac9928a1c3a563cab70c512b1655b86269587251438849cb883a272c230897e90b700a442d4a4980ae2612537ca6f10ca2922486c90d15512b0623589ae957f0f444e04abd83ce21d249cc93908212aee477848111d52ae608a841090bf028442f4ab78c3a298430f48978c82193444b4ab5883a08ec0cf897e9433107450c89cc91b71dfc39b88da935729d43c04837906e20d450083bd0832084c4d54ab388320ecc4c6487b8832053c43d49f193e223624a0c9410062102a42ec05d03362172558c413026622245084aaf837a11140df49ab8476) (q (ReplayFast.packedGroup 6 0x3f454189969377229c4dd8557145e250247cc0c9157d23de46888f71105253e20d894f03f20fdc2098417082204c442e8a3d11f12876129823912a12af609c8abc929f105c4a7841091a7234c50e88f78bbe23dc2b548a7914e2342514ca29148929a63c9893c919b1e3c46648db95e20ab44b84a6f94de219c46d4a91818a296c5488157083229a41c58abe93f3104c062810314f524c646f86db12621bac5428ad913da27e450b49838822260c20b497f8ef62c4c4bf8994914f229c4dd4883919e229c44149ef950a1c644f687fd142f225454b8939142e25f24ebc77313ad29d653a89ee93af29d43c148c5918a275a44ac7b5112924ae3da892a92fb1ed44be482980de20a2524ca49081928564ad8a14903f207c2084801900210324d4c9a9081922de09e88b696472c8c207480f901e2aba3fdc06f0ff5222e461888a92e725cc20b48c391a2230a441c88315b52ba649189e491f3106c4ff88f910a5285650a899490eb091c43a48c191822ba24dec03713792c0e50985fd1606227c56b89649003200420d8411129e04c407e81f7147a2bec42949a584b6259a4fcc72513f1207e02c881f1349259e0f1816312cd27e64fc8ac50e5524c6392892713c52b1656289309183160c16c858094db01640e48a6c938b271446048398ca620e432849c5938a2582581cb0311a123d60cc88f514d921be1ee83cb10dd24be497895c905320a44da4ac995921c624f4c5fd13d121ee320887a95af230c4538ad6932307bc4c84af78ad6233c2048a55148e2c9650e8969164a28bc20585df11862bda559c41907162aca592cad7164925963248ab8949310444298a49014e259448348dd95b224c250ac98d129a2852577c41d04762bba592c6410c922c9446e497391be25ca55cc81d15722572591c6411646104258fc6db163d21ee56b887a91fb102c17188fc96432c844604b1f944e2c7a591c62d10862c8a57bc6410c92104457b88dd15722c963168ad496472574590cab91039263e20582e3131d2c3e0148b0e958f053c11d81b295d315b4467862d0c6a1924207840912c22aa45748ae2961f2c3c20a4a8f833e0754547497391aa25cc563487b8c9225724d0c6db1341238620888e110f625ea4b7c6dd12dd25fe4a6897e939308544e44ac3958a2b0a58fcac7158b1b9c3754885882a25ec442487b80b2090c08989a295570dec555498b882e062c0f0898a93a7274c1718419047621ea4c7c40b07ae263a585c27d161523464688ac50bea22ca4aec62d159e190456a49cd9432273420c8a0712b92c764a683e712a1276e120824712f520a6206803d026e20a241dc4090ad6295444f49e995b6229c4674aaf83c620240aa8aae93bb2b5445388b494cb102409d8a64937f22744df496992d2225a58bc8b315a9233e4678ac50bea235a4f9c8c315ae27cc2ef48c7918e2c5a454c8c512d2275c44b88a89207240c2064883943a220a563c703158d24c6381893095871c0c5614aa7954e2772513caa70de12a9655289dc93432a9437848dd8cba2372567c65d159d27564ea863892d3275431d48c593aa2312445c88b12d122d644588b49187222c31b48d191a2230a509c8d11425233e46788c2918323044d047fb8ff6289a548c8fb1521236646088d8929325242064a7794ee104a4f5c9eb082924ce49984149487290c203487383b621ca4d6c155135920e64198838938f0d041ac89c6962f275c58b48a995ba22a258bcb17115128764678a1295732ae449b89c51439223644683f713d2198c41d89da911b18b4463841d0bea223431c89d713b60fd4331483b918a275c3168638914b2bec4ff49a9816a029c48349b5936a215a451c8a3154610344d4845b114921d609f81ed10e920364068ae91076257a4dbc80f136d22be204803d115d2a360268055034203ec54649f3945e1032564cac90dce27ca58dc13d15fd23e620d815911f127f61c289fc90df0ebc437497f87ce25fa4e4c16904ae084251cc165019228e24a4c03d121d290e521894893032a7418c898094af097c49c48399072295a513ca271391228620583d111412c6658c831b081d26de4048155136d2c6620e841108262a745418a7708192c5e44b8adc962b103405b8b1492670f3c197893292072c54126890295ff089457f49038332255a434cb15081920b6206882d0821219e4338a2c90e704a4129821b10e527764ee86e70ddd20160f4805f02ae2012459c8d11165289620c833107662632486caa3114623ca4ddc5fd15b526364c68418905720ac20849ad901e20244d64a7781fa294248cc40712962462474ca07071a23a2400c41b04422002410c217135d207e40f8821037521964e28864955f065c5574a6994d22622502c411049a28124d6c8f5029a26b24fec37512d9265e20e88e908de248258ac0a501ce22424c7c98f081524ee20e824b1241215642a893b162929c64f3887914e122de1238875844a21d2588cb11116e109c07b88a0931b26342448996934318b446c496592ca268440f89fc9023106416082c314820fa450648a595462292447c41702c6223a418c8311022214a50eca1d107629da449c28d157525061eb82e3149d28e6109821f042126764ce8a39082a22144a08893137526461098acb0421263e13c898e92c3222c31688b511a225844c8840f121a) (ReplayFast.packedGroup 6 0x207e40f83f30839207e0cb84130822261c206840b016e04c407e824d04b624a403c807703a2207c20b880f162a240c447803502ae2922415c41101fa0664126882a95332a641a6898c940b1dec556841114c61cf420980fd146623745688a050e2a21e44f148158812104407e8a05049a066402f8133081607a4402882b005600cc40a898500de222440c8a81104a208c4908117134d275e39e89570332104c20880fd049a286420c893f0ee2261c45f89270e4a1b5c4b788dd143e2a5c53a8895127225f453489d710da1c9c4a28ad890ef25bc564480b8c8210442aa88a7080e21ec4058b02956710641f58ab290eb104443a803d082629dc09480b7123e04dc4258987080e25e450288e1110623ec43c887713c7270c54f48a58ef628f44524883900a2ac2464c8c9110621ec1fb8662939f101c19189ce95a32b444f187fd1641255e4ab83f70826200420b49e3924e2ba2590ca8513da225454b8939135629a44be48c391862c82453ca13114e1032495c78f125529a63c78a68912b1e4c44a486b90d6278a56ccad90e3520ae415841093ff27fc20e49cb93961072592c883164923fe47f8412908f0a8c4234a8f84b62a3a55ac4511569200e40187fa907320e440648ff824a23fa4e4c0c113912a4e2098a371525220e441840c937b01c44de4ae7930e101c5708ae715c60534161899c92af0fcc20e48d984ea2462518c407064609e41bd890a962f10342fa8b169017202c518880c930f0fdc209898711b203f420848d987e6107250fc725124e287a4eec5f5081a101c2048a5513b92c5e5178b16918315b43208555116618b456a8411080e230446c4987930e0fcc20e48c391861922415c1e91056255a423c41315420a744234941819602dc4a04abb9576101a4c3c3f7130d27ce2068555142617d4453883b080e102452a856b13e61924554862d13b9261e1f9898695770a3455d4987881e261c203841506f6102c19182791216263c20c823b150624942084987950610444c3823b1249261e20684170822261c209841b083210541e78b0d15062944099892d153a2994207841508320f3c203837b091e2a0c438897708360e2c4c98a03129a2492532c407081e123c1bd887112ee2c5401e8407124a093402f81e914ca25344db8a89112628324fcc8791409294620684070812103c20a8419079e0dec2478a830822104c4c3841b07162c34438897714a22a744c98a03129a24924c3c411082e1034541824b082602dc09880ab125228f440d89fe91331c94493889892bf2a8414e88ae9267102c45d8940931f105420582790646263c49988ba9217101c145890a9283250420549ff93fe24ea52fc9f714bd1ff649387fc95bf087c206490988262224484494b92960eec56f49dd8aaa15ac41d89dc95bf2b7c4a54af3882202ac098824b15e528de05b8163007601e451b4a3984b228e2467c8cf0c6a15542038649103a2b3c41c895e947307bc51c48c593aa231245ac4090066024c4c24a8f80e62a3a41dc5551076101a54fc35706f229344b68409153e2bb24afc95f11692aee1608aba956b01dc03c8ab4948b29141f9841c951b2a3442b494f87e61072522ca8307ee104c522840b024e29dc2084a45891e0fdc2088a45129e261c54189f8930f10544c3841301fa04c454183f314f6031c42e49f987ee104c208813101fa29ec05b80c713f223940658a53049a29144a7898307e60fc44a98a1911ce273453f8419140e0f741e182e3082e256c56683b1111a210418f88f1130223b41c38a9f06ba0dc2446c3f70826253c208813101fa29ec065824d14a6031c4fc88e507e6273420b8acd117e1b9c5228a19130e1b5c44689df0786239c503841905c6256c58983a307420ec41ee895314fe0fc41f7898315660a441af835d12220e1c48e88f106262562488ca4505221cf44c1894f082209341fb841301fa04c453d80c713f2239450c8911083229fc199896b14a617d437389870dae0b8c49f877112a2239c05b85df0f26234c3318371053a2a7c2ab898111ee22cc50d8b2312b225a441e86db10922b741b48a27158624c242ec24d082603f409889f911ca2862522c3f31506253c1fb8199148a1044209885d01fa294c4c18a17083217d41e882e3127e1dc45038131049a1b9c20b8a1d0f261c5446986631636249453d89f9163a18b411b80cb016e031c40988f914b628a453f8851132a27542ef8aa307ba2c4c43081570e7a0ed41db896b1536260c1fb894f148a104450b8a07049a10640cc841301fa2c7442883d105c626541da896b07620edc0988a5310ba105c4fc8a290e7a29ec47c8b1307be02dc2ef88d30c5a27540658925046e2c6c2fa893f0ee21b9c50e8793124e1c5433183ef1376293c52e88c7112e18d42ab89df15ba22cc49189550daa2ab446a89e5150a27b444a893912fa24f43c789ab152e1ff438c8ad90dd61b6c55c892f1116181c545856b01ae019c0f4805f11952a6e20a86d7153622fc548898b135a223419d89df0ad6219445c892313d2235c55b892f112e2b744aa89310aae0c8c4a589711622228446d884f10820aac184836306c226e24aac413016e177c06386e7082e1e4c4938663152226b42b5886512aa22c44b98a4b13ca27ba50bc1990826093407e8a8314312af61128abc948b0fcc1fb84130822)))) (q (q (ReplayFast.packedGroup 6 0x270a41ccad310722baa521c411103e2bcc2098957129e03f4541840b080e211c206813115da0fcc038884b13fe10641c583f107de0dec1398a43128627e448a4b19903e253c2088a830816298c206841301fa2bcc203837b0262261c14e83f31632105c578885b07f206744258aef104e25344924a83929e2a0c579840706f6207c2048411081a24a45188a0b147e227452c8af1129e0d6445d8a7904760fcc20980fd124929e6203829d14f2255c20c88111381296620383f312ae253c4c381d5033e29645638419138e24ca494c3f3082610444a780fd07f224a411d8924925310245798407053a10344a7840b08220fcc1fc8a77153a104c07e8827129a249252cc413016e101c14e8a0f01fa0dec0988957130e07540cf825b14b224a454e8ab515761064413838b079e2804244898d142a0d344df4af387f2104c208894f01fa0fcc579823b12492bce1f98af3130e105c45f84130822207c4ab894f01fa1b5c20681310cc6155420c838b07a20b8c2fa8aa11252284406280c7157e177c47186e7116625fc4b38a8f155a22ba4b3c4130822207c4ab894f01fa10641c58af307a20b8c2068aa112522afc06380c511c625fc33185550bea1b5c37381311422177c45983f3130e105c45f8409155a259c4c3497f92fe1062550c6630aaa284c5798957083217d445388a90dae25a456e8aa5080e0c8c1f782e307a20e2c49f877107e6261c20b88bf0826207c4a7840d154228f43bd8b03151e1cf41f889a90bbe22cc4058af3083217d42aa840d103e253c20b83f30ee22c0c4d485df1166261c2098a8f147a1dec33186d7117e1b9c556480b8ada202c5048715163e2b443738a32941310644ab840706f228244ad4aad880e15545098957083217d445388a912d22b74552893f0ee22ab446e8b23146526a6209806f007a28f42088131130e29dc06789a911f61b9c01e86630aaa284c2fa88a711521b5c4b48add154a255c49f8987117e104420981310c82101c05b8a77019e034c068862d11e626644218aa315c220745024b038826103440f8957129e105c1f98af3083228f43bd84071542198c2aa8a130bea229c45486d712d22b74552893f0ee2261c45f84110c8210242b58a55160626844c988dd0dce28ca560cac11365264e1f8848f15e610641e889570716101c1918417129e261c0ea819f02c60dbc4c9883f12262c044c683b311b2280241fcaf3080e0c8c4c989cf08320fbc1e889570716105c4a7840d0822261c4d9883f129a0fa40d9889d144224145208b0b13a2266c17b819110dd20fe20c82e3080e0c8c4ab8995107e280413a8a42939f255c4e78ab291bb237439e8a4d12f528f620880fd0262092c0558a3d103627fa579c4130822253c07e8af307e6104411d892495e7198c2aa8a130bc2234445486d712d22b74552840d12ae253c208840b14ee104c09880fd142228bc4c38417117e10643b8893f0dce2ab41f98af30ef6291c2048a8f0e7a17d458a88c11466237456888750e29291e4c38413081a207c4ab894f082e102c2088a77026203f4508840707e62bcc3bd86630aaa284c2f088d112d22b7436b86e7155a106449f877111522a94320862d108622fc1c48a47151e2a7c5198b17159d291e40f8389080e261c209840d12ae253c20b840b082229dc09880fd14220fcc579877b0cc6155450985e111a225a456e86d70dce2ab420c893f0ee222a45528a2f117e291c43d8a33153e058c0e888b6953f237439e8a9f12f71c5456848b7882222dc20980b7123e21cc07e824d124a08dc4bd8901036a055c5358a92907320e44f84af3882203f40988221049602ac5798a3b1276206c0fc89ff1062267c01480e7019a2c224bac94f082603f411d8924936729dc06880d31365207e40f83f30839207e40f840d0822104c20380fd033209344ba8323082e257c44a83f307f2254c50c88269023255c1ef83dd080e0fbc4084975882209340cc841301fa207c2068131130e101c20580b707e60fe44a98a1912ea211c54e8827102a105a413c40706f6255c5078826903f207c1f9841c903f101c2068411103e105c4af8987117e0c8c36b89270e4a104c09886410cc6255c2aa8a1301fa0664126889514da295457f85df11a225a44548add154a0fcc1fc83ef07e2254c48b89971432214431684190ee20f4417185f5132a22cc46183b7129626844d688ef10d628d4431871515aa23544f88a1f12de2b244558899114a29d2461c8b311a21904208887b118624dc415856a95ff10441268199082603f440f8417081a04c44ab8987016e21cc1f983f912a62bfc4928a1914ee247c53f823701a2033c069891312f626bc442889115ca06b40b080a715fa214a40fc81f07e6107240fc407081a105c4c388bf103e1cf4331855514261784468896915ba104c2058a2f0dae190444a8a55100a15ac46489a114462a5c50f88dd12de17d45754a238cc6155450985e111a222a436b896915ba2a944c38417117e1c94493840d081628bc2038413112a2954402856b11922684435881f0e7a19041f98a230bea2bac1fc89d6900b104c4398411049a066407e80b7100a25e442d882b14e6222444188530056063c0e181c711fe09544018427036206bc410489588221024457880512f2222253ac4190ee224fc53a89ab112a29a44be83f91271) (q (ReplayFast.packedGroup 5 0x2aac1e283c7140222b448a898d14fa29c41a6888694df0fcc4958a5712fa2334537894513ed27ae1e3881e946f261c40f816503aa28dc4f58a8d128d265e20880fd07e6265a420c40708160c8c40f83c71081279e20689e707ee24d40678a76951f207c5478259129d2a3e4a7881f151e03242064a8f903e2a3c4c3899102ca105a547c81f151e03242064a8f881e10641f58a8f134a101c149881f130e2b7c4de832313a6258c4ac841114c204cc43888ef082e017c0f4824d116a26dc4fa89a295bf207c4c38165082d26f62058417134a261c40f8215137a2b7c40f49bd84220fdc4de840c951f101c4748987134a105c5478a4c934b253c40f89a5019210324d2c4070812103c4d2829d06f222f44c3881f0ffe26444e749a5880e23a42048a4d130e105c4d2840b103e261c03c8077128e2b2c4e44991903e26444c34a9d953a0c6c53b48e991d20fcc20e48e9903e261c20683f7082623a451c841691d323a41fb841301fa1042474c419081e207c20683f7082609640cc8411049a2c744ab88e90262032448f82e3130e0f444ca83b7082e059410f8a6d135a2be44168856923f247c1268410937b207c0ff81fd082609644c389bd10f9247e205881f081a103c1fb8413019209644c38407082203f4438813114ee247c54e812915e6106420b816511362af444a8b0710d223840cc88f5163a01744138b0f128d2bce40f89871472105a475c40704ea23aa484c1fd03fe083c484481f903e103a475c2c311d5207e1fb83f9081a207c5798a83144a104c2088131146210641f98974946328c4203832312ae271c4a082e3126622ec58289c101de2432512c4130822253c541840b07e62894206813110be0fe42098aed109601c44e54a2587f2255c20c838b15e60f3c512893f0ee20fcc58c856d0cc6155450985e111a225a456e88a9103e253c2088a830816298c4c3841310e6103405b8a2f01fa04c4320840715da212c48f807113fe18b43bd85f5162e233c5538417117e2c5437388df1486228c0538ab111f620e455189871236299c4c489db105e248241cc839153d290e331855514261784468896915ba255c20c838b15e60f3c5128641163215b42088413081a04c4205881f129e18b446780fd1506298c2038aed07e601c442589ff0dce237c20b8b15130e22fc4548aa70bea1dec49f8771145e290c423849114fa2a7c57a8ad3101a2baa423ca430822207c579841312ae253c07e8a830816298c2038847081a04c457680b7125a2a741f98071109627fc20c838b079e0fc41a283ef06f60dc44fe88550832101c1bd8957130e0a2c54c890a90ab10644e08855109a) (ReplayFast.packedGroup 4 0x205c4cc49e187ee2782583c411132e207c58383f712112c1e47484170822207c583840d02622c545168407081e2a742aa8a130c5a27542fa88a7112e265c1078871041a19040fa877b140e255c20c893f0ee22a3c38a88c5081215ac41d8a5507122c944ec88590812101c2078411081a2a740988417162a207c5838997041e21c4105864103fe07d4503898702ca1dc420c8957106620d45078ae713e628dc55285e113a60f4413a88eb123222744fd89eb06020c14183890f0076238c50a83f110892a9639e8411103e2c1c2068131162a28b42fa883b080e102452a840f0aaa15ac5928a130c5a27544538897118a276450786d7154a2a3c38a8b1f15d228bc320877b12ae24fc44088770ffa22ac4f68a9713560fcc4958a5712fa23343c68a2b128a297a42ccae313e62a9c42c8997103e083c0ff81fd082e261c1fb8a9290b31cf455d86d7163e2ba454289ed10b217844f38837049a263242cc62d080e102452a85550ad617d42068a2f11021cf4474877b12ae24fc5478715103e1b5c43b87fd152e26ac537483791d2207c4ab8987080e20dc1da8858931b10641e8840f130e207c4e98407132e083c438820b01fa07fc5038417131a26544898b1d033a238c4b6802913f60fdc5604abb883223a440f8957130e101c1a283cf1576))) (q (ReplayFast.packedGroup 3 0x2224484894910fe23f44b888a1161603d44cc8a9513620624471882890e31064583840b07a2103c4c3881f13a6101c1918411081a04c44cb820f10e2083410581ff03fa07d4503841702ca102442089e115762a3c4038809031e205c5434a8f951e1c54583840b0822177c2aa8407081229542fa86410ad62714206840f15ee105c4cb8a07103e07d4107887102620c8c4c389d308320f44474884103fa07fc4f08abb0dae2c7c39e8a130c5a27544538897118a276455389dd0ef6255c49f877115c6219c5748a8513da27c41fb866293e31b5c39e88e90ef6255c49f8a8f0e2a207c4f888770ffa2a5c4d58a6e902f) (q (ReplayFast.packedGroup 1 0x9644a74997929e207c4cb8987082e28e42064997882203f440f899703fe07f44c3841702ca10642078407041e082c106840d02622c1c20589d310e2) (ReplayFast.packedGroup 0 0x2078a4507ee207c2094a45948a103240fc81f132e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008000800400000404000000000000000000000a000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008000800400000404000000000000000000000a000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008000800400000404000000000000000000000a000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 85, 87, 174, 182, 206, 219, 235, 251] 0x80008000800400000404000000000000000000000a000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
