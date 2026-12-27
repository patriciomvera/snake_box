import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc758723e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfcdf225c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12789e)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17e2ec4f89b)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13583a)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xd5da4346)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1111a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1328b4)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762744d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xeddd4254)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb6d66234)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x11fe38270)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 10 6 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1922a444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xced96242)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x420740c815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1025fd3f8)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac728e3)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x117e2844e)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xdcdb224a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2f45682d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10d613424)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x4f01e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf55e3258)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x126e46274)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 29 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e23a473869)) (.fork (leaf 0x14624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcad8e240)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xff5f73ec)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe45c124e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1a233c668cb)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x11562326a)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da394668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd9dac248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xba16c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x10ae0e264)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf15db256)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbbd702de)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13a844)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd259d338)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2b452825) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x105603262)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722644a889) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe9dcc252)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x11be3026e)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023c4768e9)) (.fork (leaf 0x13625449883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdf5b736c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x110619268)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x6b056)) (.fork (leaf 0x17e2844f88f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12e82c)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x13c848)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c728c9)) (.fork (leaf 0x20220438861) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x120810)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfe5f525e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148689288))) (.fork (.fork (leaf 0x10c151) (leaf 0xe35bf24e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba354668c5)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11462126a)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10f18d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd7da8248)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d893) (leaf 0x149862))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12b826)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb8d6a236)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x121e3c272)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d638c6586b)) (.fork (leaf 0x19626c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd0d9a244)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1035ff3fc)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe7dc838e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb0d5a2b2)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x1378be)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12681c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x10e615428)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x5b036)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf7de825a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x11e80c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x128e4a276)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 9 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1d239c64869)) (.fork (leaf 0x15224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121892)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x130830)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe5dc4250)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8d3)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x10a16f) (leaf 0x116e2626c)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11018f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdbdb024a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xba16c2a853)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10c611266)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x85)) (.fork (leaf 0x1ba2744d895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12c8a8)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xbdd742e6)) (leaf 0x1101b9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x125643484)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd45a1246)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x106e06262)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12a824)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xb4d62234)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x11de34270)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2644a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe05b9370)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622b448831) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11161b268)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x610a212422843084)) (.fork (leaf 0x17e27c4b88f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfb5ef3dc)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x12ce52278)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3785f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc7d8830e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x12f82e)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2744c895) (leaf 0x144858))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe2dbe24e)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3945a8a5)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x113e2026a)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x124818)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x112a23)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb7d68236)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1398c2)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13623445883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x122814)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xd219422825) (leaf 0x102dfe3fa)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3545a875)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac738e3)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x118e2a26c)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdd5b324a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10de14426)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14b866))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12d8aa)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc0d7a2f2)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13b8c6)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18628c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcbd9031e)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xba1340e80d)) (.fork (leaf 0x14227448821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xffdf83ee)) (leaf 0x3a43c86d0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe615429813) (leaf 0x128820)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c678cb)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x10716f) (leaf 0x13683c)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12589a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d22e454889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x133836)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf25dd256)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbcd722e2)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x124e42274)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15a2744888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x123816)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1422741081d)) (.fork (leaf 0x1171a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xeadce252)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11a804)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x138840)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a626c49883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdfdb836e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c456891) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x110e1a268)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x79072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfadee25c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xc4581300)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x12be50278)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 31 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x14622c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xc9d8c240)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e821) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfedf63ea)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2744a815) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe3dc024e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de39c678c7)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x114e2226a)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19e2444788b) (leaf 0x141852))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd8daa248)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xea1942a845)) (.fork (leaf 0x1722a452889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x105169) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb9d6c236)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x122e3e272)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd1d9c244)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x103e003fe)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1298a2)) (leaf 0x1be344678cb))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a228448889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdedb624c)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x6604c)) (.fork (leaf 0x14227c4d897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf8dea25a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x129e4c276)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3b47586b)) (.fork (leaf 0x15226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcdd94242)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c629451883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x101dfc260)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe65c5388)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x11762744c)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x11518f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdc5b124a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2944682d) (leaf 0x15687c))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10ce12422)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x87)) (.fork (leaf 0x1ba2f44e895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf45e1258)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11d88a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x125e44486)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 33 5 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd55a3246)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10760740c)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13e2744d893) (leaf 0x148860))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xecdd2254)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb5d64234)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x11ee36270)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe0dba372)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c4e89b)) (.fork (leaf 0x10e1b1) (leaf 0x63e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x111e1c268)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfbdf03de)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xc658523e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x12de54278)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc758730c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xfcdf23e2)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16a25449815) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe25bd24e)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x17a2d4568a5)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd65a5348)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1622b41882d)) (.fork (leaf 0x15229c52889) (leaf 0x153876))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x108e0a264)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762744d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xee5d5254)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11b806)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x139842)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 17 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x11e23445883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcf597242)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba1540e815)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x102dfe260)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe75c7250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11862926c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdcdb2362)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b44682d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x10de14266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x5602c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf5de4258)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13b846)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcb58f240)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422744c821) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xffdf825e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe45c1380)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac668cb)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x10616f) (leaf 0x115623444)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x12581a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d22c454889) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf1ddc256)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xbc5712e0)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13a8c4)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd2d9e33a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13e26c0f81b)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x105e04262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644a889) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea5cd252)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb355f2bc)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x11c63126e)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023c4768d1)) (.fork (leaf 0x13625c49883) (leaf 0x143856))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdfdb824c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b454831) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x110619430)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x73066)) (.fork (leaf 0x17e2844f81f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12e8ac)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x13c8c8)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c728a9)) (.fork (leaf 0x12622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x120890)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x12222408809)) (.fork (leaf 0x1822844f89d) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfedf625e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe35bf37c)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x114621440)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13e2444788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd85a9248)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x154878))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x109e0c416)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12b8a6)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb956b236)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12263d272)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd159b244)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x129822)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb155b2b4)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11a62d26e)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224446889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12689c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x134838)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf85e925a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x11e88c)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x12964b276)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c54869)) (.fork (leaf 0x19224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcd593242)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14e29451883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1308b0)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe65c5250)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11762726c)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11218f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdbdb035e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2f4568a5) (leaf 0x185703604))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10ce12266)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x7)) (.fork (leaf 0x13a26c4681d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf3de0258)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0x11d80a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x125e44274)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd4da2246)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x152874))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x107607262)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12a8a4)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x11e635270)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683504))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe0dba24c)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11161b434)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfbdf025c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x11f88e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x12d653278)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043c841) (leaf 0x13065927a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc8589310)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4e899) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x10615f) (leaf 0x12f8ae)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x106151) (leaf 0xe2dbe37a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c5b8a7)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2043e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x124898)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722a453889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10960b414)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1762744d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xeedd63aa)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb8569236)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12163b272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x122894)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1035ff260)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x111197) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe7dc8250)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3cc738e3)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x13783e)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdd5b3364)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10e615266)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x5a034)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf75e725a)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x106a0b) (leaf 0x128649276)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23a473869)) (.fork (leaf 0x13224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x121812)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1005f93f0)) (leaf 0x1111d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1458da))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1288a0)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac678cb)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1368bc)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1181ed)) (.fork (leaf 0x10d18f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdb5af24a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c2884f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1338b6)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x5)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12c828)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbd5732e4)) (leaf 0x3703e0600b916c2a04c038)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x125643274)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 3 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2744888d) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x123896)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x106605262)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22844c889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xeb5cf252)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1388c0)) (leaf 0x2023846e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe05b924c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c456891) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x110e1a432)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4d897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfb5ef25c)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc4d82302)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x12c651278)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18622c41803) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x109147) (leaf 0xca58d240)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f821) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619431843) (leaf 0xff5f725e)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe3dc037e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x114e22442)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd95ab248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10a60d418)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xba56d236)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12363f272)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 7 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd1d9c336)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x151872))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1318b2)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe95cb252)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb255d2b8)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x11b62f26e)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdf5b724c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da3345688d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x6a054)) (.fork (leaf 0x1be2844f897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf95eb25a)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x12a64d276)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19226444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xce595242)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xde13c1780f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1025fd260)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe6dc6250)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c728e3)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x117e2826c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x142854))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdc5b1360)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x20238440861)) (.fork (leaf 0x1da2b45282d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10d613266)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x4e01c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf4de2258)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x126645274)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2744680d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd5da4246)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x620bc1682b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x132834)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xed5d3254)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb6565234)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x11f637270)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12781e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17a2ec4e89b)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x111e1c436)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e27c4781f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfc5f13e0)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xc6d8623e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x13d84a)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ce67768a2c9dcf3b9c50e4f379dce286a774cee9141d3b767748a0c9de727fc7798edd13e13cd677989ec9e6723643204f3191ba14fa797c8d90a653cb646e84a49e57237422a4f2991b2111a793c8d908893c9646c84429e47236c1064f2191b6026278fc8db012d3c7647988b31e37194c3fb4f198dee23c278bc2e105a13c566ea8eae9e273ae424086ff08ed3c4608288e09e1f2f0c75e8bc49e1b2ae42988aba9e1716f42df85c10b863ad437786f112013c260c488e49e0f236c76f81489e0b02140404f038faa1f5c7584f0191c615bc2b6869f048610f402888de9dff05cc2b74db191da09146d8824c9dfb238c2b6896b0ad53bee5128a271db312344734ed3894223c276acaab1d762ab2771cac915963b7e472814711d214f44794edb957224ec55d4ed795ae3b0c56c4ee5898e23aa77bca97152a29a449a8a6a9de329fc0778a809df33be45488a7f15023bac77c8eef1dc22a447788a3f149e298477c8ee11dda2a447788a9314ee29e45348a6b14ba293477b8a3c9dd7294c4998a549de32a0453f8a35125228da77ccef91de23b845288eef14863bac5198ee714463b9476b8edb1dbe3b8c76a8ed31af635e44d94ed39da6270276aced5139d3b8e77189d89dbf3b7c4f34edb9db627da76bced7140d3b967728a149de33b847778eed1dce3ba45328a6714a629545278a3f148228d451b8a2f143a283c7788edd1db227bc4f889eb13be38cc4ee4ef193fe27e44fd80f91de13be67708eef1dda29ec53e8a6914d63bd45308a4f14823bde5168a25124a289a77aca6b14d2294c4978a549de73bcc4ed8eb713b93bce76c89de9de313d44704ee1948a3b045234eef9dda3bac5184eed9dda3bbc7708edd1db2280450189fb13de27c44f589df1c622772777cee914213bb67738a1e9dd73bac7748ee514253bae7738a209dd3282475f8a0a9dcf285c75c8a189dcb3b5c7708a049daf3b6c76b89f49db73b7c76d89e49dbf3b8c76f89d69dc73b8c7728d791aee26c2772ced3137d3b8e76a89cc9dc33b5c76e89f29daf3b6c76b89e29db73b7c76d89d49dbf3b7c7708d771aea26ba770ced313793b7e76a89ca9dbb3b5c76c89e09daf3b6c76b89d29db73b6c76e8d751ae626b276eced313753b6e76a89c89db33b5c4e88ed91db635c46b789a89db73b4c4db4ed99daa271276bced71db235cc6b889aa9db33b4c4dc4ed7938e3b5646d89c29da7235c4da4ed1801225a40054ecf8012259c0054ecd801225940054ecb8012258c0054ec98012257c0054ec7801225240054ec5800a24440034ec3800a243c0034ec1800a24340034ebf800a242c0034ebd800224240014ebb8002241c0014eb9800224140014eb78002240c0014eb591ba236447e4eb391b6235c47d4eb191b2237447c4eaf91ae236c47b4ead91a6002a755c8d100153aa6463800a9d4f21d40054ea590e6002a751c87100153a86437800a9d3f21b40054e9d8f6e002a74dc665000d3a6633180069d2f19840034e958cbe001a749c65d000d3a4632d80069d1f19640034e8d8cae001a745c62700053a2631280029d0f188c0014e858c42000a741c61f00053a0630d800a9cff18640054e7d8c2e002a73dc615001539e62aa80069cef154c0034e758aa2001a739c54f000d39c62a680069cdf152c0034e6d8a92001a735c547000d39a62a280069ccf150c0034e658a3a000a731c51b0005398625c80069cbf12dc0034e5d896a001a72dc4b3000d396625880069caf12bc0034e55895a001a729c4ab000d394625480069c9f11d40014e4d88e6000a725c4710005392623780069c8f11b40034e4588d6001a721c469000d390623380069c7f11940034e3d88c6001a71dc461000d38e622f80069c6f10a40014e35884e000a719c425000538c621180029c5f001c21080049c5b001c20f80049c57001c20e80049c53001c20d80049c4f001c20c80049c4b001c20b80049c47000c20a80009c43000c20980009c3f000c20880009c3b000c20780009c37000c20680009c33000c20580009c2f0024204800a9c2b0024203800a9c2710140044e1188060022707c3ff001138361f880089c170fbc0044e0987da0022703c3eb001138161f480089c070e840044e01873e00226ffc39d001137f61cd80089bf70c2c0044df9843a00126fbc21b000937d610c80049be7085c0024df1842a00126f7c213000937b610880049bd707c40004de983da00226f3c1eb001137960ad80049bc705640024de182ae00126efc155000937760a980049bb705440024dd9829e00126ebc14d0009375609880009ba704bc0004dd1825a00026e7c12b0001373605780049b9702b40024dc9815600126e3c0a90009371605380049b8702940024dc1814600126dfc0a1000936f603f80009b7701f40004db980f600026dbc077000936d603a80049b6701cc0024db180e200126d7c06f000936b603680049b5701ac0024da980d200126d3c0670009369601a80009b4700cc0004da1806200026cfc02f0001367601680009b3700ac0004d99805200026cbc027000136560028025000d364e0028023000d36460028021000d363e002801f000d3636002801d000d362e002801b000d362600080170005361e00080150005361600080130005360e000801100053606000800f000535fe000800d0005) (ReplayFast.packedGroup 6 0x3f4475a50118076238c01c88df1b32365c6cd8daf1b5a3c7c80888e511c6237c470810503ce23ac2fa8fc8a01340246a84f91a012353a80ad01511dd3c7e78f8f91007600f401c88df1b5e366c6cb901711ea238c1fe88eb0bea12fc2ef90191ff1406e40388051201406630688eaa02f00e446f8f1f0076238c6d78d9b1b2e40427edc7af11e13f9645788a712013f161ec83cc9e0f1ff44794e659d163992749c8df0bea12fc2714e1791c617d47e84fd3915e182c46a4fd191c615a473785669e4323cc3fc89a70ff93e467c88f1f01fe3b4c01d803d11da00e446f8daf007e366c6ce8d971b32362c6bf8f210136006418383931fa23f4c47a8fe111c623b442488f10f5e19b43528e1711d6238c42485f5097e18347dc85050ad239bc7494e179f46384c1358867060a385c1c84fd39e3e00ec471803911be36bc6cd8d97202323c480888eb0bea12fc30685e6a00340044714fd19b3a366c01e88ed0076238c6cc8d971b5e00e446f8f1f1da63f4447a88491fc223c43d78f91007e3afc75b8fd311d53f4675b88f10f5e3b4c7e888eb0bea12fc30685de9ffb3ff446f5003897a11da7c8c03b11c600f47c88f1f007236bc6cd8d9711d6400c7fc50058f2e1e1c1684f919e3e3b4c6d78d9b1b2e3adc47887af1f220ff447a90051fa13e464758f1f0076238c01e88ed007200fc6ce8d991fae3e427fecfe11ffa23aa7e3cff10e853c7e78f8fc711c203f47e5803b11c600f447680391b5e00fc6cd8d9d1b2e366475f8fa311e63c1c47a88f10f560ff447a88e311da237c75b88491fc23f4c4754f0790c63c1a749ce571f293c1e424866d105d3f4e47185f51fa611f44734fd3a01a23c4479865311c63f4c78388e70a563a4a78fc8e101fa3f2c01d88e3007a36bc6cd8d9711ca3fbc7d18f1f1ff23b7c7e24f0791e21d2c7428eb10a4a239a78fcd8d1b1636046bf8f1f1e0e02741cb814a9f8f00ec01c803f11c23f2c01e8fc711da238c46f8ebf1fca137426c85dd11d53f9642488e311d617d447887ab1fca15a48068e6f1d263f7c3238eb5090a239a7e3c8e11f9603f4478803b11c600f4476803911be23ac7e3803911d6237c4788daf1b36365c4728fef1f460e2c76f8fda9f8f21243368fc6a02b0a9c4a682a89d27396c74950139d6a3e54334862b0d4d40467f78fa31dbe219c7fb500f9a760f7c69e4fd191e223947f78fa307163b7c78e8fd111e6269c38686530e85403647686a313221a82805c765120140266a58ecd1a99401e4ae82d69f873f0c46f5005807200ec475900391c6237c2fa84bf0c1a177a800ce671cd215927ffc8490cda20ba7edceb71afe3f6a7f8c70d1fe13f1e75b8d7f1f8e3c0c4164fe99fd2237a7c8c7b31da6237c7fe8f9111e53ff646f85f5097e13827fdce630b713fe6476866d10923e8c433882e9c9f393c7584ff791e61f2478e4ff591e21e743a54fe18f0e3f827f9ce630acd3f0e47585f51f853fc63858eb09fdf064c4724fed9cba39c475a4feb8da61b544804fc19f8223b27f4c4e112fa137a7f3c7970f0e0b4a7f2c56711c539967328eb09fc70cd44a683369fc31e3c3cb88ef051a0b42749ce931d693f7e478874b133a1d1274dce9b1d693f765b581c916d93e4647886531f213f6e7e38fd09fb31b144c886c29faf237c2fa8fbc9fab238c47685650d4a39d47ca4fc98bc623aa7e2c8f307163f2c01c88df1d6e35fc0dc81b311e23f141fe8fc911d53f1647988f10ca60e2c01d88e3007a23b401c88df1b5a00fc75f8d9d1b2e366475b88eb0bea3ef47e183031f2213842608fd11f8a00e446f803b007a3ee44764fc591ea3f141e183cb11ce256c14d83db0a563e167c288ee9fa7159c4714fd191e63e5c78e4fcf8e223ac27e6c66d105d3f2e04a88e9094623c27e4c8f51e3a3e5c7e3c70d098211da7e2c30d06263c7447a4fb991c617d47dc4f918f1e1e5c4778f9105a13f0e7de88df1e220b4c25f879709c13f063348fbf8c621a8a7dec8df0f0e13142704fbb91d223c42518f1e9f73238c21d88490acd3ede112821f1d5d3ed6044848f11dd3ece75d85250a3d3ec647a889711093ebe4748143038d3eb675d85250a3d3eae3a5898f0e913ea60d388e89f4f1cac4cc872c9f4b23c43aa88a90e893e8e0c688e49f433b4443488af11a93e7e47386d30daa162c2c98891111e24042e68f9d8b963e527cdc6c7131a1b2a7ccc89711360a8a7cbc7d10fa63ac27cac6d70da23ad27c9c68310c21b0a7c8c8f105220a343a188b311e93e3e27288de9f1b1e643cf89009f170f9446188e89f071d4c7c14f8985ce0b447c3c29705323aba7c2cf730e623e0e3ab8eb49f0313a446f4f7f812606f27bec10d021e3aca7bdc8a5112e0f2a7bcc8b311e13dde37a86f91d613dd618188f10ea61d327b9c8ef0e5a3a4c3984f719ed63dbe147828b1d5d3db604280e09ed708a478b4f69852a0a4c7574f6784de09d47594f659ada35f2787cf0f179d3d8e7878bcc9ec33c3c5e54f5f9e1e2f227aecf0f178d3b5e76b8ae29eb73b5c5704f599dae2b7a7abced715b93d5676b8ada9dc73b8c56a4f539dc62b4a7a8cee315a13d3e7718ace9e9b3b8c5664ed59daa2ada7a5ced515693d2676a8ab29e8f3b545584f459daa2aba7a1cef9154d3d067708a4e9e7f3b845264f3d9dc2292a79dcee11491)) (q (ReplayFast.packedGroup 6 0x10aa888c6a511d9443e47385c10b1d443647782e705da23b431e8734a217346c4318d1ca21330dc13b8c38a20f2dac2e28b6ca20b239c2df852b0b25440e6428759190d37c647682451be2091a880cf6f05c60b5a87fcec51d6543f65d48ef5174d43ee5bc8b7b16d62db45af894716ad43e661b86d9187143de2d888e8a1eb0b3c49682d8a1e7092447650f191be038449580dea1df17b42ee50ed90d623ca875c8ed21d3093448a8248a1cf080c4775061a0c2114c47050e59086427a7a1c8f521ba3f8c7a150e391da12243c890ad9f2a42b475a50e18322239286fc891111e240286ec897113623bc1018330a1b70b544a882cea1b31d543a889009de7080c1ec83309e87222437b88ee9de30e240b0836c9deb23ac77a81e711c93bd630688e09dc30bf417f88e11ddf127c2804eed91da390472386a09df30ad43ac88ee9e7f0c341b783309e833adc2154ed591ce164c4c2858e9dc714a42c54ed791d214e42df85b29db71bfc37e8eb0a1ab435476d8ed71dc63d2c5638ed51e823cfc77c8eed1dde3b845538a951552294c77a8ef114aa294c54b8a95144a289c06184d711bd3bc65168a411de229545298a97152a28d451b80ed09da2382778ca4f147a29345318a771de22a3279fcf3f14ba3d0c77b8a729e833d0c77b8f4114ee2a3c77c8aa89db72b9457750d596062c0486a8af11db62bca86acf4b15863d4c7ad8ee995ca2bb27a5cf4b1dd23b9c54790d51e8229e2774caa51dce2a2453f8a8115462a5c49b8a949dcf435453a8a731dea435e79e8a58a1ab3cf479f8a5e9e7b3cf486a90d71dce3ba48698ef2a1af3bec51550d5a17a28ea869d0d311c227e422989faa1a727e483089faa1a32ed47638bb6a19f2fc47628bf2a19b2ffc8668bff045a3002866c8ed0ce230027edcfdb11c232c41818cb29fb732c47ed8cb2a19734448278d12a01f403c69e83db1a75403e80788f49e7335747678d5ea19335947688d669e833cfc5318f41217a3bbc51f4f3f9e7e432477d8f38a19342f451e4efb944a239c5138efb1f6a237a863c8f117c619545f250c5837a23a2861c8e7112a4306297858aa17f23940cd80571f4542f651a8fcb146d42ee54a8a97217314542898eb4a16f30c46228c47186e30e46158957184542d621784e09bb323940c48dd9031942ce75a90b19d823aca857c4350add42b631b86aaa1570f6c43c83cca15317042df8f94a1433af411390a0a14f1b9448050a58d861b3422790951d6a1b7448050a388fa120424188df11de0f6417181fb0545425636d9094a14307e40f9509f9066265c416509d890a165284dc59111cd426640c8800a12f33d419f8cf6a12b1b8475a5093908620c2848cedf1f9616bc0de508f8cda2104418508d85021b64476508b8cfa1a0c1685089a10617347f550878e5623ba842c58911cd420e2e785d31f294206141827d1d6541fe47a88831336222a83ec1c711d141ee1e488f4a0f323d445987c9110541de3e187c51d6141d62b488e2a0e719b417388eca0b72384281905b20e3142475a506d91da09346d88339066237dc836506f9efa0124071506d9bc23aca835c5ef0bda17cc46f88e3009a038a834c6530e99419e27388dea0cb19ec3408eb0a0c702d4470506180ca239282fc31b06323aba82ecfdb11c1416e47085031ca2140282ccf67048d415e39688ee9d3723c43a68e9b0e854156424884d04060912829ccf5101a33da828c8410ce620b2827c37f109623b2799c8ed11de3dcc39682071e6541365b581d116d9412e28b85191201412623f84e09b3715dc2ba89009f9f1c4c7e74d97916623ca6d6c039007636b447188df11d617d425f85dc9b5b238401d88e30072237c6d68d971b3223946cd8e93021623a447586090bea178a807cd3b1a7a403c44c88eea08f17d42ee50458ed21d8c75a5043927a063a820c80f10262402809d01311d940fe7f88882a07b1d1c478503b8f9a1f2c7585039963e2cca81bc7a50eed40d624985b4a04723cc29d9022a06723c4459870b20631944817c74d12f21d1a816c10911c140ae39a88eea0531d344bd874aa04f237c72e8e5909bd40961a288fea04723cc45a8f9720431fec4c687fea03f149c28f501d8ec2240280ccd251d96349a74dce551d353f0e18683cca02f33d467b881910363ad27e3c8f10ca622cc7e34e9391c23f9e0f0810aa003042c4704ffd8bea23aa78fceb50c6e1cd26cec8f10f423eaa7fcc8e1124e0412769c2d312b20b3a7e5cfcb1da62382808cc5b18dd3b2665e8ec9197d3e466a38f909b3700ec01e803911be36bc6cd8d97202223ac47185f511da21244728ff90cda20bc433818f036e23a430485e2a023404447a83fd1b2e367478f88e5202223d401d88e3007a23b401c8dad007e366475f8eb710923ff480088eb11da238c47a884911be3f9c74990171cae23bc7e1866b0d4a3e5447188ed109217d47e8500191be23b47f388f511c623840828fcb03ce249c47588e90bea405c4778fc3098a19ac27186a51cae1b4475a90011faa16e27fdc95b07953f062dc88e89faf0c341e24fd591da1a943688fed1fa93f0e14682cea02f238c2fa900d11da18dc24390169ffb237c4768fe7201a238c7fe8fc311c23f2c0f3892711d623a42fa8fd709c2137c16784c1051a23bc7e086371d62159c7f68ffaa02f) (q (ReplayFast.packedGroup 6 0x3c3e5c88f0ea4772e4c787523996d22df291bcb6716f948d65b48b7ea4672cec5a85231967a2d4a86ad0d5165948be86a8b2a9e7b2a147aa4f4b9e963cf452d4f4b94ae29c27b2cd551ec93d266a98f649ea735546ac4f5b9aa63562916d22d16293ba69168b12a1ab48b486a8b169eaf3d5c57d522da45a3ba47ad8f531e923d2c562522d9eae2bfa915cf5715f93d966ab8f64a0133524804500f9a72403a914cd37201d447e69a911ea44f34cc88f50199a1e4062912cd0d2031434e68590d29fb734248694f359a0e3cd276eccaf1db93cde6568f369d9332ac7648fdb196d3b267648cc2a4473144910cc3b243f309490ed0cd18213d1e5f08f469e9f2f7c7a74f5197ba3d42863cbdb1ea1433e5eb8f58a19b3d7486690cf17aa431c5f350cfa19e2fd2866d0cd18053c3e5d28f0e9ec72e8c7b14f6197423d8287ecb9f1ec143465cd8f5e9ebb486c7ae90d1173243f45d550d1a1a22ee290dcb8324332dbc90bcb59242b2d0c909cb3124232c747a2cb091e9b483c57a4f55953642f2907d0cb241e3d547a68abd15323d12907cae515cd432e5418f3994ae29b279dc9eb1e7543264f48f3a9ecb3d948648f391ac543268648d6a9ecb3d948658f391ac1432e8648d68a033406469190cb1a31406680c8d2ca1a7434c69090cb1a2d434e80c8d2a9e6b3cd468f90cb1a293cd680c8d289dbb3b747ed8cba9dbb3b246634f379e6e3f6c65c4f379d92331277dcefb1fb632d277dcec919813d1e7a38efb218e2fba77dd0cf17f93d1e8668c0a9e9f3d3c7a390c717d93d1e8678bfa9e9f43346044f519ea23d3c8638bea9e9f433c5fc4f51a19a301a7accf591ea2431c5f44f51a19e2fda7acd0cd18093c3e7878f5921fa2eca7acd0d117813d8e7b18f5921fa2ec27acd0d1177d3d867b08f5921fa2eba7acd0d117793d7e7af8f5921fa2eb27acd0d117753d5e7ab8f591e922b047a84f5795ca2baa85ed0bd1eae3d3c7a38abea17b2b945744f3b9e7642f477d8f371dba3cd4869520d887a447446f520b994e0ba465250a78f5623c2852c5bd0b82170c2df90a50c923ad422786c7212a429a7eace5d1fa9482647688df009a038c070824312424202903c3e520d223ca902cebb02ce0514099509991e6192484c52039d7a19e43278628a21b0b8c88652019d7211ec23b505d91e6166c2cb87f69f9b21247e650e7912a226c44b90e7067147fe8ff830320b947fe3b582d4a1470a5c85151fd9d7202c40498080a1bb225486e4fc391ea0f647e1501f9d76407a8fdc79d0f561ea483182d69da33b4446a504991be13048244fd39da23f4a8fcc3fd105d47de77a860e9f5322cc47a88c1117e3ea41e14f1389a23c4a6d9c8e11b6636a408551f591ce164c4bb8590a3e723d41e5895d078d3fce7f988e29ff33fe481651f1879623d28f7c3c311e947b61e688f4a3d716dc47451e98b6623a28f3c58f11cd47962c688e6a3c7164c47351e18b6a23a28efcec70c3947762b788e2a3b70a8c47751d99d7a18a2765cecb10ed475e3fc88f2a3ab20044794ecd9d9a23228e9cec50ccd47463fb88f2a39f1ffc47951cd9d9e10028e5c0e511bd472627088dea38f137c46f51c589c6237a8e1c5e111d547062ee88eaa37f3b0425d51bd8e6623ba8ddc74b11e146e63a288f0a36f1d3447851b58e5e23ba7d0c7a31f413cb67e58f2c9e633b7c79851b39d7a07ca8d8c73111dd46be35588eca35b1aa447651ab9d7604ca8d4c2a111dd469e15288eea34b0a9c47751a3855623ba8d0c2a911dd467e7618556a33b3ae4040519b81be237a8ccc0e911bd465e07088dea32b038c46f519381ce237a8c8c24511d9463e75b8036a31b063c472518b848623b28c4cecb0745461e0c588e4a30b05fc471518382f2238a8c0cebf00f145fe0ba88e2a2fb05ec471517b82fa238a8bccebb0a3d45de0e088e8a2eb070c4745173837e23a28b8cec703dd45be0e288e8a2db0934476516b849623b28b4c24711d9459e2b288e2a2cb15b447151638ace238a8b0c6a311d9457e76788cea2bb1a9c476515b8e8623c28acc88711e9455e44588f4a2ab3b4446a5153910623d28a8c5e311d5453e2c588e6a29b222447a514b910a23d28a4c10311c1451e08088e0a28b0f1447a51438a0a23827d5cfab11e144fe75c8476a28314044704eeb8bca23aa86bc5df11d53b9e2ed88eaa23b014402788ed0882238a7a4cf49223a2a7c5508a97152a3bdc773911d153e3bdc54a8a97154214345408a8514de435c5298ee514a93b9e46f811514fe2a1453790d714a602f452a511da23a3b9c5408a7f1dd63b9c53f9141223a44fc86b8a7114ae3cec85e8efb1e6e3b748698f3513d2245c4f551419dce29fc88e88df14d629bc89f90d69dd729a45378eeb21ad44fe52980b714a944f66429045190d44ee2ee88eaa273239c24588970a62162a89bc17711c544d611982391d5d44ce06080bf1d5d44c646f85ef09163e3a897c2ed0efa0b4a896c8e502ce0514784512b91ca050c0cb8feea25323840f0805d0201449e1888eaea24b041c47051239b6a3aca890c833132620aa869d0d313f93b9e7738a88a01f403c6a0511fa01e34fa88ecee715153bee77d8a28a17b42f451c511b90b220ca88cc8ed009636dc123511791de18f43c8872ca22b239c244910ea22720ac417903b0d2a) (ReplayFast.packedGroup 6 0x4e943cb82f111d94e963c988eea74701148c753a19bf20ae47594e459c8e39148e3539f8c9e3ac29cece8f23a1374e7848dd325194e6e4768f951d6a18e48d75397a72e23a29ccc7bb22b14e5e45a92e2a72b127c2dd5341811e4d02768c8b11da139568ad9337236e395475a539399de4974990939199fe3394675538f8c5a47629c6cb1903462c6a9c5cb6b0b8e2db29c4cb25270f2c1c911538591ce17042448ef6a17b0f748e64ef791ce47944c191e6a06b23a47ca90a920693d2e7a58ef721794e0e864911d1e754e067608f94a6ff305c615537d963215cc58d537b9632067c58d537991c63acc94d8047230940be4788f83205e3eac32584951d6940be81788f0a6ef238c295857322c94dd666c8ceaa6e73d6c7a4537196822d229b7ce531d694db608788e0a6d71f549b1536996d617245b65367a3c239ac87b4ed190ca3b429b2d02b1cb6415a9b1c63123b14d8611b82311d5d4d7e363898b0d914d7622786c6a6b739ac73c8f20a6b33184633535797a208245e9528f994a4a3c653535597a24a145e95353a36e39548ad53518c7a1fba9a7cb6b0ba22db29a6c4971d694d2e2909178a68b16f49a252e391d216fc9715349952e2a5409181271d654d1e75a8f830c8e1d3a9a2c5c312014d0e63e8c8ea683020c8ce533f991e327299ec2fd11c14cee75c8eaea6730184957533791e2191c8db8e970d994cd66fe88fea6673e5475a86470d994cc617182d0a65f458c7219164a65b20f44238900a6573374994cced19f94c9e17e90f4a64b194c43086cca6473be47595321a44a3f6c80492271eb63e447a4531f84c209ac87a531d8b823ad298dc2d512a60b4298ccb4916bd4c5e888898922b94c56240913ea627395424b920711d14c462448736a61f399c8fa530d8a56453a985c5c1092e4782984c8f11f063ad432391b6a60f11f489f5305887244447249074a60718f4980d1611c8a46ba78fc8ef1f0a3e0c2448f1ea5ff10dc2849066a5fb3e0c75a863723794bee4708507092a450a97cc3711de14bde477863d1146415a97ac49b227d4bce46f878f0876237c24585f723914bc64778eb51f0612248de52ef914a0f7c4774e59a29e396484d52c5a58a23a288bc8ef1146445a976c0b901763aba975d285040a23ba876d0ed07121b0a974c31d065647b2973c8ed06e601348c852e5834e069494652e38a7247aa752c86522a93a867508ea5105d4b8641d8834a5770f6495d518591c6460c49c9184a5bf238c6f8929b23054b762188f40a5b7058c7575021a04223ca96cc7cf11e54b5e8b4894b22d54b5646f84870a0e3e3a969d0ed07124b4675a8f950c921b32967c77b0f0a406a966c52d23c94b2e3de87bf1d614b2631991d8a58f17b42f350ada15a23b2730c8ef0912479c73091b0a58b124c2e092c39f82261c8f052b58f7a4ad2960c80910163ad295fc161208e238a76cced911bd4af677a91c2a08723948218fa2a5770f7c8a552b9908620da95bc22901764a4a95ac6352405449e1879126a56707740f188fea56307dc8d952af808202ec0af918ea55b04f48bd52aba3de4aa60d381a51d5d4a9e476804525314a9677a8ee6a547180c2f491c2a543075c8e1529f828a46aa94ed17f127e44da94dc19703363aca94cc8ed04060df48c852979092427a94ac8e30096066c8be5293808605a48c75291899244fa947c2f50f2223ba946c23b047a3aba945c7c7251319348ec52878f061df43c088ed11be0dcc0269168a50b081c31f88eca1a323ac2f69150a333237c8cc892323293d8690d923716ee49d47878b891ec2433c91e8b6321a2306493b924316f23d44621927920222e3462b8c691ec63d3c60d8c2f188a3164635924b18fe49446479253193a495c79b922519a2402466e8f5319da3d9467e8f911fb6489a941c08723954a0666b8ce89df733346548efaa4ff322464c5221a44231ea93ecc6318f549ee6318c76a4f330f462950cda19a309a93bcc13184d3d466098c2ca1a343447a850cfa1a2433a93acb71170949ce5b88b8aa42748445ad521b968a2d6a7aecb4516c13d167a28b32a41f483c5884f5995ee2c427afd20f1615488e57b8b0aa44348849118c64a443487c9108c54a43f487490f8c3ea43b433490e8c28a19b43347af8f591eba2f62866d0cd18293d7e90c8f5f24362e7290cd21724322e1a90bd215242e2dca90ad211242a2d72908d21124262d1a908cf4524222cd27a2cf4d1e8a2c827a6d20f1e9a2c32782ceb91b0a3da4782520f9eaa483c57c50ef91d6058487788e2a0df363c6c688df016a41ba938cd811afe3adc02f8fb7006d42ce14186df0dd209f485950038e1a11f475c849b2005408e70f8e1b20453b3e2fc8ecf0f1a214c45088cea4df184c29a526d8f6a1172935c8c50e2d49a64628540a4cf23142535265919a1762931c8cd08b14986465857ca4bf07a40ed500f8612083a79cc309013d432e1cb83949e7b0f9c1a64f4b9e963cf285ecf4b150a42f48658a9c9eab3d2c7aa8f39150d406680c900ea45340649145225a44a48a292eccf31a05496e6788d02a4b333cc680525799e2340292accd319c5494e6698ce0a4a3328476e524f99063252926cc811929492e6418c92a4933204649524798b631c2922cc5d18dd490e6198c48a48330d4624523f986a312a91ecf47183d)))) (q (q (ReplayFast.packedGroup 6 0x3b22a5bc8df1f1e25ac83354b581224002a59ce771d6952c664282b9190d4d266c98d91152e2a549a4811711be4fb447054af8c0a238299fd33f1e6d52b680b88f2a95730dc8468c38a95341dc31a91d8a94f30e461b827f294b43e44764f0d986e255c61c527fa4fe3c32a51cef5200152868298ceb19aa3362a4fc4d309a240eaa4ec7cd10553e4e3298f92a9370b84477549991d63b9c4bf9150a92f045428988dea5df4bbc4735307893a4c1a78dc8611e355016a0288dea92b3ddc98a5493845a19c447654919bea3acaa47c8e916aa441ca46cb5f16e94fa6471843b27d1509e46f8a6b284d522e64e92271e6e3f6c995d41b26553f7667e8fdaa09b41347ee88fea20b239c2fb9104a9131c143848eb0a90f1c2424e913ea90b010c8c850fb96f643ec5aa8b5ea90707dc1275369885e3d029c5d38b26d23ad2812ccf519ee425c812548196d650345b654459f2e5112a3fc36f11d951f609f853111c551ee05880b31d5d43a61a388f31d6620648745479912e517a88ccdf122323acaa3bcc8f19fa32746768f3728eb506c66e54738be2213c8af54718fc6453aa37c4d309a23ac2a36c8ef0402469a8a4d14712564522a35cfcb22b551a67c188f0a8cf239c09c813b11c617b48a754658f3a456aa31c8b71119469e47791a31246469aa2fc8ef0406517aa30d04711d5517e47782ef2345516ea2d88eaa1ef181487b545d80b23fe276cc5ef091647227dacfb51db15156471837328a9516e2f691c0a8b3225c4465457916a2232a2ac04d226d4166476822320b143a675f8eb49be737cc6fa90e8a8a723b4101906ca8a319448ec544f80ae4fe2a26c8951119512e474916f124e45da8c6c8e5231a246c87052eba5d618d48ed5443909220da834c79d20d14db62f784d526da510aa24c64b2079511e3dd944591662232a1ec7bb28794db626284cf26da237aa21c8df0bda17cc471804723295106471813f22f950fe2f685f3230537067888dc1228d393e1fe8f6a9c6f38dc7448e4ea87b22cc7f8888ca877308c6208c4321f2303c93b543985c60a4498d5301a35e4c0474b8eb4a86f132c97a5435916a454a8cbd1971b8a4652838c50720e150ce1018f98a86323b4101836f232150be89b8ddd230550b6088811311fd50ae6fc8eb2a853238c297884322c53f5e47a83d91fad509e7a58f55279229faa12cf6f2661508e7618eb4a42f02d446f8ee51dd53bee3c587951201494697588ec9eaf4a149ec91d8a36b23bc81591b4a72723ac262913aa217442c9c94f3b9e762c1c47288e315e64dec7ab8b0f16454c868859320a417482c9284f0d9e1a482c77d4f35a2163cd2764d20b1d9148ae79d922aa19f4d5486750c7a6aa431a9abcf3b26ae485c5c54f4fa6aa3d3a91ed35524793ba679d8ee8a8433cec7ab520fa6ae3cec907522d9e7648b290ecf3b26aa4d5c90e50cda6ae3cec9aa90cca4273cec9ab9212a42b3cec9ab9214a43f4d5c79d9355243e314a7afd3571e763d7a90ccf3b26ae4862a0fd3571e76485c5c24f459e764d5c7a24f4d9e764d5c7a64f559e764d5c7aa4f4b9e764d5c7a54f619e1a4d54885920b1ec1484679d935724222d82919d22f246548c69179230a4433cec9aa9357244148968859224a033442c80c5229a21648a2869d10b21a53f6e8858fdaa4ab3c3492a52539e1a494a79bd20b1e6d3b769058ca31db950767868ccea8373c3466854198982130c75854178f2a457a942d285041223baa0ac4c109863c0aa09c8ef1d624ffc3189056a82343ec59f8b48a81f20e441f8900a81b17542e88eb4a8170dac682540991ce170476a540791e63ad496086491e0d50168c989132395500e3279362a80346d44c491b0a7ff1c043818eb0a733224c9cc53fd91c202d489253fb9be63aca9fcd18712823fba9fbcc37216630e27dacfb511cd4fd6113822b1d5d4fce47a88b722a54fc624b903ca7df23bc1719014a7db2a5c2868a94a7d723ac30285daa7d317dc8b153e7a6ae3cec5838f44a7cb09c413988fea7c71e743bb53e1a2124f7e6158c0d182d4f768858cef272249749148fdb27a740249138f9127a54f6e41593d98cd219bc75853d785b24c6c11892eca51f19b441850d5908220d29e8c5ed11cd4e0e853879d1da548be79d922f27062c1486493d121a94e0e77490d4a1934dec5784f0d99924b646654f3b95722aec79d8f0d11cd3cee09f88e2a217442c4795357a6ae3cec90690c8a6af238c9ab8f3b2706237c21f90c8a6af23b486480531e754d569aa935711dd482e6538ca527aa482c94788eca7ab4e9446f53d39ab63d929e8cf5724594bf697e88eea79f132c24c913ea79b220443f91d0a55b065c95653cb916a1f2444653c9952e045454a539da73a473a9e3c05d0f4a23829e2c2e305b538ce7258e331d614f0e758903b0a763eb2985d30b11d14f0602f93baa77f22dc46191eca77b238c7588525265d4eee020918ea77314948b151419c6638c48a05143a28638ec8a053b791ea22dc8a653b592e6471297fd2ff11bd4ece47792850916415a815c97520554ec674b8e9123694ebe9d689732599416e4708eb5089e416a6d6cdad00aa463a966c8e70b7e4b329d6c8e70b7e14b484d53ab91da212c8884ea791e6216475391d4a75344447489160a74f453c73891e6a61b239c2fb930ca74b) (ReplayFast.packedGroup 6 0x1bcc47855cbaa1e30baae4c8ef0f1e122c84355c787b20c347eb894523d9522e647948aab8b0b8c05a82d4ab8719cc33b8eb0ab83258483d4f559eaa3d2c9f68a80a39f3c1c4c791ceab7f059c0b48f86ab7b0bdc16f82d2aa330b74a8c559591be043caca55bb91d617bc89d55b9986e420461c55b7988a42dc61b8c392b02305c36f94812b6b43f45ba8b88ab6730dca118c38ab63507466c55af84c2096c87955ad9ea2544aad5d06104ba1b0aa94d10f2a513d8e09c83309b8f476c6e391a2a1fb557487e4f0faaba48e45b28f0f16f248f45c692431ec64044a879249185e5314622925718b254cc99050cfaaba433aad4d55d1ec548eeaae923aab4f5574787521daaba4872866d55d2199487eaae921e9ec355747b0516784ee45a26cdcd9b22cd56963e488611069568e8f3914f238e38ec7f655a199ca23cc9aa8ced2216497466c932119aa414c67e553791ce122ca9b559f8cda23b414682e121155676060805d231d566e4788f8b1e3556661e983d72a85565e1eb91ccab2b237c0239198a65723d444b86f722b1491660b8c31216e48fc62c924518d6492463e94c5191e495ca74932b2641564e2929440ab2323d43839152ab1f12fc2f785e6ab1b1f14a6e537196f243ec8839370ab171f14872530191ce42a48fa50ad91da3e548568439262d396e72d87290e464c02ac4d04f0fb24b6419855879f16475aa06d40d11cd561647888bf093a54f2ac1cb190af22c6aac0cc370dd230e2abfcb77167e486aa59d32f2966459279ac8f323a2267c8eb511faaba33944798f5d16ea2e2487e8c171856310462b8c6718f2322ca0e935519da497490d9275219e49dc93c927b24fe336c6758cff1fb6406480493731f22447c79a928199f233ec8298cd5250155f667a8cf71036556aabdc893288d55e68ee896f22c955de198947da8fa239aabace291c5a4bf2ab9cec51d6955c64788f832a3a125c7d5556f9e7e0dbcab6cde1067155ae47888ef1f0a121ca8e5569aa1a453aa5dc091297548062489200aacf3b7c8bc55658a7645e2ab1c8f52a3e454aab0d2ef07b2455aaafc8e91156170c8f4555d972e54345ca522da45a2c1c587555b99ea43a467b555990c223caaabc8e7112a453aaaac4c325b9554e4738897091651f42f7914eaaa30ff4aa7c28d2661468625f88e0a287127c8a14f6d91be3abc9768f6ca337021c8cd8dcb2341553647185ed2851552e476836f03f246429e0c1652781552646f82ef009a43c2a3dd47b1e09551e47281611e11551626484cd1d61550e0ce819911fd550623f913eaa7f24042e1889d23cd54f6478915b133246e2a9dd0a70f3a0b62a9cc8ed05c2080c6d8553791ce225c2fb94f0aa6b157c2b0914eaa6731ac67e8c7d19da323ca749474aa632bcc7ac88e316462c949bd8b05244554be8d8940105d223b2a96c2212a2d54ae45d9154aa534e9c75a5527aa3e3daaa92cc8b191a440c63a927aa0171d7480555238caa23c2a90c65311e13d1e7a092dd1e8d547e38788f0aa3b23c47c18eb50c9646daa8dce751df9546617288feaa2f0b8416c54df9cae537aa8accf921a5544e620910928753d1e02988eca46b18147735239a47248d45b58b6d16c62d5c4a38b54a4ab239c44a8e589caf471472b91c8a18f04ec94f541b9dca47029dcd3bb11c63adc8c78eb1223a4ee2a6ad4d511e9482e905941a9dbb3b74a0d52539dba494a87ed0fd218d3ba67748b26a45b48b4594541ba83649529aad41b19bd3d3e7a793551e8e3082a88cf4f1839543e7a78c1a9e6f327c79b4effa41a3bfaa86d50d11ce17fc0eb88deaa1b238c2fd88e6aa1717b48e054a99c4252a2a4ace1f2929494671187d520ca3d5c92891d8aa13237c087947b2325398673088e6a9e71e3ca7954d99c425362a69c6f729a53c6e78d88f2a8bf4bbca2f5479a5de51e2956d2ad11c54f0605993c0a80719a4a0153afa75e239a9b5c67326d5541e1b7904f213d4a8e95188eaa5171c2c94553b189024a42949c22f25253f163e488f50f9e3f12782cd7f1e09532671194c8a9830174a604df39be623b2a1bc709286d508e36f90810dd2508a874c34921d15006a0088eea7f34fe44724ed18f4e3b42815ce9111de3a5c81593b0a62f4c5c47655058a4a45e296bd2d711d94ad637e92b4aa073ed446b808aa7134e247acd22b1eb14a0e94188deaa0323840489124a9ff1a1c3428eb0a75321249d454fd86f20dd447f54fb912e4532a7cc8b7229953ce24594f2a9ef10dc8d654f5a0be46caa79c63d11461cdaa78c525229d53be32988f2a05340a447854ed8c7a23b29ccc8f50dee22cc9cc54eb916623caa74cc9d1e6d3ec647a87d71f61539e96c87c922895396030918ea76f4edc47a54e391da212421d9160a76f1bdc44b93b6a9af1bdca6b54e1887648348c854dfa7523ad2a6ec52922f1536e228903aa9b3387437a86512951457e450915ea9af3c0ca6954d5a28a4674a6754d3912e518aa68d4c91d61533e18a83171d5d53362168f40a90f1204a4354cb85fa0b6aa64ce1f1c364f0a772c0bd1dca237aa63c8e1224a246c81654c5a416494aa61cc0f182d5306059815f277552fe82988f2a94f529ca5588fea97b3d347a2903926f62c12a58d4b111e2440c47754bb91c2449448e9000a9731ee443092b89d93322ca0ed41d1936)) (q (ReplayFast.packedGroup 6 0xd3c1ae9559266e23c4a5488f506b20d3c1ae835f2ab246d4ab5878f2a5e0d741ac834f06b63bc4472552fa0b6239c2f7848b2a5e0a3414b92f72aee580493292ef113a228419881391f0e4bb49dd906126be3e743d38fd90ca623ca932c8e7051a4bdc9d3914f1cc251f47ca833126be23941d790612bf64992b00c34f06b2239c24585ef0f1e0a3497b957706ba0d7caac96010f1e556425f87a925ea3fa496a92ff08624ccc7588e6b1ce245e43e688f2ac032384b0092ef0b0a0cc409c8f8711e63adc3c788e503c2567402e843f02da47248248fef283240ecab3533791d24cdc3c7963b0cda416c47385ef091623cca3886532aee17042df90a926be1b343d488e12c820a3497e84371c76239427591c72982590ca0c533791d223c447a8359069e0d74aac88ed25ce239c2f7848b2c7623cc45f94712aee17042df933711e6194c45f88291e3641742f3853b28314cde82d933711c258fc47288e10bde0d741af96251f0e3aeca0c91c0ac7f23cc329835d06b6556481582e1274a58f436690a72c7e436ab21cebb1f0d5906853835d06b60b3cb1fcee5238158f67228f831d6a3a448de547191ce228ca389638ac770d641a7835d06b63bc4472563991e622fc3dc96378ca64752932d2af1f0d3e768448f9d1fd558069d38f731cc2422c7ca84372b464d7aa97c8f506b20d741ad95592b8e23cc3298f3325de4e9c730952f1f2a580487a552fa74e3dcc730908b1f2a10dca974f3391ea47b44a29144aa5f568c3645627918254f27ded1c91f7a3b94167562b897e41c4275563591c20bf4167556ba36a23c4ab596350ca623cab1ac8f511da0d741a7835f2ab258d40d28f87008a464487982bf274656ac3d488e12b3a2392b1ac8f511da58d41ae8359069e0d7caac962b11c2589c472508ba74e3e12b13c2972bf63e1c899805d274558ae47687a90d86239483095fb1f0e01149d182bf232158d61ae8359069e0d6cb1a52fba5de453a99ecf732bfd55ae47385ef11e246d4479865311ce122c82d835b11ea571c1ae92e706b20d3caac956b11da09ac12d933d05b2579c879556baad625148f692ef274e4bec470902b274a3dccb158f84aad7239c245914525de4e9c8a791e711e25704460848b0ca623b4ab58ee5266e23844989626a0570b4449882d8a5f71ea497d902b0d99579e9d295e6a66f23c43d4933725f558d677888e4ac4f0b649d28f731fd94cf677284bf098a4cf486d51b591e22394a54866d11da239c2f7835d11ea0d7c1c391b5238212fca0c88e11d76589a874ce531f9639e41988335074e45d48488e4721d23c1a8dac8e7091617bc33688ed11e6194c41488f506b20d3c1ad95592b8e46d4b0f95771cf258d4772941921164e94a8c8ec7039257f44a291ed29324bbc82e952f1e6639843aa864324ca175aafec8f52b824514acd92ef2bf958d647385ef238146d6473848b0bde23cc32988a3229e14a43f187ed283241948ea91b50e7a550298ec5bf263958ce1d78330a5f7122c2f788ed097e41c47c091312bd658be9d29190a95319ec75e8e1d11ca23cc3e5864f280647649c794a9069e0d64473848b0bde0d74973835f06b623cc1c4955911e2416cb1788f111ce17bc97388ed11ea4bec0d281a71d5e01148c8959d274a238425f87a91dd644c427890ecac633b948e15577a3ce47d49779576ac5f23a445f91d12c5a4bbc3938331207a51f42cf91e2ac5b479ca94859f207a1c84b15ce450d9258a671c95a2a5f723c447388f52bee57ec97d92ef0e4e3dec8a292071f0e1ea4b1452fb91e2239c24585ef11e60e2447a8e6725f644ccb13956aac530114ace88e0ac4f3e1cb12c0452b3955ae47895c105a2436c46093a5214e55ac72286cca5f723c447087a921da113c97d8f8309f23eaa733c8f31cf242147398e67239d588ea3e914eac4344cc167505b8f0213149f152fb91c212fc3d492fb20b539e67358e791e0d4cd619a93351c130cc47048334a5cf23b417392e6ac3f23d41e891ed1c0a0ce290ecb2f2c16573c90e92792c1e487a9e9d60d24524f4ab0ec7c911e5586e5bb8b412435586659795cf1ebe40e48648f44ac2f49cc87e561591c60134471813906fa44dab09cdf91bca3aca963c605258d5846476837d2315583e7868c22ac1b23c44798d4311823512b05cc4d2c16313447886fb189d582e4778291189d48c65978b39246143ee5b290faac131214aff9604ac0f23d43e49156a5770f6447a92ef2576269c8a656059f1e25b47c056039dca12fc99e8ed29c8f17140e788e89ddb23b47768e47132646b2b00d0a70d993fb62c19131239239047f655ffa29e3fb48f355fd9cc6453aafdc139253d57e647786372b9150464748b5716c65042afbc8f507b20a348a24fd791ea0ff41468fd6ab8323d4ae091eeab63322cad855f585ce5762af9d47519d957c633c867f1d61521617794849e7f080c79f52db82ca4b6aaf7d2772bdb49d486755e9840657a2af5d20d00a6238aaf4c3d90671579e02991c8abcb080c8b655e38c921b22af0cb6b039a2db2aefd0f511bd577616b895505a9576e17e80b505a5576617e80b505ad575eae788e115024f247a655d59d6252248ec55d385360b3aa4dd51f0e0e1bdca4d82d6aba31e1c9d282d89eab573c7aa9426ab9f294c7728a54aaff2d2c5af957eab9b) (q (ReplayFast.packedGroup 6 0x3d3c9219011249253145c08b8921fa48a29dec2e705a548a6a888c2f188a3a546358c7d191e53a4a3a8ced24ba48a4607884928064ef2914cce5182e30ac6208e6518ce31e4645941d19b24914675939124fe48a493d900924f24dcc93b8f91219e489c93a90d316d633e4723955a9c1f2dac7238b6ca6df239c24588a30a5e453a874c8f311e2194c473848b2c4655dc7c190e91ef63e2c84c936f207943a64788f8311ce122cabb88e9229e3e14a3e96492c7e43a485391ba9bfb386cb00551b91e6192ca8d5139a14e481ab32c8e322c62394906959caa6f596c77294a911c60d641a7835d06b655644739537091617dc44b88eb282a131426184bf218613049ff88e12cca44e4abb962320565164b2482cf1c120cc46fe8e0f053e3aa470991b1282623c483295190ea222c441b8ec726594c3647385f7261a398475a566591ce225c2fb914b22720ec4198524599ca336c9408ceb2489598e73691d4acc323cc45a9600acbf51f48b1538f8c8a4e3aa21c66d28853f46471843b10923f42b2ecfcb2a79491667f9244ac470ce419a92ef2c45546e40c91d6a10b192436f86c49d233a448434e6791e6239c24594a911c60d641a7835b2ab214ac73392ef1ef60ce47c5881b2b0e4754734882122c9399e47388e30a56399c84288212a35596eadd88e6acb318f484353f191e21d5c9f8565791522402b2ac7b92571594e40c91d2aca34924a6252ff930e4bfab27ce411f1d593617c82dd05a5592e2458ee391463b8a791cf2311e559269d2878105a1591e3c091c8ac8b1274aa05635897e1314b1a563fa74a1e0416952898c6a4a22a8ad25728ea545282ed0d327a54bde24592f6a52311fc24d9290a8e3391c7595567908219b441b557b8dee55ea8aac7ad22a9416e379905a9ce34b549fc52ff9c5238b493252d59d824a6aa8acced19b233f4675951527a54bd631a864f23b13a3e74795a2a7771e843bb54cd889a5334758526591e64b048ea90210c9214e475a4f23917e3c6a807cec11d6958beb02962f1f1d55aeab58eb4abfb38ec8e34de79022205c480560191e65804758539d8a764e72ac9c5c10b7e4bf2ad1c6c912e21b3279ecf3d11e146d636f8eb4a95352a4475551991da546447f916d1bf60b6a79ec6532c19497e2e085bf268a1b7475a52218b4a167c8e85245a1a648a491390091f224dcab06c8f10f5253ae24f88bf2a794a064798ce519d64a02a13d2271f2147c647a83d107c247c278cc3d107aa23faaa9d2ef11460cc2a54c359069e52a4aa98f19284e53ac4785427a5de224c19854ebac3a53ac44655cfab9e509ab05d60b2c1a4912ad0d60d2b41447eb06960b223d52f659795cf29793c3eb05960d1e1d442eb06910aa7bb58349ee53e7965e573c9f35321ac1a4c8293cd60b24f14d5eae78b2f26ad491eb059246a023582c808520fab9e483a866d5cf165e4332909d5cf165e484a90ad5cf165e485290fd5cf2c162cbc90f4f5fab9e3d7a90cd5cf165e4862a0fd5cf165e507a7a2d5cf165e3d127a6d5cf1e993d2eae78f4a9ec35834b058f60a0732cbc81c5211965e573c9085233965e48ca917cb2f245e2cec5a9555dac162cbcae7955d24414026b0690089f2358347c84e65ac16315a7f6cb2f167159065978b369d2b582c62c54a9a9520e0c47255e7ac7623b4af3916cac771e3c21f91c8a5ef1e3c97b505b8cfa416aab5c64925a225c436454a991ea52a414d8359069e0d741ad955911e21bccab588e92c76239c2f7848b266e16fc2e08e950f1e19b4854935f2c823b94ae990a7264a23cab20c66d2ab259047f693329d2b0d6c1a7835911ea52a414d88f12ad623a437a963b11ce17bc24586f90de60d741af955911da4b9c74a85ef097e18142f34e9591c240ac9d282e505ba3a5477284c32832574c8538e131cca4bbc9df88f30ca65802732c8e70bde0d641a7835f2ab2453ca3e8e650a52398c2928e09066a497c4724e95a5ce23b447393370b8216fc4cc913123923904af58eb521e6191c36f8e9525de228c38d833923a620644794e958dbe3b14af582dd05c2453c843947d0aba1fb474a8e0928820cd46f18db7050a0a1c79e834a9fdb38ec21b84eaac571ea42279332ac0340ec29d91d0aad752a447886f50de6266447a829b06b20d3c1ae835f06b65564ae38f3325de0f541e888e70bde122cab59337274e453cb00878f2b9257e4336962b20563fb477294192ba6384c17c88ff236a036c21f90272b46564a7f6c78f28fa17bc7f690f501ba036c16f8e130302550c472562b8cda23843d4962b0d1a4c94479560186b60d6447a94a905363ccc97788e7091617bc8a7947d069e4cdc478956b07a20f54ae386f313321be437a835d06be556447692e72c0240ac9d282dd210e1fb419a8de71dca130ca0c95d31cca3aec7318525214e384ca8c925f236a0114479838f2bfa194c8e78399034e0d1c8078eaf1e4642826f3c8ed28fa239c7f691c91d8a3a44af5855d21e651046f39136ac0317bc47084bf2381564e7ca935ea36b1494a3e91b52b25497e8a7947d2a8623cc8be8653239e014c40c91c72b4657fc722ce450d89379e6db8de7050a076492f8288aa5f1ea422886c2aad70d6c1ac834f06ba3bc447251b59bce44da9cec8f3086e10c475a903b27394cde76a9576a95323c4a5488f506b2) (ReplayFast.packedGroup 6 0x4f0c47988f10ca6396c471912f0dae23ac473963d0cda0e1c1c19669280623c4329866d2a5e4ec47588ec711e2194c3d48fd9282658aab34c8e1016a0784a6095512cd2429c17c8fd920c25474afd8f871e660f547c583d1285a550cae0900103663fbaa8ec6d711e23e547c1951d091246dc90381a528023e1c855566991c2530487a95fb1f0d44be33686cd0d92429c83090f5255e57ec7c3560d91d2583445f88e127e202d4aa8912f2cd2238405a88f3117e194caac90a71dfe0b4c88b853923623cd409c8334a22f0bac16f8ebb11c202d433695591f2a445c36490612ccd59a67ec93252a7a41847ca8fcb0a7246c49718f3506723bd41ea83d12cd144be33688e3109217b489788e311e638bc29585392966475a897cf950d9a429c89782d305ce42b2b34d42d2001599e09c8e09266a50b4844c1df1e214a7e0d58feeaa33194ca9793b120753bfe85387a921ea2384b31d4c11f0d3e2e47986532b363e2cb314ec78a4614dc8bc4e5b91e623ac47888e72c7a23941c48653241a19b41c383832786596c46f8359069e0d741af835b2ab221242f68e5b11c202d40f08ec70f723b3c77f88e1016a17b44788653214e1e9c16990f505d60b9ca8c929f218e5304afd8f869dff3f6499290611dfe431ca6095fb1f0e43d4168961f05f20bacaa1942d11fe40040e99171035206bc8f74eff8dae23c43298f831dfe4222763d55928853bfe45c91b6abf70694afd50c78a5617b48b28e7523e942267ca848921124cda94fc6d71f2a438c8449336aa33238405a912f0d924444830911d1ff25674a168f87034a47c272dc6530cda54bc9d8903b2885420e8418f9ca4c7498c22451b191e614e440d91d69eeb50b4749520d91d60d74b2d88df25ce238c1a79221241a23b417393c306b20d6c473954d1eea46c47ba88eb06ba596c46f92e711c6239c2f6834f278623cc1ad8f3d11d2506c0d28e5aa363238405a902b1cb60ebc8d84f7591e623ac47888e706ba596c46f92e711c60d3c2f688e50712194c47682e721d60d6caac8f7511d60d74b2d88df25ce238c47385ed11e623944788653278654641ae92e711c60d3c910920d11da0b9c875838906b20d7c1ad955903c202d472d82d3028a4a7c86390a7026e458c77f88230d9a56ac76390b2aa332384475835d2cb6237c97388e3069e488490688e70bda23cc472838911e2194c87588ed27860d641af835b2ab24ec4a8c85ed2835546672d8ebb253e431c832813722c63bfcad190b3104254627bac8e92992583445f88e1016a0b4c8538f752b0a419436686e92ae24c7429591f49d8f15cc9fc55199cee39a48e754139f0612547d551b19b9e0cc2709c897279549c602192709d5333d41a48cf6a6e717b447350e98efa19d43bb562d9142227448053bd8bd24cda72dc8ed2442010c7c4510d84c646ca88bc2e71082228c88b910d0902570c72d551d9f065472abbceb12763126c9d8551da666481c2448f7b280158f63e488b328b13a0609e8f7ca56f49dc93c56658c625142969c7a525a538ce8b18e33229d36b6758843322c54b4e1c492d3089e3e6c3748f9521d54b4e75a92d30c9243acb19c6df2b4548a61c488f32ab223c47918653117e1e7429c90ed0d9a38fc9844d9d9c4a23c47c184951b394dbe74d91d4a5f71d5ca00522191da0b9c8c850998c761fba9e1c8f511e61f247fe88e6a71345244704ffd91ea225c8a554a98cea20daa9bd0652a5d596e1ad965b2a6e23d447588f10982130c473848b2952238c7fe835911e64e2414d86f51eee4f0c29288e92132453a9c4c34f06b2596ca5488e31ffa239c245933711d6130426188f3207623c4aac9389299222fc9e185c30b7a1944910903d22b61d443d39065265a20da9c4d4a911c6596c1ad95371ffa239c24590c119aa0d3c1ac933711d6130426188f3207633945789421245a48c47f68b3f169a48e425f8a811e964e24b208b4921f648ec26288f1220631cc64b8d312ab223a45ab8b81171a56a47a792fb1846194c73c8e6718be2c1c911936f1c4a560cac09039248655fc90d90111712492487e94c524514dbe474965b11d612fc47088e503c20d6ca9b94a911c63b941af88f51ffa239c245936f2182399caac834f06b24cdc26084c311e640ec1ae88f1034a4bec3298e792c4658cc977889d2aa616147998de11f723e1c4768dad00ba5674b3292b7241a3bfc4118e812c7a23c43c4951d11724cb2a8ed3a52c7e41b48538ec12a3958f6813963d1d6a4c9476290a72aed42669778f32aaef37047594e6791ea0a34ae3563391ce122c8a78f8528fa58ccb2452fb87122392860c8e7114643029b7c35b2cb654dc47a88eb11e2130c473848b2952238c7fe835926de0a6c7bb91450a4a4bea9b7c8f306b60d74b2d8ee511d6131447888e50712194c26084c32076239c24594a911c63ff41ac834f2ab24dbc73394c9117e4f0c79195772c46419484c94512806167c476903d22b61c9c85393bd2c59399e1ac95372cb623ac262835b2952238c77288f51ffa0d7425f88e111e223941c4936f2bee317c66a88f30ca6308c5408f4b15e22c1c91184c1098640ec6729421245a48c47f68b3f169a48e49c49641169243ec91d910318e6325c473848b1a620d3caac88e916ae0784733957721d23894ac19581207255fc90d8b8f2b52))))) (q (q (q (ReplayFast.packedGroup 6 0x19f4415572197024a7ab1fcd5b1ec95c7e14c971ea00f0ba4803963eae3f3e1ca6795faae3b127481d571b89224c52af3c8df04b6579cad7571996ea585ab8bc28d2dbd5b8eb71957eae2b23b41749191008a3e1cb245139a1b644e4ae0571398fe323ca748edd2b425074645936f98e631e28e9cf832582474c75a5533a4ae31149908e952a653e2e7c5936e9e2f0a3478b4e4799ca46d46228e9518d631f464794e91dba5684a0e8c8b18f2319c7328c411856305c87e927316d62db4723955b24ae4c8467e8ced28ea335445187e9229d4d5e9ab90fc9db33b6446f567798fa59dab88c3d91ed23ccab87d2c123a95c3629d9702ae1723a429d91e8aa271e7499255378ca654dab4fca6911be23b4b4f95e12a255c26476955910560df4a499190adf70b7c17382eb181a5beab83c7a121d15bf66368c692df9512645f931d1f065122b82ce7723ad4ca692b9328ae07570cb328eb0a2bf1e3c422915eae03533c79954f39f0653cab7bc8f507b23cccb7b8330adff40e47ae56fd98fa59ae63c8c8f2cd55bee812960a9b3b38ac6ce56f9967e507a8afc5fd22bd5bde09c8f68adeb429c86d552d851a54b28e9c64b0c76474ab79d17b122645f2b78cf3b2c815bbea989640addb45444c091c0add7310c73256e9a83a3cdcb73d25319b24d549ee56e5897e1814b49534f9dea4542a89cc412a264fdc867934f24e95b8eb5f8b74adc30b9c127569bad364132b6fc2e105ad5b7642285fd282d5b6e6ff918aadb32a5c08e8a94adaf0ce449c8332adab180c77556d3a5de0f6482b56d1aa46568ab67c37b07aa0bac0ea91ccad9b0c5ca679361255d5b2e026837d05ce4fd4127543b8222044ca1d8f7cad9317bca0c91c0a46b551491a4e79952a047c73c56c7a1f2310299ed2ef07b24cf2b62c5ef1dd55b0e81d9120ad834b149718eb4aa7f54fc4735261a4c2115ab5fd10716ad42c667a8cf7202e0d241a390b0ad7b07844724e8f91e6192474791d4ac671924b1956bb96d62db4a38c1cd28e15ae647988090c924752afdc15d2bf5501e0f091469c5338bc7148e2d280d5ade6118c2aad6b0d1c19c56b396d62db4a4081cf039a43faa5acced27ba497466c8cd520a652d2b58d4e928ea4f72b41c8332d065a22b57c67d2d1148a60cc9228ad5b4d5467656ab82723aba795d0611e555aa661b86e318715a9ea6795f6ad4b23b4026837d2b2a0bbc77995e92c22465c09e8df71d655a8e19a8961065d5a86a6790a0ad3f2bcc47195ad2d3e433c7158e2d24ea42eca5e921aad3f23b457988e32b5a31048678c37187249d4a11921b269252f28dacc37187256048da55ad981e56b4476564fac9e4722a1dc13d266959fe57988e311ca2c1c9bd967e9e1b3994786943aad3b30acb42569b952e04a454a5171991e3104a748e6528ea319c8b893dcad335a5c05a94aead2f3b947734e8f9d323a3ab4acb8d2b515a4e2f791c2ad2323b40269220ad1f41dc419568d9b6e5242b45cb232c815a2641789a110554f3e24093cead0f524c910568598823992b41d493209e4882b40c25b04c243aab3fd223207159f642087b9106159ee9898cf6acd753a4645966aa33f14e4405852d0b7e467ab3cd24f2cef323ca6294e92a3158ae62292491d2a5314635925718fa58aab3ad039169559ce94d8feeace34484b37d589105d59b63f387e520ad59aea0e95a0a96740e490d56679bb645da88bd04f105d57beaf79278a803486caf6551d98f2447e6208e6518cd3f967f2888ca67f31f499f911eac372d2cb0d562ba8ee4c82a09cec521753dd6a3a8d311ee9586e5aa948f16be586ab34cceb18ce45c666c8c791d914a7e5c490fc9dff40e45a58b5ea1e723b4025827521e53dd667694b599fa3f6c9e94e79824223fa8b5d16b11d9382e70588fea1ab1ee486a516ba2da24648b552d3a432433aa8cd25728ea4ca69949320aadf0c5ca6793f52c494c4e1a383491d654f0e21b9110a11f1ee4430908ea41b1f0495c565591e623941c496552c1a48343be867d11d64f0cb2d88df06ba0d6caac88f10f3a194c99290e90da21b5c267949f28de2384a218ebb106e238c34594c111ce3e1cb1e8ec71f2a3e0c9788ff526263f0a914c1d32305537629d94dcacab5954474965b11be0d3c1ae90eb11da23941c4920d0cfa23ac479955911e23cf43ce8653264a22fc47086c32b0a1ba49f89571284648a429c810d104240ec8eb82e71c6239cc47392e7016a41ac8b15655acb6237c1a7835d21d623b44728389241a23c43ce88f30cfa4c9413e95590ca656ac1c3838327860d6497388e32caa55bc47588e70bda23cc472838911e2194c906867d2cb6237c1a7835d2ab254649698e790a5647d2969cd9d25a555be47080b503c255bc7158ec328463df4a5a556f91c21ba447890b31f0655bc7fa83d507a23f2c7ba529380ba02cc949512faa8a3ac42288f409cb71f24a21560d8f96500a906c8e5071248343368387070623ac9e188f32cb6237c1ac834f06ba0d6caac88f10ca6239cb0688f311d623c4473963d11ca0e24329920d0cda0e1c1c193c32cb6237c1ac834f06ba0d7c1ad95591cb6238c89787b92bf63bfc7ec9061255e3e1c87a8f332c3e0f54a8c88e1016a078417c942d11fe550c80081d3253e45c2897c8e507124834aac835b06be0d741ac965b11be) (ReplayFast.packedGroup 6 0x3b3299ec53b21ed4c6e47082fd016a0a640d391fd263643d4063825f1ff14ff6128825721e9443648f96cd2bf64d84957971f1d5e443487a5209a92a4ec47e5849d11c223a417e9406a1730a34171931aa95f02d4a578eeaae4b3cec47588f32ab2237cb9284c1098640ec890557591be471caba90b8ae4b556447188f111d63cecb9288f3211e194c46f878f24124ff496c87c911ea239c2458ed9226210dc218933d20765b5caa092912e36594c4708fcb11ce122c47a88f30ca619b4aac93a7103639ac44e88a123ae561c45c874123e606947758ef51cfe3fac367932520c20984134826b2d0246cc98756539f063e5475a86372ca54c3e89991469cd739ac98753fd9e765564890520991d6237c2f788e6ae4b23ccb06865311be1e3c474972508623b64473568191c20bf414b96811f0d379e6f38cf6a1ef23a424f90f69bef49dc93c8c689e8f23cc29b91cf1ce645e29cac8bf0a764e52b40d13300be451c77a8eeaae5b082c8d94f3b91d623cc47888e32ab223b44728f3b0f9a1f2c1be86532e5a0134b4096871e8e3b94a0c95451bee23b447188e12d3e0df4026922105ce1f2447a92d92bf65cd4b8f81e127ea3ae48fe809320765cac71a92090d86031485393fc9bef303c5799421245a48c47f688e31e7623b447987c911ea2cfc5a692390f9623ac3e68f472832573ca98964111ca4decb968a6b2a8a575c81c8b4b21f648ec91e87b9009a527c173961111c2325c772837d2d02308cb4388e71a624b6467288f12206556468288e916aa523c8838b8f2b52543c617923f1bee573ca98964116963d7447682e71dca238c0268af3284248b47f68b4d19aa303c918950d232e5a9483792091702317cb3d8c391ec137de6fb903b1c6a4d7c37486df263a4cdc7da848923260434a114df791ce23a447988bf11da238c02682e72c224dec57995d720720df491088e11dca5a043298b3f19aa440c75c84811c9a4fd4b118ed702ba04e46fb8b0722fa48640cb8183030a0b0c7be8f109e8f23c447588e51e765cb47a388ed11c623cc3dc837d009a4884113822b05ce5844b4396810ca61f2447a8b3f11ce34c43e692d92ab258ccafd97352e3e4fd49768eb9207654dc41788e103c247f404980832c4a23cc45f91c11dce17a42f886070b5a16ac81e91d71d464362b12d72b210204f47d78de5066958ce6078af3284248b49188fed169a573ca989641169229ac47688e3009a0b9cb088c2306fa5a1c479865319aa4dec67291031a0a23a45aa88bf220e2d7cb1988e12bae5a6481c8dc5232e5a94837920918be59ec61c93250f3a325c5c08f60ae574d7c9929061214e451a6e2d50d23814826471961111da09f41be919724124a6c09e917e9e8f23b447188f30f720df40269221044e08ac17396112d0e5a0432987c911ea1f2c3e692d92ab23d1c47495fb2e6a5c7c9fa92ed1d7240eca9b88e103c247f404980c91b8a3a4c85395aa9e8f239c24594190bde23cc32988bf260e5c9499b9623299a16fc98e951b0b3e51226e2c8e311da0df489291471b8a41840c2818726be3d1c8be9611027a4202b96c8eb1e7623cc3e687cb11be506447385ef2381579e13095e6ae13239c24594190bde23cc32988bf260e5c9499b9623299a179c98e85972a353cee79d8ffd11cd3cee4718f3b11da013417397089e7755644158c0f15e650849168fed1e7659045a78a691eaa59fc5a590fb2ab223c447588e311ca4dec583972d11be48c491c923b247a2cfc7ae972b11d22d5cabf8b8f2b52543c90d88f311ce58f4698848b097e238482d8c9712fe1304772865311da33948818d0529264194b128ebb1d8e3e1c84f837d2b6e23840f0949311be23b448f826b0d7656bc8a390071ff257ac7e591c72e6e46eaadbcc23185e48fc7718cd52b6e567cb8a90db18be31cc85390112492391c3ab8e61240e44e48db81a7299e42aa826d71f2d3f08acb1255b7985e23844748b571502325c53488e326f6303c5798e1107e62e045c495b721fa3a5460b924718565a7c7328c6d249653146398c97181e23b46828c7d191e53a4a3a8ced27ba497466c9225283a4024645963f18f23e446338c69244e317c7ed95392e2e33f417c90972cf641349a4921e9dc73b8c473572b91e6239cb1e8d3109162cfc25f8a8120b6325c4bf84c30982194c607910315e6341445f8f232e5614e4b7e91072c0241945ba94d9271e20c45c78cd52176413c75195a9242a2e04a87927324ea43f48678c172b5a42dc6188e651d2a48fc636924724965314b9c85a323ce47d4450947d1e5e21549378856ae73325c5aa921d18d231fc64794e928ea4f7466c941d191631cc63c57378a2a3e0ab7ec8f30a763c8ab96d72d2ab25bf44155735834a069c9fa5733acf633f2b98d0a726495bf647188ed009a0df4b435219992e441c6118c0f11e62d5490d927321fa305c85b8e95248e58cc4708a812792486463993f1219e49248da95ad24ee531493c8e652df958cead186052c661ba4b60572f91e622fcb00849d26295cb647388eb11be17bc8e0572591e622fcb9257139a625c4a83ec15f02ba3abaa0fd41f219d45d68ba907d1dbe566aafac22105ce57d44ae95daac4b057cb12572b91e622fc8e791d50a761944a0c572986860d04759567bacf633d2b93c81119ed5c96b229600ae47)) (q (ReplayFast.packedGroup 6 0x583426095cf2a6259042648a8111c65c9447093c914d652f45a58eb921ee5c6c8c98b3f1eba5b8cade8af3284248b49188fed11d6561c26095cf2a6259045a7923909922a04471972511c24f2453594bd169643ec91d955911e223cc79d971b232657d4606923d21f22e3cad4950f2482423c77290f704d651741368ff9021a59ec1308cd5192e33948818d0512ba2e04aec8b8905c643f462f8c17202242dc74a8c6b2496531492b9225201258fc7c892271fb633f4676947529d2323c6398c7cab7b443447256fb86820d0c7be50f7a1ee239ab06d03b224143de47988f111d222fcaac88eb1e76561c87b86532c1a58045aa8af3284248b491888e9220e48dc7f68a811e9654c4b208b4f16c62de491d88f111e623acb3f961b171e56a47a78f3b21f22c1cb9288e12792238caac958711ca4dec2608a6b242649cc87e95112482423cb1e8d312e36440c68296fb16aa2bcca10922d246223a488392371fda2a047a595312c822d3c5b18b79247623c447988eb2cfe586c5c795a91e9e3cec583972511c24f2447195592b0e23949bd84c114d6484c93990fd2a22423c66a963d1a625c6c64b8ee5232633948818d0504c209a4135826d071a0e14ade971b2326238447292af1d725b343368ee507e62574aec91b305be3abc844813907a259c2aded0b92d9e56f2b7dcc23185e311474a9247167e2e049e4921319aa325c93a90cf183230ac6208e6518da492ca6290cd24f231a463f8c8f29d251d49ee8cd9283a322c6398c789c2b325c130826b04da0e341c290b92b7b56f41698c5f18e6422470a96faae0740ecb8150f791d222fc26490f720765c32b8dc675293e134c268949d2e05561eac388e6a32723d43e49120aa5f533cb885709851a5712ac3d587184623c447588f32c7a34c447a8f3b211e3354b0686530cda43e4b928ce522062bcca10922d1fda48c447195591a0a52749878c972e1254bc4708a811e9654c4b208b4f2472464c5799421245a48c47f6955911e223ac79d866d11e6194cb069587293a54bc5408f4b2a6259045a792392e4a2384b84930f192e308cb1e8d3111ea423c66a90f919ca440c4718d051702569c472967f03c22d2c87d8b8d2b523d3c9219121105e4b64afd8b3f1eba5b8c5c490fd2a2230bc6228e95248e5c6c70c8eb7220241842269149214e4c94639869724923034a628c17185631047328c6d18fa323ca74947519da4f7492e8cd9244a50748048c8b2c7e31e47c88c67244e317c7ed83d919fa3a6cb6b571b91e658f447a908f167e19b4329960d293a54bc47080b511ca57ec0f08b8112ba4c3c64b8c231a62335487c8ce5220634147588eb92e365254b978fcb16ae5cac36b86d11f2a1a5c80b94811d8630348948f61214e0b0c62f86c329820f648308eaf2dae40046f791b2a32723940f08b812b4e464c70c8eb71cd64f6c880971f209e4b64830844d2dee57ec799967f167e317c9778b4b1eba43ecb718b8d171256a487e8f4f2a22490c6179011188a3a548a490a7264a31cc34886970d1630349b2960aa3272bcca10922d24623fb433688f30ca65834a4e952f15023d2ca989641169e48e4b1e88e311c202d44728b812b4e07849e4930f184643e48818eb12e365254b978fcb16ae5044b958b8d0dae56a480b8f4f2486464c87e8b892afe52f4add8a6aa32723840f080b5192e308c69888f511e6423c66a90f919ca3414a888c2f188a3a549238c732492531492b932119fa33b4a3a94e9191e31f46358c5f051a0f648c992d91e653a6e67b87f110363a6a880d11326bd452647080b5192e34147fc91491b82043c0498c732cf644047574def9bde3df2894cfcb11c202d464b8c231a0a44a47578c7322034924a629257244a4024b1f8f91244e3f6c67e8ced28ea53a46478c7d18d631b462f8e652202310411393dea32723cc3368fcb2e56308c8478cd521f2339468288310d2e303460b8c2b18823994636924b298a495c91290092c7e3e449138fdb19fa33b4a3a94e9191e31cc63e552faa5e55dab84c8f11e7619b498788f32ab223aca4e9587184658f4698908f19aa583432990f92e4a440c5799421245a3fb491888e311d22d5488392372e5e3864a9b8e6b27b62384540904f25b223949e48f4b26f654c459f97092c822d345a48a6b21f6523ca5e923b171e486cad492731e9e43f49219511185e311474a924727922bcc47194bd2436441c64b8d05170249d458390cf219a306493c8c2b188239946368c69249631fca628c8f29d251d49ee8cd9283a322c6398c78ab0f561c136826b04d2098447888eb11e658f447a8f3b0cda5c944719559261e464c336930f2d024b64a4e963d11ea583432988e312ba46cc47292af241257ec757903b1cd64bb40d382d72d4a1ea489784510d2a1b3ab52c8e12d4a3fe28c9d0f50532443447256a5818e47f2987c77d27c55a06336949d27b64824472558791d23cecaac88eb11e223ccb0686532e5e19b4417883b108a386c45f826d04d65c9477392351dea181c30088e1229243647e5903ca1132384a16908911fd48269d89063241139aeae1882ead570444089942d28763c641a096d6a4133864904545d91c2043ca2e560ba02e582a948d0d90b9e4a4299ad33523fa5aaab29c8e105fa02d40d381a526c23abc8d98267041650ec7fc5291902a) (q (ReplayFast.packedGroup 6 0x23b41bb96da9ccb3d2c9115321985e464e6228feca97b31cc93d5531851a573e170902aacc702d4b3182d0a4635a14b75958124ee5204af6540191ce2cfc8839400a7170d6cb92560d981a3cea98dc8f3117e194c79a536b8c9a4daab8dcc7f191d561e9af8e39262d3cee7a890f92d093a9645e8ea4ac2725dc8de5683ad125a0c3409076a78f1d5c8dd4ee39dc65b22b22c4c12c89491e7c390da9e9f3ad47c191bea99b130c70c94cca00f1e04803519b91be466c477547b9b0a361ca3d4ec78f9a3b1a91dd23b1e9d569ead38f4ea47b48ec91e4f53ab4e48f2804d0091ea53d6e8048f5a9d2b3a549234da19d2a31b27f6ce9518d53ba67748feca45b48b47f655a9971e56a2b20cb252c814c367b9930cad4f5a9c47a5711ae2223d291ad23511d53bb691a88eaac6b3b94b1a5693ad2623aab43c66d2d0d5b16b6288ea9cb7218472d52f58f7a4bd2944c6f52511580e2629602a90b5214476563bac76237aae3d5c711e9525670c9494a4a338849284f579c42388c7ab56e5adca23aa9e7c6ff279d57ee18b95faad9f0fccb6754dd8f7e5372938c0b324e14bde97b88eeac0b581446f51cfa39e23ca720ce411dd9367e6cf90a71b424f1c769536b8e024daa80fc7bf0a76407a6e6cdcd2c255c9647397252ab223c447988eb1e76561cb8d931b2c1a38d43298fd9099a23849c5867726be2bcca10922d24623fb426195cf2a6259045a792391502238c53593c9297a2d2c87d923b1c32386c672963d1a62464c853970918be1b4436b90f918462d2cb3e8cd5192e440c6828e6b0d2e1a443458c0d25e248f47158b3f2486405c7ae90112dc62e3cad4950f185e311474a8c6b2496531492b932119fa33b4a3a94e9191e31cc63e50fd808e043c0cd805723014e2e478931b2ab2561cb068e351e7623cc3298fd9214e19dc9af86d10dae43e4611938b15e6508491692311fda23ac26195cf2a6259045a79239099a2a044718a6b2e4a23849e494bd169643ec91d967d19aa386470d971b192e3b948c98ce5220638441f98b811cd644845c686970f9256a46068d311e9e543c4738b3f248630bca408f5d188a2dd474a8b89248e43f460b8c2b18823994636924b298a23949bd81e1160e5c3298dd58711d6583426688e32e4a556447888f31e765c6c8c9938b0cee3adc70c8e1b2636238417e95592cfa3b9470883f312ba39ac890904f25b2594c130826904da46cc16b8ff905be04440639334a6374c6c88688e4a717561c475960d2e4a556479d88f12716239cb92955911e223cc4758f3b2b0e5c6c77291932206583470488e30cee59f4b678af3284248b47f684c32b9e54c4b208b4f099a2a0453588e1279252f45a590fb2c362e3cad495f5181a543c918923924763d3c66a8ce51a0a58f44728d3117022e2487e8e14a717239c71a88f30cee4d7c36b88e90da24e2c47188e526f62bcca10922d24623fb426195cf2a6259045a79239099a2a0453588e1279252f45a590fb2476586c5c795a91e9e308c87c924316aa59f470c8e1b2e36325c881963d1a622c1c909927321fa54446178c451d2a491c9098cd51a0a2e0473592750d2e433c6068c191ea249dcb638b3f24f239946348c6d18fe55749258c8f19165ba2704c4cd11c6238417e95590cee59f475b8e191c363b9470883f312ba39ac890904f25b21f244728385123e098413491b305ae0b7c84483d11c125b5c09c8e0506823abc8f9943b1b7a40b2725d3132d455be6b7c90ceac1b239c5799421245a48c47f688eb2b0e556447888f31e76583426095cf2a6259045a7923909922a04471972511c24f2453594bd169643ec91d8e4d1c96423c66a86530cda43e487b971b1dca464c672963d2b7a308c890882f25b2413c4228b3f1eba5b8c5c795a91e9e490c8b895bd18463cec87c8af3284248b49188fed11d6561caac88f111e6583426095cf2a6259045a7923909922a04471972511c24f2453594bd169643ec91d90f7211e2cfc7ae96e3171e56a47a792432c7a34c47268eb919aa5c6c64b8ee519ca38445c08b8921fa54446178c451d2a491c472937b2c7e2c1ca45563fa326448496c908f2bf623840f0937b17020fcc611963d1a623354329866d21f2325c881963f0dae4d7c5839061229231ccb4f9249181a5314b865171a2e2429c9928fa522b622e47ce93bd1fd545c66118d3111c2325c8818d052e12317c8088c73249253148b88c2f188a3a546358c7d191e53a4a3a8ced24ba4c8467e8cf519ee44041a383491d7e3df475988e50122531a8b8d51121fa2e045c4563fa32625748908c232c7a34c466a8c97220634146399249298a58fc17382e3181a317c60b8c6b185631f48b8563f85ae440492b9225201258fc7c892271fb633f4676947529d2323c63e8c6b18da317c73283d9188259c46158139182e4fd4606510199ee405c3f887572079522e61186530cda43e48818d05214e4c94ac291bb18e61b5c5ab875724925be480b94c5219e495c60c922518564024620963f1cca3e446368c7d29155c3663988e127922a048818d05182e30ac6208e6518da31f464794e928ea33b49ee925d19b24894a0e9009191658fc63c8f9118d2489c93c8fdb24ee33f48678cf519ee425cb7c834510362d5ca1688bf27e25404aad55bd91e223ac479963d1a622bccac395591e76) (ReplayFast.packedGroup 6 0x23b4110837d2d22237c47886f52d913d86474910716aa2bcca10922d167e2d345b18b791ec22e04b4a88e311ca4decb728f592d162d24a47929f2a2248bc91b923b2ab223ac894838911e652749c596711a623414b3e8cd511e231cc88186f30dea3ddc64b91ad2d9248d453588e1150257d49e48b07181a507c90e8c171e7631a485b8c311b4231fc63c923f191e322c74a94e9283a4924b735129a25255641ad96892ab223ac9c588e91cf2237c47886f511ce5b2470d92269cf3238c73c88ed06fa23ac7b0938b22520d6c472804d11ce5a4417382c32db6556441592d911d223c4b4c83f30dea38444798391293a3cf41cc96c92dc23ce4b5594c7280a36fc6dc8fbaa7b74b644154e799cf24e2caac88eb11d2239c8d6922711e139e6aac88eb1ec24e2c894835b11c623949bd8e79192e308c87c88e911ce441c5aa8af3284248b459f8b4d16c62de4917923717025a5491d92432dca3d64b458b49291e4a7ca888c2f188a3a5463988f122064924b448cd5298a1bd4b388d311a0a23cca4e8f3d2dc25b2454093c914d64f6ca008c1918565a146d08c7d191e53a4a3a93dd19b250746458c7918d249e458390ccadcb3d2c7aa8a812dca29aa9edcf4b2cfd39e69c586f311e15ca69a497291cf13c1e8ea89871e0d3d869c588f50dee23c29c5d38b225344a47b093daa67b23a445f933c9ec3238c1be8f60a643543c99053dbaab24f6c894904f105d579e9318f2aae4b53747584def8d02489a894d1291bde237cb9293db2ab223ac47886f92c964194b4450f791e61ee497f557fa0562382894c8e92ab25c948948681244e23c2894cdef225223b4479972527b6556447588e7235a23c4a4e8f76a25355649ed912925b220aa894d7252ab223a447591291bde55fc47388f111c6237c24585ef05360884b1a90f72bce17042df88f3117e1be446f878f1c2a3b649ce8f76aaff239c6f7955911d623a4abf88ed294644a4b9288f10df21bd44cc88df053623cc91388bf0ca6386c8a094cd2a364b6418b83151e364754899853921b6429c99291b91d324d32a8dc8f3117e122c2f7962321ee4c74a8d85970b3e485cb0b5655a266169cb0bd6f52a7955fe47388eb11d237bcb92957f11e1471646f84370a124712abfd1ad2ab2489ab98d73111e146b646f84c31c29528eb9286f311e14ff625f96c4adc31be437a91411eed37beaac93db1bde238cb709688a28323843029140adc3524c33696909bdf44a4b92829b11c637bc47696e127fa1bcc47856e191c637bc476804d2d0e5b84aac88e92252239cb92829b11e623c479e86f3117e194cb4880b505ce436c8c590a72b564c947c9953d1c7e1b7c7e5849728463ad408694a325c537be6f791292e4a0a6cb7093db11c6556447588e511ce4dec8d682fd04c243d28d6c8f111d223cc14d80b50cda2d545799421245a48bc883923719aa3cf49138a811e963d64b458b4f16c62de48d6967f2afe2d2cad4923b2c2d46b647488bf26164b8c7ca935f264a38c422690a71d6a436c16a86370f2246b2b0bd48f167e23a44798f3d15023d2c478910318e602d43368c97220e34145aa967f2436585ca889655214e571486d8c5f181a2e0499f56558c0e180447988f10ca622fca9e9325092e169c2cc8f9523ae20547398feb0be247d2961d2c311d137beb9286f311e15b8647488e11e7a23ca9edc8e306e2238c9ed96e0a1ef43dc47353dba7b6596c46f88e50cda0d646f788e92252595414d88f311c6587cb6795df2caa1bcc47855dfabbe3cf485388f3070e0e0c47080b52d560be447888ff117e194c0ef90ed287654f29edc8f32ab21ee4ab34defacaa1bdc4784f618cda23b2894c8e911ce4edc478572f91be29acaeb4e9ba9ba53fcb445671910220aa913c8f30dea1be445f86532c0144066c69100a39b3c648e64f9193325722880cd8b1b1e4de29decc451d293e7662f927aa29357b488388e6ae4b5954b92544191ce484ca205569a1f2303aa20d1072bd946168c294412ad159beb37882aa9db53b48b0548b892e47a2ac4cc2321f24ada99fcc2321f2490c6178c451d2a4924a62933e9b9f373cac456e1acb64b9c46f53fd844201349fe96e0ac7f0b9c81555dfacb60d74aef4f6585be0be416a55cf9692523aac9d5931e9d3dbe7b795cea8032d54a0088e8a01340247b25707899e5c1a8b8cf7d200156f683090eca2fb238c09e83351bc645f281cd3f7207159de9249676a74f4e9c47350f7891617bc99b502da5de225c799543ba0c23f2c800533f9fda4cfa702d2931f1139e673c8a96a5f7228c97d535786e65ba2b5fd6172d7e4d5ab74c04d2dc155767ca956aa5f7122497d5037899e40dab63cf9525a2113c7cd4f3799163cdaa65c0b52995433ea888c2ea4eb323479b4f0f96923c3a939c1a723f94e9e24585ef274d565e0ea9596a6231d5c9884fc192f63f02825ca9720962a52878d31d23e94b367ae96e2a75b4eb4966950d1f6a43c2714c4d309a251bc9658f498c6a5142973c8ed04524b9ab1bc8f3116658da7adcf5b1e914bfe47992ff1c5140e681c9272a72723ac2f79392a4e7486caf7512fa91e4a7a8a0c8e1093e1ea48a0912e9c2b237c3c784311db1586e2448497237d382696c95f6a21b0884a65564b91ce17bcb255335a55e3e22b29c7c325115c3608a906aadb7)))) (q (q (ReplayFast.packedGroup 6 0xdac78d978b1f255a6647588f31a0a0b8cb4c97792bba429c4308f1b0d865e2e8308e3529463b9abc4c8f30f925bf47f85439ad3250e2bc3cd050cee209cb3057078de65c1a9fed3fd11d55e1647585ef2ce15dae3e4976a9b5343846d48f08af072184a4f97229e173c2c4175781a946461e49f9186aeff4b641869559251d5df647888bf092e54f298bd35f1c624c5abbdcee5098a0b5abbcc2e32bb15dde421884111c6013447657759b8e5a348d154f991ea1c1ca7c89a327e5456644a9158a9eb53d47575773810a49ca861cfb521855dc643091f8abcb23b41b795e49d2f4b648504e8d9d1a3a5c362576f98fe493ca629257244a4024a138fdb19fa33b4a3a94e92edb4dbc64850c1a182239abb5c8610cfa20aa6d9d2ef112a3cca6eccdd91f4636cc75957698ebe1d9c4805767adc64a7aa35d46b20015d967da93d1229d5d8e0f094baa0d341a44784dd79bae37749fc5761a8c2237a8ccceaf03f60cc2a17c8df285e4662bafd0610d85480e26984d11f9d46667be91989f9f3e5c7588fcf24055d760439404ad0344d4b40574b82c25d2abadc19702864382bacc3711ec55d5e0429404a0db371c8365755a8fa14bc8bd57539dea4a82a23c8950e0e511a7d0c6071f4144b64728161071244b2aa4d50d0bda17bcaa488e29e1726944165227a44e1bac7855387a45623945838b0f270d5d465a4941116ca4dc2ba7c79d0cfa194c361574d9dca0b3aba5c37125595d26245878f0e6d5d1e85387a105a95d1610182aca5bf238c46f88ed009a465c96f56e39eaa48ac587968b16964844b7188e6a45348a4471574399fa5d067ed93d2ae7f0b8ca65573da7b24a22b9dcebb283153de36b94f6ad7f4854b5f541f96ae507a6f3cde719e9501e4708093280d5bceb7988e2a4df0c0417c95429e5f3abc946959cae73080494d55ad91c22a049e48f5ea9b3237c3c79048a69b429c7e584ef11c202d408a94c6ab133034ac4513f892244fa9eac2ed27a94b2632792c8a71b2c6458d88e5271a4d3290fcfcb09f6451a855cde51bb645caa1ad43511e946366eb8ddd231944e62f788e6a86323b417094309cc323d43839078a15b19b44309736ab2323d44599590a25b066c02d9042ac4f23c43299626ae6f194c3d486c29b5b0df46d688ec9c8f0a34ab14dad8cda413c1b895a4a283437c8a04f4f90f221ec81053b9846a580aad7c2352b5d489e9a286ed1e1556bead788f511ce23cc913914ca61f19ac9875617ab0642c2ac9c43b20e941fe47a8f9720fd51fe9d2902aa64f0ff499357039eee5c0a9ddc6f3277556bead7947f11be17d426291c0a78b0cec1a0942caadb55b419852199f2e5592a8dd50d269d51fea3f88e100c656bc186838907fa0bf405a92f911ce17b49a781152a3651fc47083fd016a0bf447385ed269e045418692f900c656bc8a895bf21de486477a93c50ee61dd43b688ed271221247e593052bbe564c478551b86da413c1b788ed0efa19d498295df2a363f2c789961705360a344788f1f2c2625dc318863727723d3c7c385851d7636b2b0bc30d07fa4be41c4836d06de413c476877d0bda19d498288e1022a02d417e93c511e21df43799592a6ef4ddc7d155939e3e584c81689770c6e564c474547fab5e133c186838907fa239c877947f11e156be186838907fa4be4ad7836d06de23b4b0b8389061a0ff4ad7836d06de413c97c88f11c8e238403193272bb60bf405a829b05320a5c17688e70bda4d3c06597371d5e23cc329912d287623b48a88ef51f464ddc856512da25a23a2b0bc8df0bea10ec3c78fd12c2e237c2fa84bf2381585e47082fd2c2e0a6c14688f111ce4bcc2458ee52aea4d3e4708063269e3c42723c8e70bda59c2856c66d215956be1fe95af0bda239aad7d5af2ce22382b8ac4c5257d528e77a94a2ab5f56fcad7932711bd5cde059918eab5f56fcb1a92bea8ff1bcc1b6970728fd56de30285e6a58f133c9635625a0224922b19c2e71f0e532a90cc2e72b7e532ab52c8b922a948260b0929b03295a069e08eaea7bf4bb416850c189024302b05d37d2b063ad2982d30511d94d9630090d8a25b07848964f498f7a3d22b7bc8971e3d4c0e98188eca18f431c47354eba9d623c2a1dc8f1117e4fc2aefc8e70a56459473a91f4ac3f14ac878514d91ea225c8a6507f916641fa99fc5f5242d585eb1a91c0a9f353e447a5217a83247029a6c1a11d653dfe0f08f7ea9f753ec47a551da83a5474645551ba69e451aa66c83d106d521e2689486a2833b3448056139e3e3e0cb0955779eee55dab70c1692dc1378e6ed8de32319528e76f8f08a73b17b48a85387a70e3856864968aa19b18048a85327846a4c9a93cd4ff0eed52e633e94b8a80317b48e04fbb96925236a46929ead570dcc77853879eb24e1cb204eef8c0a3bba79ccf9728a152ee470810d29754d2e29b934aae4f5c9c67a562185fa5882b70c1671d5d3846476843b1092570c8b056db8bda59c2913c6f711e139e633696e790821ee441b52cd967e2d2496688e6a16f1f44a01514da29a269c8a5550191c20434a805671a38226048a8548f85ce4fd48fd4f618bde13148e04def96ea56a2894c53b2aca1f74401538b91d255649c591291bde23c2894d12911cd5ca654b8a95023a5ca2894d55911d62394894838911e652749c588e31ec2) (ReplayFast.packedGroup 6 0x3accbc682b7202945ee8bd90e12f163bd4b6b969703f6372c75752ad91ce341447290ed0e0e08d47f9951f0dee23bc97c92ad05c64372956d78511bd44e647081e100c644e4aa352a587fa449a7b6cd05046a239444a915707fa449e18692f89e8301848308d0502c208d44778677099a5e247a088df223a371489b889522ae0ff485c80b9224d44de47788df05c634141b8956121ba44dcbc581392dae07ec7b6543f91d6239c68290ed2f0e23a47f9912d11ca058438583890e0e1bdc4ce951f2086065ca1f88eb11ce17bcb38543face250fcaa292a5255950fe75d8d05046a237c95788ef05c605841c4956121ba4be41fe91570b0e45e4a5196971b963abc0fd972d1b8e3aca893d12725f14ab668291392a8d42f647596db11cd385e47188490876385a7f9c8e311d634148768707046a1bdc477951f1fe6237cbbc88e12db6239a940cce519b64a046758cff20b93fce86888ed11c6212438588eb087617d44ce933f0fae3fcc78d53fb91c621249fd50ed91d62674bc390d111da1c1c37b951f0e16239c87688e31cb623ca876c8e911da23948768d0502c244e433688ef11e61f2443086532dce3c6c41b96371d4621147369561217a194c4308d0511ca058433685ef255a50fc171953aa87f17bc7368d050cda1f2443088370ca6470477294191cc650fc3368d0506ba0d6c8029383264a1a547ca8485204e478aa1fd54720c24d7c7ec8f950f4e12147cf50bd91be0b8c85e85e920c64c94361943f1f2a3bd40f092a51da2238480584f51fbd42f668292ad2a7540561b888ef05c6021c80a82b12a86075485e5063a14e1ea483195dca87f194c43088e5033634140b0866d264a1b0c7ca90611d823c2494d931306b20804b6b553ba836577485386c320c23c241ae835b05a1395e34a8f950d22395a876cd0511ca058489c866d11e61f2443086531e3620dcb1b8ea31cda43b433687c910c220dc422865311ca23bc171953b1dea078495692a51da223842f487a9215a5b1c27a900b1fbd43b646f85ef255a43847f7835d06b6418487690a72e9a470289ccd051dbe3fdc4128f1aaa773414472816121c23fbcaac835d06b64184a77953b0d854ab677a9150a647321ca589322a6af191c7ec86c50dbe45b2868c6f72a3e1c1c4ce90d111c24d5c95688df11d644e4b38561582c2238a956c7c111ce22544758d05255a0ff48ab535791d61bdc47782031a0a0dbc86888e10e0e08a4170870d133a547c9ab90d111c2239c2f79670a6af237c47390dd255a0da4b6d967111c6543402693572c2a466ca1f917d2d1a36dcbba8eb32f1a55846f68e96a55b23bc10182e111ce0dbc1148f6b1dca506cb6d950d11ca238c87792ad009a4d5c8c1961d2ac25dd286ecd0506c60c4418793dea1a31c1c68282290dee23bc170899d2a3e1c2c81583fd06c60d4c1ad836911d6434446f88e70bde52648e08ef5282a50648ab92ef21ce4374a3e8de1040645e48d18dc71dbe37e46d48eb2a86322548ab506fa9463c6a868c7071a0a08a4a8f86f72f0e1c344ce870b016a526c682822911de0b8481590d12ef20d4c1fe906f2862552448988e31cb623caaa4d0a711de552433686d9264a23caaa4c203049d50c6682822911de0b84a1888ef01aa080c8ed92ef2c0e23ca837cd05016a08a447782e1205623ac1b4835b06a60ff4474906f2a9223ac2f788e6aa934704aa488e51dea23bc6828229016a0b8481588eb06d20d6c1a983fd07ea4704a0c941522ae517ca2a8e5b11e551564719455009a51f48c1917924de3b7ca518e071c1a03ec8b95549a82a55248ab8dd928be50bc06b9792a85f50bc8c8506f9a0a23bc11480b505c240ac1b4835b06a60d8c1fe906f25be239405a8d05045223bc170902b11d60da41a99790a5bf4b7c336975b1cb623ca96fc8e511de4b7caa48dd923964a0c8618eb311ce46346f18f42af2750cc473542f853a03aaaa4cdf328be581c47950d1a932454447782e12a1a41bc6828229016a40ac475836906a60d8c10188e721a255244719455285e585404296cb027a37d46f692b12f195e46bc8950d11de23ac336975b0bda239abc8d2df0bda239abadc8e503c2429c68282292ef202d4170902b06d20d6c1a988e3285e0134bad8d9303fa093c840932511e550be46f88e3009a50babc7c1f723b5443e88788e6af1b23bc80a8085010e3abc7598eb728da3c0cab0578b864a04f419191a71b8e50aabc3d7870ca623caa1cc8e327f714949f4533191c20bf40318dc0a17b0fd485e4dd9821a03cc07b80f501e23762a05cd0506d2502c9984dcb91de0b8c0429235280a46946e593faad3334141aa8353266151566828f6b06d2515291ac8ef05c602148ed557f92da4572887c485221d5e2633b9554aa6f2184a9b57878e0e3414bc388ed04521bdc47782e12a3e1c2cbc48e1b2afe34141b4835b0e1a1c2c383978711da08a447987c90dee23bc4ce951f1c3648d4470969911d6130c8e085ef11cd5a6646f90652d3155fe91a957eaf1323cc3e496fd1fe15e1e47987c90e0e1bdc477870d133a547c3858d052f0e5e2470d88eb246a2384a1c895506b60da4b4c88df098647042f788e6a8731c2c47597891c3648d447088f30f921c1c37b88ef133a547c682943911d6130c8e085ef11cd50e646f82e32872571481590a706ba)) (q (ReplayFast.packedGroup 6 0x19b499957fd80c60bf49c45693898a5a4a9cdd4932a6e23b29e1cf9527864e6ab15d50f248630bc808962aaff74cf4a444fbb96ae2cfc5c08fbaab9f54c44765721ae424aa4ae757f9961e5a2abfbc2e727bd5fd65c09694afe74b345c0929eafe3181c9a257efa6c25de28cbd1951be2465a810c25922d139de7348e7720415fb645986f71119591eb2388deaa9723b4173954a9e833d0447657eb87b223d43e497c0a75323b421d93a8afd323ac3028eea9fa323b433a88e311da21247e854df96c62de2ac9c8492b254c1661190f92d393f4646f88ed0f0e10ec7e8930529bd5f9e30085e6ad57417cb55500fab06403abf2c1411fdd5f8e24584eaa0e341c4be157e1a5823c1a8e2cefb23895f7e430867d106153fe9e794dd29fd435633a90d4afbb210c41956e78cea5b9aa54c841295144a645a9128afb751f494e5283889e4a0a6f0cde111e95f0e2f797c2afb338fc36654098bde50229b3c8e90c0a127c9b357d7917e5914b0055c3ab8620b2beac49525815dde827977723215f4e2978570ad7f2cfcb5f51559172182c42f9154af375e6c47a57d1aed2321abe7cc6720225dbabe6d0651c0d5f2e4309722af9304f419757c7abc243fca404fbf8f1e3efa6d4cda91d655f163e8864f1ead5f0e2429604a7d3238c428852f27d15e9e42497a6a8274d249be941327195f0697783d922955efe47682ef009a4a62b17c36f07120db2802d0052c5d5ef67cb8de0af770dbcb2d836cae5b07d4b9654f1a9e2239a73ac653117221a48ea50c191ce17b486052aba02a22cc95588f49cdf39bc73a8594ae2b5c5447557b987b24c4cb5a8fe3027a3acab5ac2012d69411e82388eaab23564447957b7985648c6b42923118715ed659f88e716be3d745ab96e52cfd5eae70797aaae8733b492c9742abbb429c3d295dcaf6723843d48eeeaf6323ac2f791c0a747059411793a2af5f405445995c0af5b07348fa57aba20e52044748ebf2bc23acab0dd31d1f06586c75a57a98f965992bd3c6751e1555ae24b87570e9d40d696292e3206a55aa8ebc8f3117e194c8eb57a591d64dccb38500fa6fa403c9c657a3860250b2a75c2d3214e53aa783cf0711e5448e43090651061465e8cb912325ad5beeb7d942cab9f239c59f95cea57341dc95c579b8f825e6ab5cc8f310c25ae2bd0c8f10c8e54f2bcfd13d1d7e4c8a90bd21711d5518e7f89462af3b4c2c7ca54f39eee53cabcdc8952295559e83b9566af330b8cbae579790b621949a25795aa0a14942d091f4a98308f4a604f43a5de21f48f6540991ce1214a045135a26a3bc2941c6d71f35472e18d8f86a3d723a429d95650b0a47aabadc197027a0602bc8c8ed06e601346f85157a5de0eac8ab535d8dae4d72a76c8ed0efa53b277cc2011df246a296fc28d07fa36cabc9d04f06de3c2aa17c8f310c258da6ecd5af2d56238a9b1d3d926c5383689b93f69c0f1f24a2ac8611055517e1108f92aa931f24430882a9bc322cc8a95231ad0a48c436f8c36a307125c805874e9d2f3e549608539100537b6a0e94bda97a3232bbacef51dcd594e33d96529b6f17bc95e568dab5e238a8bec28d2e7d3f4e4348fd2aebb237c7be975d1d65367e8308d9f0d85409e47682292a713f4e3d88fd2aaff23b4abf91aea00b3e04b02953babd623b2953c8ed045e4a9a86ec8e3027a065cb79569791ea3fc483c501591e6230447852dd8cde4b72861c43b0bea13aaa9bcf951f3546366f1918d065d3cbe2f788ea9dd33ba458c922d28422bcc578894316355b8e47a88ef051a1c52792c8ed2bd63c92793c8df223a3c9a794c8df223a3ca26e5cdcb11bd44a63df9128a893512447853ad8c0a3b9ab5fd6bf11cd58ce1109632a18f431c4715613ac2623ba9d7d3af275938a63798e28ac5f58bc46f552185fa429ca908fd89e8b3d14b7152199c364862b70d6e11e5d5d9e7a29766abbf577c4715305a60a238a99fd33f11d53ce67108f38a1e343c447354af9dca52ba831c79d20c5386670c9536a7a34f448615763aec62382964c7bd259153dea7b88ecadb75b6c475530f8de64c3a777ceef11c13d867b088eaad57088cb55559785e6565a97dd2fb11dd563e302958eaccb1bd4b32563d8dee58f28f7d55907213fee47a8ffb23dd452e47a9157133a452abb9c2952ee53f064748fc123d5487e77a921ea67308dc99c5671ace223aa85bc701216d4f0611c93c0adbb2244b6e56458df259129d8c6f9276147fe9ea91fea6474c8c642578d91da0b84953517b87fa08a4a98503f9c3a388c47a88b3207d5d2e6c78d8b271944de6ca8d9127194ab647585ef2ce14a96607869718193db6026929c9e2b413c78552e190b24b826d2c8612acd39e64308e789fcb437c7f24deb9bd6369478a513f88f244fa94ed29d11c55836b0688ec9e830dbc6d8578faf1e23baa1fc8e71b66453aa00d40111d542f6a0088eaa1a33b0c89e512d83ee4bb27bccf79236d44e6a0088eaaf0f4a34aa850ed846a5de27f9cff30f9223ca7f9cd0511ca3fcc87683892f0e23a44ce91391a0a43b4bc388e91fe644b447281610e1a23ac1c48707046a434447686f711de2674a8f90bd11ce50fc0308f411fe23aec7b683712ac24a948ab92ad07f60d8cb3897852a1a161c46f91372e9645e41718edf22f623bc1718d0506e205b4198820103f6) (q (ReplayFast.packedGroup 6 0x5fb43298ed32706548499297d920c21a2c79c8eb129323bd44728f1b285e3d1c76f96b51ce24b42ab3d6671e9e237c26284bf0982130c4bf97dd10c2238447895672af63dc447688ef22f65a22beec86111e2194c7cb88e107fa0efc1de83bb076e0eac703909f2f9a4484a49904f1d7623b48a88ef52fba3e5c47886f728b2239abeec8ef05c2507cbee912911c62394474969f1e6a3b7c73190c501263abcbc78fb52aad480e989942eb05b60b41fe8f4f11be131425f88e105fa13042618f9711e23b94473963d11de5c5c476886122415e064728ef51dbe5e02906d5fb26c15c5e1109716b05b3d3c46f982d2c0623bc478963d11cd60b6a4982351c0d4b6e1b892db06d93d3e4308f4f305a48341b78e5b11d948367a7920d1cb623b2906d20d11e260b47a7830d2cce0b9c11487c92fda510ca0f963d11cd4836c1683fd1ee248347a755c585ce08a41694f4f9e9e60b41fe88f12b8a60b447183fd11e2480c72690a70f522384b8488ef2c7a239aae2d51f0e0e1c2c37b8ff12a8a23bc71a886111c245ecae2952111d939367a788f10ca6599c8ad8e4d20ca23c4329966722b660b418688e310c23d3c1fe8d7f1d4a5fb44729829046a4be2c14ce4d30521b0c4708e3529823ac475e92512eb23aba977ce1d0cf63ce2901d82d1e9e0c344788d7f2cce133c26884d328de480c4708f971d7a4a1497794450fd65d6447294c11d5d3d3e3e98ebb305a35fc47896671dca3d3cbc388ef0dee51644734f4f91ca3aecc168d7f1c3e386c478865307fa599c26787070f3a1dd447094451e9e5fcc4308e55afb23952bf9d28d061a5fcc97c968d11dd3d3e29b87d322f239cc7a74ea58f7660b41fe88611ee220dc42088ed1d4a60ac4774ea5b05a0ff447896671dca239ca23952728993dc64788ee52b3e55ec477582b91e258f4473582d90c223c43e496671dca60b494b976b21ca20ac419949320e6413cbf6982b283e58f4473582d90c21f24478882b11c6524c33697bf11de58f4473541f91da23bc101828d20d951ae78890a728d55fb63e492efa5de5584bf688eea2934524a0f548591da080ca42582b87760f041684d7f9afe23bc478963d11cd3d5e4708063280d599675c8f970ca63ac47f896651eae48d26bfc0851afe36147b4982b11e2599c772982d2a923dc44788ea53056429c3ce97089ee3238426684cf284a42e47b882e306d60d7447695dd11ca21843298e5b215a60a4a9e8fdf11c641847e3933d034e4d0482183d91df24a6a752d77311d223c46bf8d85305a02147b48ea51f96125ca3d83b311ce60bc47487c911e21c1ca2b88912c7a599c7d0906905c63e648d29433250a23b490191eb30265da2c17c8f12c7a60b4aa48d7f1b0a3da4c158eb91dca509485c8f71246a3e4c99288ed250a38d47ca8f39305d3a96bb988e9305a55243e4982b1b0a35fc47896671dca3a94b3388f10e0e5192752d42521723dc47c9932511da38d435a8fc730261b4c41b853b108a239c75291e8b05f3b1c758582d8f9202146bf8d851ed260ac47896671dca524caa787070cea23b4177888d2866239a88dc83d223560ae47888e72c7a0ff41d583bd11de48d410188ed0cda55229ffd3ff28b160a627b84f50d855ce6471813902ba3d8cb9c96f2a333238c1ec90dd02be533c8cc58278f924bbcab094570e0223ba87fd3492db243fc85d582582725bcac11d3d50eda0b52c10d0dd1ef9607e1ec96b51e0d549693e9524a807015c7495667916623c26e6cd8d027a5a8c6e69666a59b0cf4b7d5197a32e04f494e4f6daa1a51f42ad8f6cacff2c1c774922f2de22d3c91c8a6b1eaa59fc5a590fb2d2a48ec9218e95188a30bca8892cd253d59664519658a06323c437a90309d134a1431e92e69e73388c7f88f38a97b318493e94bcaeaf237c9769756afcf17a4bf352898f7a4a247449402a35746ac76f931aafb35f6436151bf891217043ab91be9c8323b421b8e41238d4b164748605258936d69bd88e49e1b3c34b42558791da1b5cac34dab9b5636d47fc581d91ce47948a785f1210549de8609076add75a14b75960f24ed532e17394cab03723acb0185ef2381424e3dc9092b0331e3ca7b4ecb900a3b2a8acc8b322b14dce471947d26e64772bb4c6012ed1369e82288f09b5f36bc6d393f8b02f0acc1579542a0cf08a41fe836cab7b23947f795bd21c14ed69da90669edb3db4471581591c6214421991629ff740544598ffaab672a5c54a9349292e56cac09c859107620dac08d4930ee20b5aa06ce2f281953ee47a86f729f53bf647188431df9461e8c38f08b01f07fc75956a590d2182cb525743a8ea5d0ac06c2e70442576ac05c8ed009a0dcc17382291be16026ba89694ac8f237c2629646a6cb0ca41959220afc35f844794ff59f963fd29c4c8e12ffa5d7c9c44e539ca63cb27e0c8e91f82181c9b24ea5a68a5fc475255d58ca25752868d0d126455f46be88c84a8cb23c43299464a89b1eeca26524196ae2d7aa2ac8f5228a23cc96c830d28a948fe91f92412c1e30babf9d36122f95bbe59f9750b00b60145408f4b2dde59fcbf957d78cda23cc32997a92fad601eb229702a28f06c40da9146b00b60145358f552dde59fcbf9580591ce23ac2f79670a4473d549115803851a5fbac00c3f307f223fa9e1d3c311d9491eb4f9246afff) (ReplayFast.packedGroup 6 0x589c4788fcb264a467478286970d1e1a4c4738fb52efe40b47d34f0f8452088443094931e161a5cc1b865311e160e6c1c88f0b06f568c3649061280e2392c1cc37d009a0b9cc1c918b306e5b3c9fa822b1f0e60d411088612e6a089c97693411d72524c3298f0f06fa0134173983923165b3c110822910c24fd475c822725da08ac7c397352926386c70c97cd11c2024c6d58e1911c2194c4309493214e0b0c36695ab2b8242341f097a311c936ae6d5827d2d7a5caa6d5c229044238641be804d05ce60e48c598372d9e4fd41158f87306a2184b9a822725da4d04a498dab1d663b0c09e96a31c060d0c41593f50442386447080930ca6218411392ed04563e1ca4992d91f5223841fc942d298e23927d4cfa921b657349194f0fa0763c3c329837d2b464204141827f211a239409e81432d464c4c6f2834330663c1c959916e9e1f3c3c85382c311ce1b34b1e90810506570409e8e4b30653c3e329837d10c223846d580931e1e420409e96a3262637946ed98331e0e45da787c8e110c25cac0f088e4af475e8c74952338f3a3952c1cd83719aa303c9fa822b1f0e60d411082292e6a089c97693411d72341417381ff040608fc9c68c5f186e60e43e4903b24660b0c1668b81192e23c462f8c231c9a490c80893412206386447091fd01262cfc5408ea5245a239c4708d31271a239458394c7161e0324087968b14d65aecba88b492b5a5a54b7f95cb2b6a464c60b924b18565314b428c6718fe323ca74947527ba3364a0e8c8b18e631e2919c7c91a623ae481d88611f0e524ca7388f118e60c8467288e7167e194c8818e1919ea23840499233058a60ea919ce1915023a9491688e12466194c4308c232926325c16a90a71f265f6483088e5160e3a4c5878b81021e5a2cb598f0eb073524cc1c583b8f3a4e24472583990c220aac1bc22910c2524c3dc882ab06b23bc10183d9246960ce80a91d4a7cb0f841f193e49cb3577c72c90999d6a4b0484c583180924b5abb4d41d2969604e63e924f298a5db463c976f29d233d467b94b510365074bcf8c8aa3d7238453f93ed1ebd4696b4590c91e9552d69aa94b4a0d33fc46f04fa18ef61ddaa2bd4b32192486a9e3c8f1092a4f1a9a8c85126a142d6a0c85f5216960beae79410a8f723c43d4953c9df3488ca59542b866e252c19955e9abd255b4a154fc7acf649649129009284e3f6c67e8ce519d957765af8deeb057524c839867d20555cf6b9e8eb0a91b303c47691931fda4fdc61591372bc2305cb3a948c9e973d2cb208b071cc936d67ac96751b6a2bc297bc63d11463e4497b568d95024ff45355809a46660226bfd5c522f6429ca9e88eeaf1f3d74ae7923928225e3a7f6cc471fd936866238da09d2b311c74a523f988a3682a88d511247d569ea888c30aa1f543c91f55a996ee56a294fcb77253d3ba67748b4c9e6b3ba45a7522f9dd248ba916d22d1699573e9168b4e9ebb48b491753e7a7ce3d7290dd3e724353d669f38b4a9eab3d547ac522b9eaa48aa7a5cf4b1eb15afe476822120420b5a7a2cf452d7d51262df9448abe357c4ae757579b0e5d5a720ce4111bd5ef6bde88f4ac5f088cb17539da73a23aa6cfc0611b3d4d8e7119362a8b7516c47554518f965142b2cd65911dd4dce09e9372a9970884a655819b03223b2aa5c23b2a955ff6bfe88e0ad275a4c475577790825dda7dfcfbf11d950c6a1888f4af875f0c46f5473913e51ca6d2c7b91b4950d6a1a88f4a8b3516447552018df2480279cce1d1e7146fe24b91bea76b4ed446f4e759cea23cabd4c6732f51386670d8e18a59319a49644f498dea3d22a06ce2728194e1e3d094890eed5b96b728a6b1eaa4e1cb728a6b1eaa48ac9168b4f17023cd4ad39695167e5d42b0ccb811eaa48ac91693871e6a569cb4a96191afd5fce21c869d0d36584a9f1c66b27c54be694297baa6e3212478556e5adca12fc5408f4b245648b45c093871e6a2d3c9b895a69c0b08a41fe8e04a6e35bbcb4a56e58bde44eaa2dc4c328b5410e94d9042ac332c1c47288e115024f24b0c4e7197022c1c77488e916aa39c4b7295a7270e4dc2c14d2351d5d4c1e3869306b01348e4c04578fad2a569ac04d8092b4d4dc69b896949c9b3934bc74ea59e9648aa6bfcb4f169643eabc7cb812f1e3d4a726cb071dd1537e4748b55220e537abe3ce0f2e96560cbe352199c3e149490c555783fe43aabc7d22f24722cfc5a64f35a45e2d3c91c51299fe24fcaa1ac7c928694dc65a78b6326e1483e4708a812792483a7b8c8eb27fb18149fe4e7196aa23a491792372472441c5a08b4ca703386483290bf90c240ec4154f7991e2194c7bc5615ab5e5852784c6f711e13b4ea869670aec302d47729760a29348548a45589ab1223b2ab3cc2318563c32beeca970a1e2a52a2cc5ed23814e2647081e1271155e6abc88e2abb708d4aed582d91c20bf47ab4f4f8e1623c2ae7d49327b2573ab33d6671e9e237c26084c3305a23bc7cb88f10dee516447354518cf65142afece392bf960b67a788df293260b44308f4f11be13042618f971dca599c26284bf12fe5f74acf882b11e22384ab38837051a393c4768ed306d60d74827830d1dea212447188610ca63e5c78d942f1dbe39b478490bf20c25ee49c086c89da721847cb959f106e0a344158e4f11da2124471904f061a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3df405a94029fd30dcc1709482a7c71c1c9f14ff5a5b20d44827909ea43b486caf68c0f11da4adc706921ca16b386c70e90b4a21b0a34170910cabdf5eacaf7566b91de317c8818c672cd551a6a348ff4b0530ff473353e1a3264f847f6547798fa51dcba0575996be4a7aba1cc7d2496323ca6294e92e855ac6a62952599aa549493e941d19223364b585591a5b25642be2c64f2fb15ed65c088e511c64decb7896752f6a4a7a7bfcf7f11d15bdeb7b88ee9d7b238c1b890dc9e5f2184ba74d9f8336016c8c05445a9be2d04ba857e38bde5f8a8ecc3d91e655026a0488e6ac5f0c34b175033aaca3ac285bd4bd11e53ce691194b32bda308c95b95b3243952f6a5e830d1e7242dc476822906de507c47890330cf6193c3e88f0923b21c9c70e8e212889507e47688ef07b20b84a0f4d819b024aa490250b79cb642da838d07111bd42de85b88ef051a19a479c94bd061a239432783fd1c3a388c47188612b46367c79788e3216e23bc1ec828d061a3af4be28e1d1c463fc447857c5af8a5d64c144f2f9e5e3fc44784f2f91be1b4436b90b711de0f6433487d10c9e3af48ec97c50d121a34b6b88e71e5e3fa42428eb510364e5c1e7901523a94e5e95488eb11d218149cb4d9f8daa1b4c43090b711de19a43e8864f07fa08f46cf92af11d64ed48ec86890d1a3f4a9dace1d1c463fc44784fd39fa6599c46f87d111ce5b749da850b1fc93ce6478870b10c23ce447697c50cd2193c3e894bd216e23bc1ec88e107fa23c44599363061a50bc40d96d71cb6238a9b1d2331caa429c9b18daa9e733ce4a5e830d0fa2193c114836f0cf621847a792512fda23ac32788e5297a0ff44708f4f24a20c34b3398272cce0ff4b8a836f04520c34bdd88ef11e20a341ec82e127c641b2c13d2bf2f455fb646f82e711e222ccbf6833925de206ca1752ef91e248cc8df8e549e732384a5e830d1d7a38747108e23226602d447588df2cce3ce445a92ef208e609c4719759250a3f3c9ff52efa97a23b485b88ef07b2238475e9133061a4bbc47588e72cce5162977c8e32eb24a1497788f09e732384475966711ca3af489988e92bf6238ca2c88e6a7c71e1c9f154bda97a3ce447095bd07fa388471195f122f623b494588f0a97b23bc33d94bc9e733ce4ade864f250a3a0c319863511da23bc114828d05c2393c6cc88eb2cce51644734d9991c60dcc43091912b46366497a863311da0eb482f8dbb25d54bd647592f511d23af4ade863511de0a3431988ed1c9e08a4170928506e646446cc92a922d642341fe82d9214e3a1432793eb11ca058431988ed06e6419c1c383fd045256f431a88ef051a0b8416c928522d637ec97388df10c2429c3178e832a2e4bd4474864f07ae0f4cacc88e7256617bc790975524a94fae1e78dc7202a4d4ca114f398cf63ce447852c998323d42a8bc8610cf656f432783fd2fb2429ca8b928b11e1545e4768229297a23bc1469516a5eb4bd47118e1d1fe223c28aece3922b94bd647592f52cce4b2447695bd22f64fac47052f591de19ec97a55bd91e2511c4734f21aa1a239c47697d924aa1f8479f8f2106de238c76f919102de56f292ac8e7112a495484d935b1d695af6186837103365ee29ffc8e722f623bc3e88e1d1c464ffa919d23311e15e8e8bd82292f7623ba6d5c8df11d6599cadd88e6a6c73884b8480b511de57149b188eca97b3c2497a5525aa4a52f2bb4c3fd27bd450e3029142a71356bc99c88e2a51718cc94551f9845258fac1dcb812d2952961b99066ab7356e4a5251fd91da08a4bdf54a7a77a60dc74a51cd897e4afc47256d5897e17acb6a542581725092a7ec8ed1d663d9cc18c2e730613c168c98fed306f583c615545d91c20bf4a2e4fe791c2024c0318f7d01623f9aaabc8ed04de555aa51d1e1294647a279fd47d0a5e0f6479f5641a0ca20aaa9dc43f2a753d567aa9641160e488a8dfd0a723f62574169570d9e1e23ca8c3d18711c94a7e59f929f11cd445647391152e1a46fa94fd5b5253e441c5ab94b2a30b238c1be9184b02f605c94d4fa79e1e23ca726cdf718f15f6ea8697dab073239cb298eb10a5247d2787c8eb27ea08ac7c39835044208a4b9a822705ce3c3c60798391c9a238c5788fa7306e3e9c114822127ea3ae470d97cd1a622184a498f0f3072238c8498cd515e250846078e4d04563e1cc1a9735044e4bb49a08d0518460b9c85382c50586325cae088f118e60f841f196270ca6440c70c8f9319ca3f2cbec88e1150241848ce8f0527920be47a588e511ce2cfc62f95cf2ea22d2474980c9018a043c0888a6b2cf65acca7e93e71bde543cae5901124925314994947529d2323c63e919329564734a53583791e23ae470d97cd1a622184a49909319aa508460792ed1f0e3414611865322063864c1b88e115025dcc9e491fd01263d2c62f88e7167e3ed4ae797510bda60ec64b82d523f23a845c088472d2a543c80893890f4e1e6c47294c7019229acbb4939d0c0254fabb4cf4b16924f9ca1095cf2ea25a54ae58b572436339494f8c17185648c47f68c67249631fca628c73191e31e4a749768a7133864329886129264e24472576999165da27d3c22927ea218475c9493207620aa787d3f50452218475c96c327ea08ac7c39835044208a475c822725da5cd4a498e1b2f9a3c3c85382c32b82) (ReplayFast.packedGroup 6 0xd1c40c97aaa05323cc8778fa911e217bc82d9029239a4b64478963d11da3f4cab751cd91c226048e050298bde40a483085ef1dea23c4476848b21de23cc82d8c972c7a34c45ab937b2eaa2c1c7528b0f234a47345798e652cea2d7c9178f352472303cc17923d11d257ec895837d220633547d48d0518e613fcb4f8f252e3e5c448168c5f167e453c9d394b328fa4fdcad492952a1e404492494c51c1e308c110980d2c6a47c4815502991c226048e05761a05a3ccc1ec908a9c1f317c6728cd518e623c4ae5919318fa323cb3594e92d0a51d46159329182e59ec7079718a39b43bc47988f12c7a23a47d488ed0bde416c8e692d91fa655bcb3888e0a39b23c482d8fa911da17bca9a967111c155be18a92d911d257ec77a906109fe5a7cab791332e3e4aa4a03809305a257048ba82e507c206b49378feeaa6b122c2f7969f2e3e40b48a794f12a6a157478594933056419481593a5209143be7d488e321de4b6447991cd11e25324b22964190c25902a5bc2d12c920b9ca5b51cd8bde473447190ef25b23ea447988ed11e2416c7e9886110561af46118b07245e5d547528b0f234a3cd491c8c0f305e48f43578c392486325cb1e8af11cca440c66a8d0518e654c462f9011249253145ab88e91a622e04b4a96d2a39b59c447050efa1de0a6c47191cd0c02181c3028fa920c2393c4795413acea504c7ac4e4f91e22384b2288610ca6532445f90651c9e3c2c41588470f964364a0c9761205240f48538daaad5330dc61c96a92b021b7c37396b72a5143be47191cd1f524fae2f788ed0c0a2384478905b27d659143038601091623cc32994c920ca393c78588472ec2436c882953f214e5df484a9324a7d7088417e93eaada7317c6078c7311e22cfc5a48b5f1b32305c8e28c7d2cd6383670697b726fa52ca706cc0f11da30acbdb96851c1a52ca8e6c8e911e2473414683d91e6658f447951cd91c64734823518f89e2238285fc4512aed5c567d38f88a39b317c4718f61181e23c47d48d0511da17bc8308ee5097e130c26091cd192e31cc4789103160e5d545c084bf11c2130477288e3091617bc71d8e3f1c7a38e4ac0958323ba14948329715217e0884c069007238d42fe66a8af11cca2d5c7528b0f234a59d45af929f305e5a5460b91c518fa323ca749475245e3cd491c923d2a1e404492494c5184630acb428c6718f2322ca0e8cd922164d8c47951cd9e5649b430891cd053642fca4986b70d72419475d85251f0e463caf5916323ba207c73e8fad23ee39a4b6950bf8982130c85f88f2a39b130447488e3091617bc81691cd29e241928e6c4c1098642fc4795715a14e0bf499288f29f530ff47d450759c7a38e483a4fa991da3ea40b0836b06ce5c548e690ef11c6516c4708ee52b7e45ec81590db274a429c47888ef2c6a130447193a311e6218432994c929a222fcbbe8f7720ca5f14ae691b726121c9c9d353a391de122c26085ef11d240b4479886129e250647bb90652f8a422a7d4c8ed0bde3ea44778f6122f623844c091c09f533ea44789653274617bc8e053a3ac9650627d4ce031f52238c476830d11e217bc83082292f7623cc94295cd2746590c8e053a391e223b47d49061274617bc8e04e03861a23b41b78e02a3e34e9476c53a391c6416c11488f3061a5eec94295cd2c7a07e42458ee5097e130c260974d28324e8c16888e120763aecb7e82e504823abc47481a7205a47c493791849f5323b4186836f11e241847d4822920ce507cb2d88f3250a5734a168e4b2c86411a725c8ed061a58bc114836f20ce596c479942d05320a6c47892852b9a07e4aac904711e2194c11485ef1dca12fc26184c128322384a688ebb1d8e1494b7090af2bd6090479591dd22c60b4c9368e7d1046429c30891f71d563952b21cee528324e8cb2156d39f063aac8db542d91e24a14ae69047250a58f424585ef1dca130c260964929a223a4799902d285a5b4aae6c6f528a150b6a788f769f530c34476836f20b6380e114941eb02f23bc10183d9304e371cc0b5759acea5d629adc5a70b52456a92ac71922615c3e47993532e1d4ffe71d93feaeab2a0427f8a7e9e43594cabb52b3a7625c0aa8bd66723814b9e7638eb49bf7238c2978fb8ad3b308cb4e4dd386ba374a9f5d74d2381384e0b08e069e133c247094e858d1620c2846c5132ffd3c967188f24a38b569c7825319967e4c646cc57e38f1e5f8ab93ccf519ee5c9ca56881723895f960cb97e4a5d75b647af4dbb96ae2d7c4748def2b525f1c97acb3f2965366694f97c72b6942be71e90af11c5393e42d883d105d3a0e60788ed1502238457888e32d0a48c461b8c392b66484c13e86df201d4a2e430949cabe338ec71c97e2a8ef495c8c99476a92f525cbe14f259c723c92adec3171ec54ffe71c8f80a86323d43dd94309f9f4abc954582791de080c1ec91a29e4b579c79252278c0e489abf6cdc52539494671d95fe9e9f23bc10183d923b5376e6ed93f8a137478c84d8fb5286536ae470921f2d894d8e69896671a5d3f4ea49886110554ed6a67902cad6f181c300962ca8bb238405a8c172b4e3c1463e8c8f29d251d4a5a8ced283a4974645974118f233f463390b12d0a5174b5b5397a93e4702a01c8e10122043480051e5a99e0ce2bedc8e711463b5477b97db23c9363e6c78d8d11c2)) (q (ReplayFast.packedGroup 6 0x48f44748d0511da31cc77a85ef11c62bc4732951710c24e5cb915517992e545c8e096ed170242d4a2d8d3109825a5471185250f9a4a2c76391792a1e42bca838fd30d5e1af435c913d1e5630e4611845b24da572c933926b0c224ef492494c52dc63e0c6d388e304060b84a7091dd1cfa47dc75591b9236e394c796871d2139369e62f919318fa323ca74947527ba3364a0e8c8b18f2319cb428c2b2632305ab71c95d11da23bca0f96e305c20ee41da98272122369c8dd55efa7ee57ba814ce0d18cd383e4798e0f11de3ea481487b91146122c2f7909f0fd2453a707c8f31f5240a470788ed0bde1ee4b1f5295981e305c63988f118c2471463e924f18c20a3447682e107b20df47278f332b720c7cb42929518ce4c8cb8955a996ae2d7c97a95a89c9f080c1ec8dc6a3e352e44794e0f898a17bc8e050298bde23b481488ef1c1e3ea48f884c3098223cc81d963ea3e317bc8e04e0f8bde13148e0563f9fa654c4b3888e0a7d723bc17780851e9d4f8686793e0af8f56d4be3929eac2f5d2cb0b531996ae4c64474508babe2422a814cc0f160e48bcbaa8ea5161e469479a923920524fac5c08f530bde23c4245963f20b6057c70794df2d2a543c476860511c205747c391f11a622d549bd9107192e440c66a8fa91a0a31cc59f96a9169244bc60b95a7294e4924a628e4f18fa323ca74947522163364a0e8c8b18f23c947d485ef2c7e23cca6490b49e4b2bcc7928e652c8e52cc61195ed2f6e37da727d193247e317cb4295311856088461153eb91c658fc30286070c023ea483093eb0536393c47953eb91c658fc7d493eaac7f23c48148fa911d258fc96c8dd5062a258447986531b46057c83e8b812e3e4aa4bd7980d11d223c4479963d20b65c7c95495c12b364184bc083e3160e48bcbaa8ea5161e469479a9239181e60bc91e96952a1e34c45ab8c97220623b477a84ff2266024cc16900122ea53546e480c9167e2d245af95031fa654c2a81cc2311e633546828c7318be540c808808d2492432ca6291ef295647326d1d63f20523ea42f788e315e2368c1468b811b3223c482d9103160e5d547528b0f234a23ccb1e8d311a0a583a6ccd67111c1368e47188f111e6194c18a88e920b6122c4768da3160e5d5447888f32c7a3a9458791a520b6440c5c088ed1baa0c5489990db05fa308c5788e6511c634c447992d9245e3cd491c8c0f1d4a60bc91e8b5711d2325c66a8d0518e62cfc5a48b5f1b76543cae58d99182e529c92494c52da63f4ca984da391c2260427884f928f65ebcb9a92a91b4652dac06c8e109f251eab07cc9719aa31cc62f922f1e6a48e46078ea5305e48f4b4a950f20224924a628e6511e62d5c47488ed2da6308cb07980d14d23dcab1fc5ef2c7e59c4470563f960e48bcbaa8ea5161e469479a9239181e60bc91e8b5711d223c482d8c972052440c2458cd51f5234144768c730bde13fc479963d1a6258fc9bd815d02be2e04b88971f2d2a317c8168b3f2a1e2d248088b5f24925314672966b11da23c482d88e911e658fc7d49534acd72bcc7928e6529664a7c60b91c518fa323cb3594e92f6e51d46119329301a0884b1a8cf519ee3e0440c9250ac7f23c4479963d1a62416c64b91031f52341460788ed2eaa2c1c7528b0f234a238c578963f051a2e049868c232c1e60345348f72ac7f2c1cbaa8af11cca238c47888f32c7a34c49178ea5161e469479a9239181e60bc91e8b5711d2416c64b9103091633547d48d0511da31cc2f7902d1e660f6459f8c5f169236eca87901124925314b1f822118462e04b694f7399ca33546398c5f245e3cd491c8ea5305e48f4b4a950f20224924a628e6516ae23a44788b3f16922d7c6cc8c17238a31f4647966b29d25a14a3a8f51265233d467b881b10320d1c85d900f22914c3664b8cd518e623c48818c5f245e3cd491c8c0f1d4a60bc91e96952a1e404492494c515e239944718d3116ae5b4c47450b5a3824cfc26087cb2c8138366078e0cac7f53c4b1f902b274a42d47bb930d1ee658a2a3fcc1723893c165ab88e9181e572ca468f0526fa4a7c60b564791c2122c2f78221299658d4b23947f239140a6814860511c223c4877848b1f5234144768b072eaa3a9458791a51e6a17bc830905b2d3e383c5aa94df11e658f445f88610ca634c4ac0829b051a595461186bf05fa6034a9e935b0b32487c8eb91f51dca39cc9ff9570acab317c583922f2eaa3a9458791a51e6a48e4607923d192e441c478910319aa31cc59f96a91692490c5af90111bde4924a628b812399560647888f30ca640a445f905b0c0a2384476958125b20c5418b96551e45560647888f30ca640a445f963d160e5d547528b0f234a3cd42f7848b21de416c30288e111da5a7c70794df16aa59147d48d052b02308c35f8221301a58d4a9e902b0b4e4e947918dab2391560669888f1160e48bcbaa8ea5161e469479a9239181e48f464b860511c2441c476837d220633546398b3f2d522d249218b5f1bde572c9de9249298a560410183d92a624cdc8f68f63044e1664b1391332de956066078c9711e2440c5c091cc9b5738c481d51f191e217bca6987d70faa485a707c5ab0b3a5c7c79192d9205a479aab7d02d23cd47366728c5f19aa31cc47895cb232631f4647966b29d25a14a3a8c2b2652305c67a8cf72b6a) (q (ReplayFast.packedGroup 6 0x23bc47888f32c7a23d4afd8d3110c2325c336910321f24184a3d8ed9181a47346118261046e5e04954959b2b8151eeafd88f111e6194c47790f920c251ec4798c9711e223bc88191332c420b3c61190a7239a4a94366547b91c213c427c947b2c0a3f3cbd755f1a0ae23bca8b878f11e621844788f432be258f447a86530cda122c79f85ef11d257ecbb08299052e0a6c7c3907d1d6e3e3c11b82c905823d1c47788f311e23d0c830921f292a5b0a7a3c8e109fa4accad193c70f9a3d1c7ca4ed99e1e1a7c76c500191e6218447886531dea418430288bf2fae238471891ad016a5f8c08a8f112002429cb2e4f8fa0c24abcb1d8f8f2b3a463abb0c8f510c223bc3c7848b205a5d844cc86f92b9257e4aff84eb1c621a6481d928e9e87130c26096c2a0af415ca8b8da511e5415e79f90571e8623d44788e6711d2545c830830d11e621841b88ef1051a0f649df85ef2c6e3bdc3e687cb2832470277bc8f30ca619b477a8f1b1e0e3b7cbc0853927f20d7477b96bc9de308d47784f43aa2e3d0c26184c111e6376e43096c29e8717bc8e0505791e23cfc83090571e86365c6ed4f43a5b2545c890886111e5415e82b8f3f2a2e23c48308f4327723b947514f43aa2e19b470388f29bb74b641ac97811e35375e6eb81971bb63f8a6e0d0b12cf65f648538dc09d470dc43368ef51b2e23cc3298da510c21f247fb91d52f823b7cbc08e6d2d6a4fe41ae929b1def4e0c76097d925a1415e2f791c09edf36246c393f51edd41d694282032afd3cfea8b88e30bde3cfc42490749e7f23c479f951720ae385c9fd8ef6a0af23c479f951711de415c471843b1dea418497997e309e2238405a811520023f2ca4a8e171f06212477a84f120c2238405a81151e22429c8008fcb1e7e545c4778ea311ea0c343c7848b11c610ec2f7943927b223cc47a88e311e2589c7d586f30df647e47a18fd49def130c477878f28323ddc31896129fab3f5477b505791de1e3c24588e3087617bc44b86f720ae18c473796f71c7a57c4abc8525283139be471852b1cde477279fd51711c6212447895171e7e402c26188f528723fc46cb941522a5402e2f791c09fbf23c4305860309fa13e47ef900b203a3ad2a0bc5ef1122505a84dc78b0da64442754d76f1d52604a9f1c4c527c53cfe1468ea32a2e238c21d88f10bde19b47dc8e1727f6212479f90752136571c7e19015216e23a430284c309825064795901308b6170424b926923d23cc4430903b106d42de2f791c0a137545c75188e327f6426c85b933e9d47545c47188490cda3c2c479519191de1bdcb7b509b91c6545c36086bd213656bc47788e321364ee4a2c509b909220ba7ccd2ed21714836c16920caa835c0c7bb9540ae0323d41ec9700ac6f3b948e0516b908241dc416501d8eb64072a8bc8f10bde545c47a916b11de225c8a59415238145ae2f7967122d6545c47888ed11ea0b84bcd82030bde23cc430907911661f24b1e96072c6e3fdca8f870d2a0e5f047368f992346371c7da90272626588c197836328fa5f347e988332136386c8c8916d1d4639ecaf58df51d66377409e9373215e15ec9308f2aa04f409c7e99538a2d723b447895170bde3d848b582e11c1e23ca8b5d67111c1383e47a90790f92547c8158fa984523f4aa8bd51711e55c5e17e9716a563089c958551791e2545c32988bf1f5217bca0fc8612382130c260903b105619ecb005517aa2e23ca6d8d64b2d91545ea8b8db12a2e507c7d48e0f2a2e17bc4ae916a9b6323bca0fc8f12ca6592cb64516b91da0b847a78fb50f72427c3f287e9229d5246a9c949122d5545e4798e0f1f525d545838ea5161e46942f79517283e23bc6d890b52dda1f347e956ed8916383c47495fb11da0df447886531f523bd42f79061216a411ca0d96ed0f9a4a2c7d688e1213e1ae476f97812d3e158c9cb8dff274a0aec17391c71e22487c73f85191f4a54f4755932c9bff23844ae88e911da5dec17c9169232237fc0fc8eaf25523dfc04983e1200237a48ba4db1aeaa2c1c7528b0f234a3ea47b08c9719aa31cc478941f11de440c9178f352472303cc17923d17025a54a878c5f20224924a62963d1a6221846828af31cca5ed460b91c518fa323ca74947527ba3364a0e8c8b18f2319c6d884c3098240ec41586af0d7a5a726d8c5ef23815a7661c969c9bd337a4c00539782e24e5aa0fc8e92eaa2c1c7528b0f234a3ea470795172bf623b4830941f1b620b2c1618f0f27ea501c4c084f109fa13e492a4db1aeaa2c1c7528b0f234a3ea470795171ec2325c66a8c7311e2507c881922f1e6a48e4607982f247a2e04b4a950f20c23bd46d888ed05c217bc85a91790f9a05c47e992989b632bcc7328b5726f65ed460b95a7294e4924a62963d1a6223b4170820312ba0df44308d050bde5efc8b58db114d2470426184c12ef640ec12c882b18461abc6158c392d0a48fc63e8c8f29d251d49ee8fc719b24d24a0e96f91c9a322a92ad25522621c947d5541f91d25d545838ea5161e46947d48e0f2a2e23b4afd85ef20c2507c16582c327ea59c4a03541f91da0b844ae98271e9e393c101837d283e5e348b58db107720ed4a678df51b723734759517985c217bc85a85250f9a45e484f8fd31dbe41549cbc16b1fdd545e478865319aa2c1c9178f352472303cbaa8ea5305e) (ReplayFast.packedGroup 6 0x194c37c849d2b0a50ec76b86b323a543de47185ed0a5e210c99790f69d97216441c8ecaa79f112c9e794ff1e9223c2a14d429089e50a471e8e391e265f4c4714f1391be51cc47994291ff63c4c470912b11d2078471f88ed20c219f44789513016a52246ec8f5729760af4bc84f1391be50a44798ffb1e2650a44798ffb29ba113495a8eb1290e23c2789c8e111d2078471f844d0cfa4ad49458eb111e23c4c6ce9512a257537422692b51d62521c4784d9d9f965ff274dc8f1290e218474d5429a8e650a47fd88df28e63674479912b11e64b047fd512b91c223a40f088ed20c219f4430837d11e21bcc3ce80b528065abc0b0912b20b238a476396432b1941663ce86f30cfa23b402682e70eee08a482c92872102544aa14c8e30bda50a4af384cf2271590e7c19642a5831ee443088f10de622fc329879d2ad65f82b92d675160e3d7a6cecd9d11e14f3e9e797249b3b3fec47984cf1dce180c27c91550f721e8437993b1099e228c7d58d9d0ea21d547c192c1281e14b476387ef0e4249e287bd5e722c54ebe45193af21ee4c7475a84892fb53fee4778ffb051a4a9c71c8e3d1c7e23cc46f947311da0bbcbe988e3009a113c47090212e1260acb985143a28623827fdd2a71c7e23cc47788df28e6113c47088f10cfa3feca8957d390865f4a953c8f3254e238c84988ef1e864a9ca3988ed22f62384b6d88e2a1271ee48724f43a54e23cca5c88e2a54f23c446f92a71e862e0464b88f326f63184477947311da5b946078a6b2456424c46f947311da013447988ef10c211448fe929f112a22cca26870d287a552475d9683225a567a94fd47311da4a7c46f88ef051a08acb53529f91be23b447782ef009a4a62849c8e11502483c9e4917b2bea5dcca9897092d162cfc6828c2327ea524c17c83012b9e5d445a4886106fa5a54849950f15e64044b9793e7253e305c615954911de565c0ae828d2b324a5409a96f2a04323b4a96822106fa40827a1c8ef254e0a3447988df28e623b47a188f111e64b14960901b11d13d0e470917b2a625a7ca4995492d4d4a9e47888df28e623b495388e111de3d0c47987b906fa417cbe54ffb9e4e23b282fd77303c21ee4476804d05de41840b0929320be3fecb5c8f8f1e363ad476f93f91d82551c895835d2231522694996aaa54f23c447992a710c2114433e949d29121ee43d088ef051a511c7c5561191da013417782032f7e253cb0852a791be3d0c479944728e623b447782ef254d5e460b0836506b25e4482152a7861a57ec95397109e8723c447987b911be51cc83097cb2ce723a445f87b911da23bc177816110c23c8c9328edf1d82528c985835d1dea5e44b395755aeaa23a2793c28d2995579e71895e71e4d5d5626793aca42f112c95956a791de57dc1ec96a7063a48d2794c8612dcd3c2686993d31e1234c280dc8f310c258e2a51c8e9092e1704a5154739b4a23ca967d2cf28e6406a8efc5e90c0216f48ef4e359c6a179abe9c5ed2fa5457671f915ca4c751bc987573f846a5cfa85fd653217d52960b094a4a2c308f49575303a606458479592631e513ec67d393deb03360643189418a76723d4459932aa9b75c7cae0526fa0be4a349574edb9db643a2b7fd6ff253d54ce67288f3236a55f4a9952ab9ca2471ab09c66d2c255fbebb997ee9fc308f4a60959d018254ec7f091c8ae0b23a445f92e2a0e338b483853f9a0c23b7c9fc4e699cd25c12b09d54911e959dea3f9676a9ef5a7ca03575996ae5d62b21c8f11f56481c8484f8b91e623c432988612b825ebc7c54f8f91e6194c43091d51cda3c6a96dcf59219259d27d1c1392409595e476822104ea60c281cd3392e3d5856b0a962eac5760bcbc796952c55501eafd94071d5d41ee97b9498ab335664aa183e120f54bd697a95eca01f59d4ad45127846a0ff4893505d981e23b467288f316ae2cfc98c8c17238a383463e8c67191e31e4a748c8b28ea50746768cd924ba4e44675924520ba49fc67c927b19ea33dc40c881b068e0d24bd5900f20713aae7559656a0df2d7cbe3551791c202d4a01513391c244ccc168eaea0af23d47cb921920d14bde97b88f511e2415ca8b85ef238241841b4835b282a365c8375517a5ee23d4a8b866d1c0e23ca97bd05707fa4bda845c8ef05c2605a97bd5170cda23cc945886126d53cfe47783d906fa080c17098271c9e0884ab68f672bd2012c12750019bf25b5a9b5d6c90f964482a79d64b274e53ca82bd51711e2415c9b590572a2e23bc4798861200223c482b951711de3cfcafd878f25ee23cc8458161061a19b424585ef20c25ea47d18299052e0a6cb8f928d25b63e3cb2d964328324a1476394f72c25400647488f12fae130c8004fa391de57ec479830d06e2058477a90611e6640b41e883d51f22596cbc0836d1f4608ec11e928d25563ae49378f1b29b62382937d06109fe49bc89994069f2323bc3c792851f224eca845c8ef091617bc44b86f72cce422a9b5c8ef0bde23d437b936b1f62485a97bd05711de23c482d8c972a2e341497b8cd522061e3c2458c5f1e7e4dec87c8c732eaa2c1c7528b0f234a17bc479963d10c223d46988f43200223a45ab982f2be257ec96c977f062a21245798b811cca5a54bc7967516be4a7ca88901124925314a3d82991f0e41f47c78ed926c2303461191cca8f7)))) (q (q (ReplayFast.packedGroup 6 0x508c36251d58d9247548e88e6d1cad4596a49866d2f7d3c0ea0a8f02a5eb29ac7aa92232cea44bc46f88e9220e2d544708a8127924bd4a2095669e071f5c781906526d13c3660c8c2b1e1943362f490cc9c6352bc95b4f0fabf63c3a8cbc8e311be23b4173804d1f4e465aa06cb6d281a2daa6cacd951b2656e2a57ce251c4e46d26c6cd8b1b1a56e28acc8f50f764562963d1932ad251fa938cffb2f3623c2b6dc8f5116a50c297ad2f51831385670a8f54aae755cc9c64fb7acea2e048974e9798e631e27a8cc0d2c1a3d446d04da5ae0a487c76b4ffb9ff636944718e971f6e56bc47796db1b4a238c74b8fb72b5e23bc2f688df24e24b1ca5790b8a4e336944718e971f6e56bc47788df11c249c417195daadb723a40d381a52db6238caa68e31108617b42979165265e237c47090f71e56600c936867522a247043088e7d09a247dc75692b89f6f369447197a51b4a3edc87b4e979b4a238cbd28e971ff649dc0d281a711be3694471954d223a210c2f6852f265e238487b866d23e24b94b7080b5052e554418c8e05205650fc47795df21c53a5e6d28e972f4a238a74bcda521ee423c47952779b4a238c2f6967124ee23c446f88e91b4a238c2f69271295e5534718906111c243dc74b88e3218241dcb7e973c9d2f23bcaa7836b1d2e23ca93bc8f111d2369493b88e31086237c2f694af2a9a38c4297932f217e23bcacf97e9099241dc418886111e549de6d28fb721ed42fe24f89710a5e42fc93b97949f6f423c47952719b4a238ca5c88f29b4b369489388f3211e369446f92712c2223ba938cda511da237c4798ffb24e206940d38fb726723e1c47889452c7a23b41be92e92d2149c66d2912724e223b484788f2a427484c5c095eca4e3237c1738da511d249c430288f31d9623bc1468f272a5a5d54938552da17254b44788ee5214e22fc24f91432d82192c8dc8763304d3b2e4748605258a53743dc88a31d960b9c11088e90c0a4b1402693cf11e25c1c8e94ecb91e23b2c90b849f2e0a2104bd492c3213255142bf97e8a4e323a46d288f311be2384afa927129963c9c14c88ef2d563a6a6d2c8f31b4a598c4b8845129da3fec8ae81a5034e23cc43088df20c20134a548f0f235e4bb49ea837324de3fa46d988df009a218447891551e4214a4763954b0cda5b1cc0e93249fd323bc0fb8fe925625b4491053d59ff6457446f81a511e63c3c84793d51ff6457447988df29da069483094a925da46bc78788f12af6423c46f804d062a4d9479953d5af7e23ba6d2cda511d95b46b4386d92da16076244981cacc753b47fd915d034a069c47988df11c2448c05a88ed211e5e1c94688ef2cc64f5447688410c7a4034718866d10c21ee498154eda9da3fec8ae88f31e5223b4477886121aa069c46f9061051a458447894472e013ca6a7688ef0cfa3fec8ae81a5034e23cc43087b911be4184026837d05de3ca478791af255e4aa40fb94832eee4884bef86d92da253d2794c8df29da23bc17788f30cfa0df40268ffb22ba06944708f0f2d3e23c4954951303ee520c36c9220a9db53b44798ffb22ba069446f90611e1e4abc9548f292d5e0134aa556af90c25aba8aec8f310c21ee446f906111d253748ae88ef2c724bfc46f915d11de58e4171828d11e623a4acb844f12e218144788653117e127cb829045304d565e46f88ef051a565c43087b911c25a7c8bd970930563dbc41883011086013447782e3051a3d3cc1a98170fca3ed483e9184a5ff23b484781611d2e2384227845125fd3a5e336908f05c60a3447488610f725c2481588f1214e0d7432988bf264a5f64a518e96a08b41148dc5639a2ba23cc83088df10c219f447487b911e21e7432988bf2a2658e4bec97e12616181c30093af2ce61b4c96753af8f725f2a8aec8f311d253748ae88e911e63cf446f88e905ce4ebc47988a329ba21843dc88e1016a23c432988bf2ca64454b1c9265100e38ec71e844d23be3ac424e95851afe1e6c35c87a7281d457647688410cda18f48ae88e910c21ee447894ff0ca622fcb8193171d2e1accbbe5303a8864c0a9d7c8f311be53b447494dd10c21ee49d788e9279e114497f53af91d2218433e837d009a0b9c47093af1c7e544c4784edbab9e5bbcbfa55978702565aa54c1a52e6a4cd28d7c2991f0e4fd49575519a9d234c4a8c54ed91da19d442094ed1c6218f43be91af0d6a1acca5487c50f8651bc76d54a9a95223b2938c15f24e13fee7fd88a3285223cc3dc947311c617b42978843265e25c447890bf0ca63b1c7c19099092a46ec8dc86fb2f5d3b2e47888bf093e1814a6e915511da088402682e7258a4b0c2de91d31c7e38f42258ecb2aee194481894eb21b217c4a5751d3ae0a23b48e9837d22cd51ce47987b92852237ca3988ed1ff64184227897110c24c74474939f11e242fc75d8f0f255e3e1cae088f10ca6589cbea9832a73f3fec479963d11e14c7647994291e7a3fea97fd2ff263a181496292c32fc212649cf57958bda5e548784fb185ce3e1c7d85795af2a5e82a14c8df28e623b4a1488e121ee23cc8e588e92bf6448e1738f0f2cc5472e46f947311da3feca1488e121ee23cc43091cb29ba23c43dc912311e2194cac286b92d11448e89187df2035503ea078830a3975a7c47880b523f238140b091cb027246aaa7fc8f1117e) (ReplayFast.packedGroup 6 0x2d496f9815214a23ca96fd4930ca641cc83291bf2b0942964309688aa3f562c47791652b1623c4479951f302a23bc474849f0c0a4b0c852961111e6605484750a5a2aa1ee443087a9106220fc852551f91de562ca8f94930cda5efaa8fd58b11de547c96f9610aa3f562c47788e1302a23cc3dc88f12f36423c4308831108646541f983f921154b7ec0a908f11e5465647888f30ca62184bcd8ffb20ee1b0aa8dd51b232938ce808924aaddf057cace5825a6f659d45c0912ea11723b4477828d2f7e0df49f5908b044e4fd483e9824ad1b3994b469222afa317a42f897d0ad1730346118b0f2d16573c76d96ef24764c84ae5950f18fa4ef4b3c55b7aa8a56daac5d81511c617b4ac590e50f864704421852f0fb638ca83bd0a70f3a5c22a1fc8ed181a50fac0ac8f1302a0ff4bcd5333a6ba4ccac0ad81511e20c34bcd5815b02a41dc47992df2a3e2384478865310c25b6c7fd979aadb71ea47ec5815a5be547c47088f111c617b429798152db6228c9d895af0f5223cc965865326a25cf49f4950524e21fd47ec56db91e25e6c47788e32db647649e888f111e6511c3dd889505c64b7c2f6852f302a2144a8f88e1051a0f647fd91db250a07ec19687ef1b025da47cc9493251a5cdcb3287f51f654b7ea8f88e111e223b4173822925be37643d4976502c201341b9916911e63ba470c88610ca63c843628ec721663b4cbad576591c617b4a8f967111c14b7e47791fd11e25e6c47688e30a5e5b6c47792df11de0a3417397651e9d547e478979b061a5b6c479951f265e3fec93994c11f4621847c395212dce43d2939d32f2db653040f080b511e208d44798ffb1f464a347c3809324e63e4c85387a920c6031c892551faa3e4cbc05a96db11e223b41738229271223cc774865310c246fc361830d1f4619f489151bf8f3a46fa997c8f311c6210ca8f852f0bda228c3dc932eaa3f23c447788f31dd2547cb9f979aaa3f23b4a8f88ed016a4434797917aaa3f23d48ac951f288e47e2b9fc2e3051a5cfcbca90630ca6218436156db91e25b6c1fe979aadb75b6c80f95af20ee238a9c4d3891bb20c6cb19501f91e223a4b6d8da9203e3e244794da991ea22dca7d501f816a5b6c47488f111e6194c80f8da90cda3a243ab8489261e4becb2c86fb23fe5df2744c8e911e25b6c4798ffb203e36a47449311273254dc47488f3203e5b6c4208da8aa6f218498d95870a72578a987c65305c60a34831977ca623228c379877d262222fca43930f2a6e134c8cf92cb1ced36a67fd88f10ca622fc47682e704521ee40268373273245a443086f30f3a36a4374970ea03f23c447986532db6228c47488e30bda14bc80f94b92512214476798151d623ddc24e84810b2a170ca24958508721e9c3cd8d9aa97323cc47488e32db623b4a5c9398adb723a447888ef2db6576c470860527fa1e842678eef2d8a49c2aedc23505c6576c8be94f8adb723bc17188e911e223cc45f96db1ff60a348318ee111c23bbcbd992c526ce3b94ba3939b2aa13b8647888ef05c623a447996db051a3fec77088f311d223c447796db051a3fec79791f89dc33b844765795a92619ac8154ee18ca6418c4308fd89f133cf4470539991e2194c9cc8ffb016a0b9c11492931f1246fc75d958510c24194361579d91d222fcb82979ca7fb23c4bcd82e30c0a08d4478828d2a9e0b6477293fd24e23b827fdd07b1ff5567e60b930518cd54de3ce866b2a6d42fe47093c915022e04a20521d9846303c90e88ec9f4706947d1521d9e724df490e4eef91c2133c777543187fa50c283bc8f1224e5e6aab7c8f5305223bc1fe830d047a5c7cab74fef91e6194c43088e9117e3c8c7c7981f1e0e3b7c7ca8ec126164a6cbdc8ef500ae3fba860cc732ca13b463038ed0adbf0884b6f547791e223cc83d8f2eabbb23a45aa91072bb9486e2f7978925ee38d2ba3c2e1051a3c5cba3945ea92b1304a4a5133846208dc89954dba9b623d290acc2315022384b4292312b664852bdbcc231502238461597b72d0a56cc90d4e5991e223cc83d90ac9d2323cc83d978920753a5e66a8d3118d231fc64794e928ea4f7466c941d1d2e322a8ecc8f5051a4762746c6c51d1a3a426d4c6c5132a1b226f1cde31b514cbe9978e58a06b181481a565199aa48f4a8795cb20225944adc4dbb9bde441c6dd53c584024f1419c4fd191be13147e855b999aa56e4b3d9476ad375a6cbac4ee9a0f649c2917d22f24722cfc77450e386363602aefd4af21614c8660688ed184643e499051019da64402ad6c8e127922a04ad69456a87f305c98251f1960e5102b4dd5b52d363d32950c605254144763038feaa0df4ae4b4252dba4562c3c70a8f5f25b641ba93bce7f21bd471ea9d91c6a57356ccb7c5573ab6a3d7cb6c91f72d655396a9d94e4ab074df4ac19572a0e3237c25f8e2b20e15e66a748c6728ea56c663c95b127b941463e190509c3b3d34a2b5837a47e60dc6d04e1b9c3638747764d8b9b2636446c588df016a5e62756cd8d216147de54b851515295f960ae97e4b03323b43c798192c9d49b63dc90e4b00717b48e050b58bda532485a5743ab6a5446a8892c720225d0aaaecb6b16da50342ea955c9e57211c78555e39f2a578c75a561f844e43da717c5ed1c4e38bcb0f52c79846433c96350f7809a0df40fc92209cdb)) (q (ReplayFast.packedGroup 6 0x601abf9d7f32cbd528e87294a31c1a23bc14688ed306a547c7a488e29c1b23cc70688e1294623b447890e511de0b8c14683d91c06080c7a78fb5306a547c47195f526c6194c43085ed238222fca6491510b3a16b48f1947d2cde524c71b91fb22b54d8e63096e5181e2cfc5408ea5245a2bc47a5975117025a54a879011184617b468291c126c6339498c8b071cc94c6659f8b4916ae2d7c5408ea5245a5d44b4a8c0f26323c1460b902928a93836a5188f318c223b4b728c0f21ca2cfc54088ef051a60d4a8f8af11e962d24752922d2ea25774a87901111d2441c5aa88e12bea308c9e488e30bda380c6828c9719aa2e0485a91c1225e31cc535972f160e4d8c9638c17243a31f47068c69249e5ac2a8fc8ed04060f64bdf837d2a3d528e87294a311de5de499388e32672604c579976f051a57ecbf78a7f1c3623cc639912726f6325c66a88f117022c1c67296711bce34c43e488612241379e2f78a6b0be217a4a108f4b2b9e5044b4a8c0d18c23994bac947f1eba48e47a9950f202231f492794c5182e2d5c8aa8d050cda3c2c41d97d1191e53a4a3a94b519da507492e8c8b2e8231e467e8c671bce5834bee96f89d5333547544e1b91e6528cbbc932711c6449c70d86051dce13246ed576fa1ca528cbbc932711c64ce4c098c0d11e6449c6828af328424dec5c08c61192e335447888e916aa5dbc4748605093e4b0c99e8e1b1a624d8c3e49462aedf441cb788b071ce23394ae7968d29be59d4b4a912f2a1e51fc60b90112ede319cb0688e326f657b459f94b2b02723bc1468f3f306a533abb7d76f19ea33dc1a49812a8c7518c2c097e8a64f17b4b385779a94623bc14688e1016a19b4bbc93272e4a4834471937111e55c96477828d2946238417e80b5264e19b41ec82e311e64dc4b9285ef11c623844778f0b269e413c06480cd01a2476c94e82011d015c9687288ef29462384146866d05fa370c479932726e257d46068b81150223a4b7888e326f64f245359725225e305c75295cf29be5a54630947f220e3d745aa92371ea6543c8088af32ef2325c672937b1a0a4f2466a82531c0e43f4698967b2ede319c8f8960ca0034004a3653ef91d2441c5aa8b812bda2cfc70e4dc391c202d4477810d010e531c6e193eea947318447790e519aa23c433688f310c2528c72c9035160e29ac7e6922b11c62bccb78937b291e488cae78c0d170259d487d96952642194c430866d2b461b543d49283215a33949c0966711661f24b388ee71f1e17c47ef538191de19b443090351f9a43e46118b812cfe29ac5838af32446194cad186d322aa318464b8d3130523414a4e93811e16132442292a32f6a379cc0a54a391e6218433688ef11c202d4a5197731f9a238cafd9787293a4dac47080b511de528cbb990e511e63f3447195fb2f0e34145c088f1291e30349bd8af315023a949e48ce521f219b46118c6114d6483c70a95cf2e5e3d64b0c90fb24865a548089321167e5bfc60b930518ce51547038d30a8ab325c66a976f19ea33dc1a4981398e6604a7e6c8611cb660a47e654a391c223cc430866d11de528cb3e83fd293a4daaa51c8e1016a528c47488f111e6194c430866d21ca23bc1ec94551c0e1f2472d8dad1c260c34aa8981f1d7a562aa2ac8ef11c202d4a518d8b14d62a04752920f1c2a23c487288f3291e4dec9e48ce510c20a341718c611a62515487c8c2311d2441c7528f5d16aa48dcae794df181a48f49219011117e325c66a83fd1a0a44845c097252d2a44bc9908c17260a319cbb78cf72afa1fcc2e0948aa8ab40aca2a92d906ca4482a2acd3111e2439447988e1016a528ca47937b11d2441c5408ea51eba2d5491b8ce50ca6218487c866d11de0f6414682e318c2325c66a907728aa40ac7c993252fb231cc83086d92f3a43f477a8dc121a22c1cb458d0528165a646e98dd71b95528e47888f311d222fc32988610cda23bc14682e311c617b44248fcd20c655447c993252fb20dac1ae90612f3a528c77a937725a146564708e93298e4184a90567d851a0b8c478907720f63e4c81550358f524a0c47488bf20696056acf976eab170dc41718d8b1efa5ce4bab928caa3f56f49fa548f8cda23bc1ec828d06fa60d410195bd291e5b2c36c93249b6323b4afd90f71d5d439687288f12ca636c4a8f50e5aa3e3d8487288f12f3623bc146958b2926547cbbc88e10bde59c2ac5d0e52b16605447988ef2c222184b3e50e591de562c8b2981511e61ee4872958b211e23c4430979b232a5cdc7fd83f307f2422a8cad81511e6423c478979b2b1623843dc90e511de46541fc83f321153d9e09e8f669e9317b4b3854dd8bda59c2a8fd51f292623c4c0a979b2b165374479908f214a6054479908f2a3e1a0443088f12f3653743dc90e51e9241cc9d88f212d1e3aec769904f232d41ce7a4981511e6423c476958b11c25a7ca6e81e111e258f43dc90e5009a547c34090730cf6194c43094932f3657eca8390f726ca465cb438df125523abca86831d23e63ae40499839202a58046c7947122e93d26c0a88f3211e23b4ac588ef2a3e524c02690732531429647695fb21ee4bb2a8fd81511e62184b4450a39d7257ec8518eaea9bb23cc47888e929ba547c85293b120ca23a447888f30c0a53747a495451dcd4296a8f88f311d25374478979b11c2) (q (ReplayFast.packedGroup 6 0x2cfcacfcc9721f2308c6068a811d4a3d7490791a52b9e48e47a9924311c24f245798f5921f65a54ae593bd2642492ca6296ff182e4c146338c7f191e53a4a3a93dd19b250746458c7318f149066828c2321f2456c98b8b8111c24394afd88f3224630345408ea51eba483c8d295cf24723d4c92194a311e258f4424977f23b2317c808866d10c2561c6989103192e335459f975116925a54990924b298a33949208e2b281a38bc80b8b572cf22d7c63f95b52b3d49068ad94a311e223ccb1e90e510925dfc8ec88e1262e57ec8918c0d170243e46118d312206325ca94924123994c5e47888f30ca6218433694a32f52238c98b93fb09161e3c83d941921865e24361934d2a814c5e87288e1016a456ca5188f111e658f447188490cda5dc498b8c7319ca2a047528af11e96573c9e48a6b1eb243ecb978f5d24725dfc8ec8c5f0bda218487c8c231a62440c64b8cd5167e431c9f38dbb2476490c8089249298a3624ac3932118fa323ca74947519da49745c097aaaa532124bbf866d2ee2218447081e1016a23c4a94943b03761becb95902d270a3e52bd5cc0d18e63394478865311c207849e48a812206439466a97c7182e4c146338c791916507466c9245272233ac93f93d324f6434cac48cf919ea33dc80b90b1068e206408780572f563c44af690a728ae5df45ab4d8991c602d470291f91b12360437d97f2a62f23cc471866d26e154a6424977f0cda5dc42f6886111e25324a948f95262e3ddca1d5529891238b471288e1016a23c4a94961b1ef604540da91949d9f02d4b4f9714a2b7238405a94a311e223a48ad88f3117e5ea4767965f05fa018c85c895d20d617bc8af921b0f1e5914748983b206645448e0934f28fa487c26d80d301a20334b8595d9253a489ca4993aaa0d733945aa8a811d4a3d744749107246e456c6068ecf15e63d2cae794df247a41acb2f8b812d2a543c9bd91b7225e305cad394a721ca449c68294a311e223ccb1e8d312206325c66a8fc12c1a3d4492594c5296a439466a8c9716aa2a047528f5d11d2441c91b915b181a3b3c5798f4b2b9e537c91e88e120d6597c5c096952a1e4dec8db912f182e569ca5388f12946440c4798fc11ea2492ca628ce521720fe48938d0505fa5b3cb1e8d31016a362cac292572e8233f4676947529d2323c6398c7ca96b317c6338c7f191e53a4a5a941d191631cc63c558591c2018c67a8cf7212e59ec1a29585211142e68728cd5192e238405a965f2172317c5aa8a811d4a3d744749107246e456c6068ecf15e63d2cae794df247a41ac5c096952a1e404447894a322064dec8db912f28fe492ca628c1711e658f47e088e1016a42e462f91271a0a34c464b8cd52c1a319c63f8c8f29d251d49ee8cd9283a322c6398c789f832e04474910716aa57b459f8fc0acbf528c47488f32cbe0ff4336928b3076439466a8c9721f22d545408ea51eba441c91b915b181a3b3c5798f4b2b9e537c91e8c2324862e04b4a95cb277a23c488188e1279241ac9bd91b7225e305c982983724965314682963d1a625db4ac48a6b27dd5db66348c7f2eda53a4a3a93dd19b250746458c7318f160ee478921b300d597e5aa8a811d4a3d744749107246e456c6068ecf15e63d2cae794df247a43e4611924311e223cc835937b294658f469888e12206325c8728cd52cbe31cc672983b11ea23c4893866d11d20c341b881610bde23cc83d88612f125f5c9af88ef1fde3a4426091c0b07729acb97983b304a572c60b93bd260a4924c1b94c518fa323ca74947519da4974ac58c5f18ce31e4645941d250249fc93d9589160e42fab2fcb5515023a947ae88e9220e48dc8ad8c0d1d9e2bcc7a595cf29be48f487c8c23248619b4835937b294623c4479963d2206325c8728cd51a0a4a2cb2f8a6b2e5e60ecc1295cb182e4ef498298372496531464b8e972b1223a48838b5511c24f245408b072425562e0b08ebd06e20c34b6780b505c60f64aa797091b165ce4ac58301251a4f14bab4ecfa94623cc8ad8ecf2b5e19b49b84ecfa9463b3ca9f88f0a0d7528c479915b11c641acad7866d26e141ae47194a31d9e23c4a9fc8610cda23a4a6488490bda38bca1d8f77262e5e7436986d51f2a180430384892a7d561613c90fca36f46dcb3a515b91d2441c5aa8a811d4a238447894a32206325c8728cd52dca57d461190f92486456c4718af326f63d2c59f8b812b9e5d445a49695225e433c9de8fc12bda3064786983724965314479963d1a6256141fe83f918e657d43368d05294623c4b1e8d3110c24394b6782e7016a440c64b8cd518fa323ca74947527ba3364a0e8c8b18f2319c62f83d904063394676925d2e8233f467a8cf7212e5bec40c8347069241ac878947d2cdd43c647890f126023afc9af907b2eb95616471837d009a5b3cafa80b52206325c6398c7d191e53a4a3a9585051a0a6414b8c5f20fa319c9148c791916507466c910b1a0a08a4ae2964d060233948129514ab0b194c430866d016a47e486d928b214e4c94ac286971cd53f06a5991b7960e39928adc8e12bea19b417388e9016a528c4788ecf109223cc9b888bf2ee2194c11491f9237e1bec992915b236e5e7485486d50b4e3f026d2c8e9117e3692a1dc66d10c22124ac3865328765ea445f8f951f0640f498b849d29a1597e478907b2f12) (ReplayFast.packedGroup 6 0x31f460b8c8f2f6e5e62885c8f111e623a488590950bde0ff445f8653283d425688583fd1a0a456c60788e111da57d4611909517022a047528b3f245a537cb4a95cb2dca543ca5188f111e658f469888612206325c8728cd514d6483c91891a5169244bc60b94a7306e492ca628ce5296a25741fe88ed06fa013417383d904064a646c591652a3e56f411380852e8a5424af492d91055442e8ad88ed11c242545c08a811d4a2cfc91694df2d2a528c47888f32c7a34c447495f52dca303c8818c9721ca442cb3e925f11e223cc45f88ed061a05842f78f6107fa380cbd196452ab253bc94295cd2c02130c8e0525f9a0a497c5a490b52de1442e470915b11da31cc60795f5184642545c08a811d4a48b4a6f96952b965b94a8794a311e223ccb1e8d3111d222fc3298861016a440c64b90e519aa29ac90791a5169244bc60b94a724925314918983718fa323ca7494752216194c476837d009a0b9c10190771b1645948c593252efa508a885cc5f18ce31e4645941d19b2442c67793911a0a497478495c51c0a47e467290a71d761bec67592df1caa33e48d88cf4a4632a04752920f234a2d248978c1718562d549188b072b59425647488e3212a23cca6b915b181e238447695f518462a047528af11e96573ca6f8b3f16925774ae596e52a1e23a4a5188e31c5e23c447980b529924b7c45f865310c24254a698d312206325c8728cd52cfa41ecbf88c5f0d8631cc6829011214e492486d94c50df64fc48da919318fa323ca74947527ba3364a0e8c8b18f2319cb428c2b182e2e0489754d787fa42d2a69c8f12c8a17b4a6994d71e064bdc71a509595023a945788f4b2b9e537c47188e9220e2d54470915b11da57d461196e5181e4f2447894a32206325c8728cd514d63d64aee950f2b9623ccb1e8d31212a0ff45c0912f160e305ca538c2b1d0660dc92594c52b622cfc90e55b19a0a23c48818c9721ca33546348c7f191e53a4a3a8c732b61425647988e111c62a047528af11e96573ca6f93c914d63d64aee8b5516be5cbc84a525f99ca3354639950f18be404492494c516aa2d7c611912f2bbf4734a888d8d2bbd4256470915b11da31cc47888e9294602d4afa94c925be58f469888bf0ca621846078c232b965b94a87910716aa4f245409103192e439466a8b3f1c5e515cb8c8c17294e30ac92494c51e56317c9638c7d191e53a4a3a97f11a0a4f7466c941d191631e484a8c66afe30b9cafa80b5045247e437d92eea12b2e049184f2b9c5e02d4afa94c925be22fc32988610bda0a347b590771e564c9472a977d2fb2425438e871f1d6a479c36e97f12a56497a8add15b11c2078405a91232976018c17e8f11305a23cc98b920d2072449c99c96cd10c25764a0380cb019e5cb47be929b027a19b49b853178cda4c5a9b8d371222e45fa98bd1232946238cad7937111e5448ea5188f322464c5c33683fd25163c2c83d934ca62f2cfc98b88e121ca23c48ad88f3294658f4698912307fa25748fd90f9184629acb0c924317022a04752866d26e22bcc7a595cf27923d6487d9695181a572c9de937b2e5e5bfc60b9305306e3414672945518d256245839148a69b23c4bd494190ca62184336978926be1b0c34a934d2a8147ee336928b2bf621841738f0f06fa5a7c8fd93250db21a5cb748e6b03f24cea891d15b262e2e0487295fb11e223cc32988610cda528cb1e88e11502448c60692412c5623cc47a88f1305223bc8af878f0916449c33683fd20f60c341b881610bde218432997a926be3f6436b86d10f4e420cab7836d2cb64a147c8902d05365c7c9788fe11d8e5062b15d67d20f6341462f978926be1b0c36b86d921fa42c4b1588f12f522184424843b251e1f3481d9419269a5252b15cc2321f23a945798f4b1a62440c64b8cd519ca5f5c639962aa4832384872915b262e57ec4799123181a2e049bd90f91846528c478963d1a622a047528f5d2792440c64b8cd514d6483c8d295cf24723d4c92192413052317c6398ce520224924a628b3f2ea22d24b4a932118fa323ca74947519da4974bf190e519aa325c61190f922b64c5c5c088e12bf623cc8918c0d15023a947ae8a6b241e4694ae792391ea6490ca5188f12c7a4904c148c5f2022440c6399249298a2cfcba89695264231f464794e928ea3394676925d169221843368d311092561ca948e2b281a38bc80b8b5719fa2d7c9e995b521a6305c67c93052cd154a633688f111c243948ad93172bf623cc89194a310c22124ac38cd5192e308c87c8b81181a2a047528f5d14d6483c8d295cf24723d4c921963d248260a462f9011220602d46399249298a2cfcba89695264231f464794e928ea3394676925d169234c49e4952916ae2d7cbd58b071ebd5f8e579972f2dfe305c9828c6718f2322ca0e924524fe49ecac48b0722914d369a697e2a48329ac47090e522b64c5cafd88f32246528c478963d22063354682924115e65cbc861904f167e43e46118b81181a2a047528f5d241e4694ae792391ea6490c47093c915e63d6487d96952b964ef4b67937b1a6202d464b96ff2b3e305c62f9305051a553cb8491d92ee65c04c1b8f6518e60c046f5804118fa339491490252cf1430e47092411a0a43948ad93172bf623cc8918b8126f6218433694a311e258f4698910319aa20c496c91d918be))))) (q (q (q (ReplayFast.packedGroup 6 0x238c87b9715181a449c682903926722bcca108f5d170257ec9bd8c7319ca528c478963d1a62456c8818c9719aa39947cc90f5284a0bf462f8a7f1e96573c91c8f53276a23cc8ad8f3d29454ed6c1796952a1e404492494c5276a361c05c81a726824f7cae0957d265251d4a749627191e3f2c63e919d28fe0364063975914d63d329daccd518e6440cafd9339207250945c09715181a43d417e8a7f1e962d5c17b82fb224e3414b67937b19ca34c4a6793b51d5e2cfc7998b4907a22d7caa18c5f28423d7487a82fd14fe3d2cae792391ea660bcb4a950f20220bec64b931f04b209948d9832706423e4467a918914d65a6cb3b4f4d952a3d327ccce6521ca442c47997a511c643dcb8a8c0d224e341481c933917022bccafd937b19ca528c478963d1a62456c64b8cd50462254c9b08f9925da4aa49eb934118be5704abe8f3d28423d7463991032c4e3f2c8ce8b3f01b248b453592391eaa3d4cc1796952a1e404492494c5265251d4a748c8f18fa51fcbac8b0724453996872910b11e65e9447190f72e2a30348938d0520724ce457994211eba2e04afd96cf26f631cc67294a311e258f4698915b2206325c66a8e251d8238b4a408e6511e2456c24a94a311e6442cbd288e321ee40e499c963d04624aa4b1395c09ccb43d417d82fd05ee29fc7328f4b2b9e48e487d8f532d2a543cb3c97a9272a3bb2b3ccb5716be56d460b95a7294e509462f947f18fa0964b3c967b204a011c0928d9ea84b5094b8053958c0a17049ca56278f52589ab8ad039267257ec17397151f624f5c05c831521420954b6550f7a2165e9447195fb11e623c4a51915b27621ea432990f722b6528c4798f3d16ae23c432988610f523864611910b2f4a238c5c08af328424dec6398ce52c7a34c48818c9721ca335472c866d21f24acc9ae955d160e5bc4b3f8a6b264a3b1cbff982f2492488c36c8495278e5a54a6297592c4e1bec86795c1034e2cfca5995ed1832559c91f8c7d191e53a4a3a8ced24ba5b2cac48c6918f2322ca0e95a1248a341493f98291f3943de47682e71e1e013487b90a525ae5fdc99a86fb2b555b2eafd8f0f2d9607e4bfb4e6594fe3d2cb3a8b071cc94a3e430928e9d1f5f647478eb4af4b5e948ad52e791e24ec470c88611e925b0c842c8ed11c63c3c1be90a52bf65e147699196ab574f1c43090612b561b1484290650dd24b9aabbc8e9117e4cf430293b11c321ea4430865320ca40ec7bb95772fb24e3cb60510b91d2456c4798f3d2945456ea5190e511e2238405a915b11da0b9c88581e12bae57ec026837d2d3e41347678fa71be236c48df81a701264d046c78eb3028604f447986531f5e23c445f953d0b5a4e748a894992a1a465a7d7cfaf218a37941d283b528553fd6a8397930d0240ea795c8e1021e015ca3555d7a21623848ad88ed2bae317cbb98f2b062e533c7fa970d29093cae479910b11c2456c47688f121ca528c60788e315e23caca6b8c7316ae3394b728a811d4a3d2cae78b3f2ea22e04b4a950f07fa3414b1e8d312bea194c43082e7016a4f248818c9707b2080cb97907b30061304261903b1fa6541cb2091bf2ada43ac76392deae5f2a047a58b4916be308c75295cf2ea25a54ae58cd511e229acb978e1d2f8e305ca5397b7249260dca628c7d1d52323c63494e928ea33b492e974119fa33d467b8349068e206440d95eeabaf23cc88588e122b623b447890e52946303c4718af11e56535c6398a811e962cfc5a48b5716be3394b728ea52b9e5d445c096952a1e0ff4682963d1a6257d432988610bda0b9c05a9103192e33548089249298a575c535907b3006136c26084c320763f4cb2091bf0a4a1b148ee8b071c923994be395111d5a517296fd0b30d89535e47095f518462a047528f4b2b9e2cfcba88b812d2a572cb72950f07fa34145a4963d1a6217b405a93c92206325c66a8e2f273a535ca64859d0b5629acb9792df160e47d479193e72f8e5dc4bc9947d0ab24b6460b8ef31636529c6158c5f242a45247f68c67249631fca629525256e5aa424491b49e572a045788f4b167e2d247958b5716be2384885915b11da3a94ae79751294623c4479963d1a6257d4329886111c65b9460780b52206325c8728b812d2a417483d967d239a3414ae28e05214e3aec361867b2832500282ec8e12216456c4768b3f294623c4479963d1a622bc447195f52dca303c9e49103192e439482e830d062e5c3468295312bbd41768728cd5192e2384885915b11da31cc47894a322065b946078a811d4a2bc47a595cf167e5d44b4a950f2bea308cae588e316923cac5ab8b5f2e5e5f1c60b94a724925314479963d1a62476462f905ca39b3354639950f18be404492494c519ca308c8e68d951b1a52bcb5d90b12e853cae470915b11da2cfc47888f311c6528c7178f2b170223c4a5188e122b623b4afa88f310c2194c45f80b511c6532496f97f11a0a317c8858c7315023a945788f4b2b9e5d44b1e8d3103c2308cb728c0f2792440c64b90e519aa5a54a8795cb20224924a6295df20f61b0c853950121b654cc37d93f0abbf33546398c5f15023a947a595cf2ea25a54a879011249253146728b49184629acb9793e72f8e577a7d5cfab1f9645caaebca811d4a3d2cae797512d2a575c5408f4b16922d5c5af8c23181e23b466a8f052f8e) (ReplayFast.packedGroup 6 0x546a8a2d0dd209e20b2ba9d0e511de0a34a3b88e105fa370cbd388e307b2400405a80632ea65e94bd388e311de51dcb08867511e643748278f0aaea73df49bc97531e2136f647a828d11c202d417e83d900c6238cbfe8f110222044c7be813d23323f8c6de8343067a60048a2500191de0804800547791e623c432997a50f3a218433e86cd28ee133cb5297fb0e0e22cc3e490371d4e223474e92a321bd5fee47988f128ee3864bd286530cfa1e7443086cd1e5e4184bfd88f52f4a133c33e88f310c25e9c47188ef11e260a48ec949d059a4e1cbdf92af0d225f7c81d90a3286d51debd288f311e219f4430865328ee1c1c45987c91f1e48caa3bd7a72f4a23cc47886530cfa1e7443086cd1e5e418447190e528ee238447a88ef2ee60f64171828d2d9e02d48ec951f059a0b1c1fc86d9255e3fe487e940703f65b5cb7d978b1c020cc2a3bd0e511de23d41ec88e12f4a51dc47988f10ca619f43ce88610d9a5e9c471828d1b1602d4a10816106e23af48fe94c10db243f47598dcb040251b46fc91e4a84323ccbd2978311e65e9433e886111e2194c3ce86cd11c23184bd38af3284251dc5358f552b9e4f245408f5921f648e4aee923b2ad24044474952b21ca3394bec88e326f62e048978b07258e4bd46338d05016a23bc66a8ea11b8a4704aca97d12162492cb8d925324ae504c80495011fb633f4af98f3718e631e2bfdc8f311e23864bd288e9093e22fcbfd9464a0335e9426793acaf4f5e9cbd288f121ca4064479870711de4aec476820305de1e74bb5959106de0ce4ab682291e82514c04391a927423de2bfccf2b1d654066bd38e5b11e5496692c90089d4b3a949c88fdb2a02406480451638a4a458a864d0c92ff1598666a8c792eae53a4b3095f319b2496c7649413190e3d6c3b495012afa3f72a00d50120116026a0998089c07493463c94c52eae3dd692b94e91ee95e9e47988f521ca5e94bd38e03109219d44308837293e5002bd3d7a511de0a3417190e507b25e9c47682031c9e4fac9fa9792a17b1dd485e579391da218433e979327b6514a9fad493059a3ea49fa8f0b1b9e539a8cdccd92cc154669249343298a5462c04d8091eb548de63392369da73f74a8058099fb6540281fd13d202e4d0c81f566199aa3a949c88fdb2a023d6c80cd0192203339492d4e139d923f6c66c9390a04f336475255699846490cab4950ea46f493463c94c5246e40fe92b94e9244a57cc8048cfd24b33f6ca135355a6aa33baa3ad47524b13a96a3a8ceeaeaf31fc648524d98fa493291bcc7d19213d767ae9236a4733d7491c52259a5e4892a13cd2f284d504e6989224aa0334c4a135727ae4e237ac0cd81911bd52eea5d9500abab57547585129a25223d2834d06911e95a36b4688ea9e933d24475509ba13623b2727ce4f11dd3d2e7a59412aa57181ca955591861a5642c18d83111d936166c29756a4233d64908536989864da2717ce2f11cd60a6c1488f4adab5b5447553e1a7c24b1a7accf551eb15e9647897a511ea3a94479963d20f223bc386903f0f92409c72d866d11c6384c880503f9d4a4ab481f502791da3fd4813503faf4a23d447888f32c7a318453590790f9240fc87288ef2cc2584472d8af31eaa48acae78b8111663a9459f98092ea25a54ab18ed323363034a87901119ca4dec7f98d2f192e335458392232f6a305ca3f95a72c26058475e90ed264629fc9258c73298a3aa4adc8c6726924524b06519b91de0b8c110804d06fa080c8cd824f1ece4a72b30cea51e92238a81fd22b11e25e9447a88f320f21c343e4903f1fe658f447790e511663a946978c231c321ea4430865320d23b1c6729661160e48bc5878e152b9e5044c0888e315e64dec8b292232cea56a4aa493251c2620dc7478ebd254a3b0486058119e923a92860cc61192e4c8c8604ea5af4a23d447888e1016a23ccb1e88b30f9241e4477956305c63a9417e90ed302221844154ea5af4a23c447a88f30f9241e4b1e88ef05c63fcc459956321ca31845408ea51eba4edc47081e1016a34bc64b8c231da221843298b572dca4594aa488372a02384c8fe9063109231cc99297d915e63af459f86d10db24a947a5922d1692520487e982f24722d7c6f78ce52ca15b965ab8c2311ea1f2483c870d2c7a23bc1718ff31166558cbe0960718c23a949e48d2f192e33544718af11cb63d2c4768c0f305e5b947fa8203286651e48138dc7246a2cfcb3d92031692439c1978b5f1ba24fd49108df301ae5aec9c68b0714d637bc6728f4525a6543c9638f0d2f9d5406a809403214e5d7aac9d59311c559469919650a76f5e9447a88f111d222dc9db8605093e478447996070f9240fc99e85812b6d4ede47897a511d24edc47782e311ea22dc47080b511e61f2483c95631da20bf487698111c0d3b46bd288f111ea1f2445b95632c0e223c44893b711de0b8c8728ed12fd643347f5866d2c26418c99257eb91ea1f2483c870d116e558c47797eb11da383c10195071b8e409c9018339065e0d8ca3e95652f995e96bd294a322b6442c47983fd25ce2574a6e88ed05ce088487b804d06fa4294b5f50f79e92238aa6ed7a52946456c88588f307fa4b9c47893b129ba238c99c91138cda1ea443086531bb6133422891130d9d5e96479910b2f4a238c87b971511da439488588f32f4a)) (q (ReplayFast.packedGroup 6 0x378647a87070f92378292cd22524b16026a7495f32497492c76494c519b2496c6758cff3011393666a9519268642c4a74974b1b1a466ca5996851c9943268648f54a98734147ed4e4dabda3934764523fa47e60dc87c94c29c6338c493d519b99aa466abd3d7a711e25e94379914d2f060ff4a4397a511e25e9cad79783290e5e9c47996152d4a5e94a4397a711e25c1c8425615ac2a55dc47855afae0e23b28a6d14d11e55a96a4397a511e223ccb5297830cfa5e9cad793b10f42133c3798f2f1c32218481d93bb089e53343bc877f1dce180c7559291205d3a9666a8ea4a90f5e0ca4388f12f4e23ccb1e90e530525e9473083fd11c202d40f0830d0de61e7433e865310c252eca6088e1016a5e9433e948703c223cc478865310c252ec3ce8e612f065e9c37988bf2ad63cac86e88f311e222fc47080b52f4a19f4a4381e10ca62184a5d8e612f065e9c37995af2992544c797926320c223b47d3836f05ce48ca86ec8e302c20dc489390dd2fb23accc058ec50c965fe2c05d80b1d6a3b1c93154c1a982238405a867d03c2194c43094bb0f3a1bccad795132fb24a4c43092630f9a510a949c8ed06de4a4c11482e725de4204c18980f21d5530647194c1224e5c7ca898f2f2fb240b48308fa70efa498c7638f1ea5df0784761814325de51a480a90c522e642ac9548ddf03f25a8aa43c8f311e223a445f97a72f4a521c32988611bfa5e0c47897a511e6398418694d111c619f489395131e5e38fc830879d06e2058486e88e1016a23a445f97a70de65294ab8946527164b8c7e581ff1dea45c26fec8ed2f5237f493154d191e623c447488bf2f065e94bd386f32b5e5344a898f2f0f3a38fc7179570af075e9cbd288f12f065c1c47684cf05ce4eb4a85837d009a587c4798e612c7a3c3cafd96cf214a37c496b92e71ec209cc99c903904e23abc954934129fa050c7a491972542074c77393e51dea536c8b781cb30013d267a49782a52358b49488900aa17238cbd29783099e542a9d6d7a52f06133c9d688e8af075e0c4709347021a5e9405a933105fa5d8c77a94c72d2636fc73488e3280a0b9c47690e911e539a62f68e68af072384bd288f1016a4d1c086978301223a4c8308f2f11e55e0ebc188e12f4a19f447897a70de61e7405a9347021a364447488f31e5e194c430928b2a2622fc83097d924c651ac8c588ed1dea5c148595783af4a238c47997832b214d1ebd297a711e24d1c379914d11e54d1e9a388f12f4a5e9ca2c88f3280e238405a920d305a4ce44308db10cea5274931540791c21bcc797867d2516418405a951324c63e9e476804d06fa194c3ce95fb11c23e9cb4f904d2c3e0b9ca0392a922d20b1ca1197af26a54d1e470945911e64d1cbd290e911da595c1be804d0442555c759813d24421dd485e97eca443516447988e1268e43a447690e52cae0df411095571d660b9c026916904e609c4910928511d23c0409e88e105fa4ce405a96cf00c63c44bf281112c660fe4b7d8f1927b650aa780d7a72f4a23c4a438f0120765754ab2882d1eda39a29edc86127b543a647888e9117e5e9cbd286751e16211441d90e90f321e7c3b793452eea5f9cbfe962d21b224047e58ecd2abe1fcc3fa882aa1d35e94bd388f111d2521c37990e909a65564b61534791e223a445f97a52f4e1bcc797879d0cfa194c430928b20c2544cab597d924c623b4a11918b91e25e94bd3926311da01341be86f311d222fc3ce86532ad602d417392d723160b149428da52b9a4d1ca37921f1dcd498ebd492629e03134cbba4e699dea4542a68c6870d0a521ca685459af4a23cc471978328b148cebd288f10f3a238c2f697a70de63cac9a9923328463b0c2958e691d6607fc78055918bda4702bd3d7a511e25e9cac897caaf3f319c701ce0319ea33dc1a4979eaf975e9cbd288f325b25f2abd3c8f32f4e238cbd288f128ee3fe48938e609ff351dc47888f32f4e238c99c8ff911de584480c8eb922254066bd297a711c623bca3b961111e63fe44788e6120320f64146933905c657ec75781fb23b63ed4478943722253fe680c97a711c64394a3b88f32f4a23c44708ff906e24f04a8b8ebd1b26398275ed4772f4e238c7fc816121ca3af480c8fe711c24f041c4837103c2018c47988ef2f4a23c490493791d6605140e981d521fa5a0489a827904f607ec73083d91ed20fdc8f28e0b234d3fe6bd388e311de439447997a511e239841ec8ff9051a40027fcd01911de5e9447990e52f4e238ca3b96110cea3fe2a8bc8e103c2018ca8b579fa49a531463c975729d257cc92d8e03282633dc804881b2a025e7c7094ff991c2078403182fd016a3fe44308f1511c60574785882b209e1f246de4f159e2a608280cc8e920324f2cbd388e32f4a51dc4798dc311d223c4383912728694f2ebd297a711c623cc47794772c2223a46e188f10e0e4f2c44788910cea1f2497094352cce3b9cbf386071fca3e347d04d9391de0f644718d9320025ce47b44dc391ea5e9c4719477224e5e947b090e52f4e238c47788f507b20a3480088f311c251dc17e80b51b860b8cbd296110cea5d4c87297a711c623bc47a83d9051a4004b6788e1016a0b8cbd294772c2219d4479815d1e16413c6de8ef503ca5dd48a8936d2eba04f48cc8fe3259a3612ba9d753293e45147598f7d008e) (q (ReplayFast.packedGroup 6 0x3fcc8a955a79b6e23c4bcd88e6aae729a446f95732dfd36d6bac937eaddf58ecb77519191be23bc8c8848b0f1e593ab04c8df1c4a38b4b045333a0e24cca8f5cc0d14d248acae7923914fe47ac6da90fb247a403ca878b5719aa33944769759182e569ca5396612a323ceca3f96f918c24bcc5794f5791be12fc47082fd1dca23bc3c78f57241a078403196352ba63c4414b8f872aea41f4a72504991da237c471843b0bde1e3c8d690491f7d5d3e430979d0ca61b226dbc8ed11be36dc4758e1711be5d3c93a88eb11da239c47288f127c636dc471843b0bde23cc83d95a52cce52f41fe92f311de0a3490c88e91cae50e496e8eb908fa1c34801913f2c0a47244708f95274a1e2cbca902b1f364d7c11d928d0f4e47fc42e90e32c6249dca3352dda5ba3ac272bce57103a208c9af5219a60e486475893d92aa9475647188df11da4a5c9fd87d5267d36deba788f111e622cca4088df11ce23acba788e511e6599c6db88f1116649d4329907b23aa17bc47697c311e639e447657c3861a0dc4430866d1fb24d7cb6d87a70f361b5c36c86d51f2a395c47091911d825f0ca4b8e5f1ca23974288941707b240f48a093cd2d6a5ee476f929b00ae36bc8c051d591ca239c475974f11da49d4ad2c8f111e622cc33688f111be17bc479907b2cce194cad288610f9247528c8c8ef0f1e4642a40c8f30f923e3aba7d74f07fa34145c088f111d623b493a90f91846239c6068a692456237c4728b072192573c91c8f5324863d8464b94811c4e38ac7618e1726f65c0c6309011295a23cc672907b0ca6423c43096db19aa3ffc4708a8115e6488cb3a90fb2d2a4c8471894c524ae504c80495011fb633f4af994e926de319ca1f976726925b64991570391be23b447388eb2e9e0ff4472915f24ea19b447885ef0f1e23cc83d865325162184bd497031fb24d7c7bb9419209252543d3879b0daa44c48e1868d0e7639fcb169748a903237c47688e724ea23ac478974f07fa23947b08c97184643e45c08c0d14d248ac58390c92b9e48e47a992430cda3414a4088df11da239c475974f07fa23948af88f124ea47d2a40cc61202223cc83d8653211e2184b6d935f1ffe2a0436b86d111c62bcc85d948126f63d64bb3921121f650fc6f78c7327c147d633688f320f64a2c43097a92e064d7ca0c92011f2946f6336928b300d457e2f784c32f124bdc86b4fd78f8a20b28b5c8df235a45aaafcc8ef1f061e3c24592fd1d6a0a6c81695f8ae9f23b433688df11ce2394475907b11e623b493a88f12e9e3f5c98a88e711ca23ac476927511e2457cba753158ca623bc8d688df0f1e122c2f788611d8e5ea49af8fd91eee5c0ca0c9049262a1a3439d91bca1073b1cc03515f91e6194c46f907b1fae23bc8d6878f061a17bc430915f215a5f5c9af8fd911c223a436986d51f2a1e9c84188df091647d48f3947d205a58b49028299052e14448e396e0ae9f31cc93a88ed0cda341447888df11ce23ac87c8c23181a29a491588e5160e4324ae7923911e6194c430928b211e3ffc4718af326f6488cb3a90fb247a490c83d90ad2f125d3c9af8fd91502325c36b86d1290257dc46f85ef09161e3cb818f7729b2525434686950e7620c470491bcabef23bc63095f7051a404496c97af1f1e42ecaf1913d24223b049248b811bde56d293ac8ed24ea239c47591ad11be17bc3c7925911da239c475927511e63a9489388e4a4b3238c21d90491f7f23b4471843b27f621247df8eb0af3f4fecb814ea591be17bc8d690d109824702868c8612d8549d693a823511de0ff4473981b11bd569633695a4a4eb49d447553a9a75242eaae1c8e327f62124ae14f7591be17bc8e0966711e5380e6398cd5181a23b4a6293231c065b6463391491e7549d647988e711be17bc47691c1098613046ed57578cda23b2bd2cc0d11da29a446f8e0318ce3cecbd29440a2d719b4b22916a9bdb49f46f6536fa6de5d5a718cc732499567683e959cad0b23bc3ab96849e6f3cdc7189274ad0b121c84355b5ab6a5a129c8c847213d4a3e424928e9eff3dfca6757818e1a454a88ec60122393c8e791978129314fce4759411282a4fca7e8c8df11c617d47e854b199aa4934a628ce52962319c9a18c7927214c8e63988f119aa4c8c7ba535999aa4934a628ce526b15a1660b8c2b19ca33549f09685298a3634a5790d11d4947164718e5b11d94d6663393589f7f23b43398fbea82317d48e0567b99ea33dc84b967b068a0464a0857a5a6925e94b6c8f75a68659ec7ba56df85fa5b7a916d22d2471410654b8a952176145c8204f3f983223d466a8c611e7e4714b06979ea7c333944798cd527c25e7a9c8d4e91d9257cc66c925b27224962752ccd527c2305c9a18c2b29d23a94af98cd924b63b24a098c792012319ca8096851fb63634b9954b199ca23cc66a8c85190e52c488187692afa318491b535998f24d64b8d9808acc3339466a9837249a5464a62935999ca23cc64294b122064d64b305411823623fa8f5ca6923d6237a9aaccd926aa5044925941319ce3d6c8298ed2a47f335492494c5181a308cada8c17287e30ac91f95191c9a4bac858514d99b253a47524f0d9e1a319abd2d6d923ee4342a08d47524b6414c6734e319c62434278bc2291e2d410628c90409e6b3cd4a0853338f524cca93dd3fb1fe1) (ReplayFast.packedGroup 6 0x518447588f11ffa237c47694f307fa239c8d688f32f52434470f96c8a9e723c4476946111e65ea447588e72c7a3ff46db94f3034e237c0d293610bde122c4728f5711be23b447588f11ffa23948938d0514d248ac58390c926f6518447388f32c7a39045c091030bde1e3c9f68f6120e212fc7b896d522aa5c9c64b91311dd613cc63991ea9eaf23847ab936111be580cb77952e9eaf58ec26294191d8e3d5ab1dcdb7034e237c47385ef091623b4b1d964f2b3a4aa2b27c8e711be122c476878f0bde593c18a8297205a4e9cb0495f8a9e7237c47588e711d223b447894612c8a46b4479980720765bf2720c8ed11ce46b446f85ef09161e3c31e8e41114653ca7fed46111e223d437b88e711d6237c2f78ffd282a44eaa30d46111ce23b446f88eb1e16237c6db88e511d6239c7f88ddb14d248ac58390c92b9e48e46068b811ea623b4a3088f11a0a3184477937b257a23cc6729121051a0efc1dc8b3f2ea22d24b4a950f20224c1c540941b16ae2d7cab9914718e65d5c57992232966380caf08f612bda325c79f4e039b6e3184a308ff111ca23ac47388f111da376c95e88f322420efc5c08a6924562c1c86495cf167e5d44b4a9239181a3d4ca87901111de0a349838b4915024deca0d8b5716be55cca3f8e31228e0ee4639975715e6305c6728d051c06237c7b088e69c07325c79f8e0326924522785c8e327f6212482394190ce63c2c479575791e623b442497571e15451e4769461211e23caa0dc8e511d636dc46f88e7257a376c031930705fa17bca0d9146a60f237c47385ef2ce1448647a87c910c2448295ec8df11d6239c2f7967111c146860f091a12579376e47588df11da51844738ddb11ca4dec6308a6924562c1c86495cf247230347f88db711d62e047a994452d2a543c80888df11da518447388f111d24c1c1df8f7115022384add8c9716aa34144798ce518e65044a30908f11d9504666a941115e6601460b947f1c625e926edc8e327f62124b6486731e1623caa08c8e711be23b48af94110982376abd2d4c52f493fc647788e71b6e237c7f89133034e06949b0981aa267518446f913311da239c47588e327f623bc7f8828d11d2396c47082fd2a323b9426098232832384474395c2aa33237c899904711c5396e4738f7111bd44ce7f888df11d6239c2f788ef1b6e44cc0d381a526c2580c8e0513391be23b4475946111ce2394478913305fa018c534922b160e4324ae79239181a2e047a9937b11de3fc41468e5b192e34146308db711d22d54a2291071ee25fd4540950f202223cca8c8f751dca580cc1196670cda369411b823127525c8459f8c1728fe52ccaf6960d18e64d627bac8eb1fe244cc479946111be239c47295191eea33546728c6114d248ac58390c92b9e48e46068b811ea65114bfa950f202223a47b88a8116aa23c49bd8e5b192e34148238af3300a305ca3f8e31298a31ccbd24f759eea239aa8cc8f328c2423c476568d91ce237c7b88a8114d25a347af93a915e62a5c26b9104a267238447392ad11bd3fc646f88ed11ce23bca3088eb11ca23c498388e911ea23c4479907b20f25e247f8981b255a3aec8994e5b91be3d8447355bb91be3d844735355a6aa466a9d4ca6911be488c7af93a915e5518646f88eb28c223bc1fe93b911be56ec4735461a8c223d447388ed1cb65462a30c8df11ce23ac47888e928c2237c47588e711d2563c4708f2327e55186471946128b6130482b88f2a97f5ab492d94bf1fb7504c7ed9400a97f52fc67e4ef9a6f63be29f1c8e327c64142783cf0711e54146828933e9e0f21847834db791da36dc8c3961311e54c1e47288f50bde4c1caac9120a60f50543eb87d5260e3ac4bc492f70bcd4f8e47185271f71461e47588f11b6e461c46f88f527c623b28c3c8ed230e43e46118a692456239458390c92b9e48e4606959311d6582c5c08f53248636dcad388e711e23cd46d48c6120224dec46f84c1098623cc82b8af3244659d487d9695264223d47cb91290a76452c4478891294e12fc5408c9720463c7474f886920965d9ca1f8c7329613cd6476918721f2308c534922b11ca2c1c86495cf24723034ac988eb2c162e047a9924311be130c260937b2b4e23c46db88f5192e3cd4b4a95cb277a23cc83f97bd18c23fcc990944319ca335447690f9184629a491590c92b9e48e46068f5324863cd4b4a95cb277a239c47588f111be130c6db88f5098241fc63093211c625314bde8ff31f2e41a44748b57097e2a049a58fc9287e4b6c54b8a9523ee144c639903e9f9341fc47a97bd1fe6318463994b0a8872bcc9119759287e31cca58560b91ce23ac46f85ef23813d2e53488df1e9659d454090712c15529e47a9415294d564e47188e711be23ac6db88f12b2617bca218fc8ab27411c46f544391da238c21d88f50bde505433688492886564c8a5909b10b6219473e90deadb723c4479907b0ca62184b6d5187a30e3cec6db88eb11ce237c93d8f2327e549ee4768db711ce237c79d88e311e2516c93d4f2391ca23d447880630712505479153f391be17bc8e0527b91c623d493d93f2a30f237c47588e71e76563c4704f3b9e7623a46db88f511da396e472806303c20e244788e5b11c6461c4798d971dbe1f24329886123a1396e72d88f29e77239ca8cc8df255a2382a53c8f5116e)))) (q (q (ReplayFast.packedGroup 6 0x3f14672907b1f1e42b47ec88bf11c22a0439c8b5718e6321c91f531591d6239c47997511d8e5184476866d11e2237c2f788ef262a5ea497b94191dd5599e47288df11da239ca3088eb11e240d4ba8981911e6599c336830d23b241ec98a5667acce17bc89d581991e25d44479948191ea22cca40575191e623c446f88e711d617bc476975111de1e3c24591ad3032239cba888eb11de41248c888f511da23c446f88e72ea20c346db903511d6518447792e507fa1e3c47288f32db621840b0837111c241ec336836d2c76548482d935f2cb63b9436b86d1250a574c97858198cda5ea494590d11eee6064a0c920125f95d466db9035232223d44a288f311da0a34ba888e32ee2464447a828d1b6e40d44a283fd1f855dc63368849251e5dc47e2575191da518487c8c2314d248ac4728b072192573c91c8c0d23222e047a99243167e5d44bfa95cb277a2d2447988f111d6239c46f937b238a3414847866d10c233549998a8120f63cbcbc4935f192e1b4485d8f5f2dfe305ca1f98371c6253148fa8fff18c22bcc63391492299471681a919111ea0a341fe8db7128a3f0a8c8c8f311e2237c47388eb0bde23b4459919111e623ac8e2966711be239c2f791c0a32323bc8c891ad0982599c7cb932aa38b23cc8e288ed0cda237c47588e711ca23b4a3085ef11e240d4479961311665874a1891a120f60dc4472816110c21f247fb942f06b60d8c9af97c11dbe5ad47ca92d521c15876479886111ca23b4a3088df11e223acb0e88e720f6524c47986530bde3f649af87a71f2a12147cf8ff72f12398cb4b561d91be23ac47388e520f6237c476946111e223ac479865311ce17bcb0e88611fb24e0c772866d1cae20da81ac8ed11e2237c473903511d623a447791ad11e62184beb503591d223c4475946111ce23b446f90350cda23948af910711e6194c45f886125c63b5c76392f71d61441e476946121f2308c47388eb220e237c6db88e92dba39c49218c0d14d248ac4728b0721923b6cae593bd11e240d48af8f61192e3dc454083bf0cda34145aa8f5d0c02181c97b979727c633549fd937b11e6194c43091bd0d923ffc63086d115e6601499090bb287e38c4a208c6722d54fee476866d11c64fec4248fff252e4cfc3268e8b1d0e55fca718f950d621e5477d88ad230545aea62914dab124dbc6f6914ca7c7237c4738db711d25b74475910711ca3d7497b88ed28c243e46118e7124863034534922b160e432476d95cb277a23c481a8f61192e3dc454083a9077e19b4682828d16aa17bc9f1908f108245ac9bd8ce71fae3184828932115e66014718943f18ce4dbca748edd297e37b4ac49441152e2a5485d85130da24f0c9af4f5d91ce23ac46f85ef22a1441ea3088ed206a19b468288df11d65b7414688e711d2441c534922b16aa3d744788c0d11ca2c1c86495cf288a3b6c91e950f2e9e238c5788dfb1fa2412470b88492446335464b8c612efe0f6499093bf23aa41d4716930b1e964bdc4798b81225e50fc712507587b223b421d90f9181a308cae593bd1f2a41d488893a51b8e560caad8fb718e6305ca1f9660a3ab4754473574f91ce23a4472946111da40d433688f111d6237cba792f72f12476c4798653117e218476b8ec71d61476e475903511da237c47388e528c223c46828a69245623a48838b0721923b6c6068b551eba573ca22923d2a1e476cad2974f25ee5e243028a8119aa4dec87c8c232b964ef43368ed5192e23cc45f886126be1b5c36890a91f2a44f485d84971ebe5c2c7db9807182e50fc630983718ce38c49b794c529d2466c7648c7318f13ac69af8fd9093a1cfc758903b1d0a514276ad46111e23cbc479574f91e62394476866d20f65d3aad2d6dd11ca23b4a3088e7206a56944755441970251028edc8ed206a423c47957978cda1b5442d935ea78723b4420866d1f2a4f0cabf93a50f2a1e2c942979723b63ed476a523f96be48fa81ad6dd07fa23b433690349c4b2cfc47488f1117e518432988ed21f23034473910714d248ac5aa8f5d2192573ca22923d1db6543c61195cb277a237c47585ef1c4a38b4838930b221e44f485d8a810c02181ca2b94092bda3e6c36495890f362174634962d18c2494a81ac8ed11be40d4471843b11ca23cc98d88eb11ce41ecb6e830d07b223a447888bf28c2194c14688611f72385cba790ad26be3f64a3e8f951dea238485490a71d82121424b91e91dbe57441ae83551fc60cc4100836b1bc5574646f88e711d617bc47695d11f7940d647288f32636237c47588e720f65b74478946111da2184336903526be2384bce8ef511d242a4472907b117e5e24b8e8371061a23a445f86530bde3b0424b91e92e163b7ca2797b91e0e1f2ca0c91c0ae3b3e547c7971d1dad502659f946111da1b5436886d30dae43e460688e711d2441c534922b16aa3d7486495cf288a48f476d950f1846572c9de88f111be23ac2f78f95227a42ec8878f5f28ae58b4af68c612b12319c929531b91be23ac473907b28c223c446f88eb11da23a4430866d26364d7c29c94091f295b76476946111ce23a447888eb11be23cc47288f5116e19b4b6e960710c2223ca4c92f7223a4d7a929d36f29d238c4929927d1bda4d5277cc8e5160e3be27fed13726fa43faa27c8e50336513aa30d46111ce3ff482488ea9ffb) (q (ReplayFast.packedGroup 6 0x512a77ec8e315e25e7c77e8f55181e3354583982f2f1e488cb4a8ffd2a1e51fcb129343298a53a4a3a9413201254049268ce52be5554ec16806311be0bf44778db70442401c47588f30f9a387c24588f10bde0df4b4f886129ee4344a6788332e5a07e48798eb3027a554c84387e72c46453c9898e63239d442646f92032ce20bf44778db7044223acbd88ee5200e12fc54096c911e63b1c75d8e1f22122d5c47488f12c7a440c62f8b81192e29a491595d318e6239492388e315e25e7c7aa8c0f160e60bcbc792232d2a3ff4a87947f2c4a4d0ca74920b1dfa48b487f906e9dfb238c477848b11463bf4aa68e431f095ec6bd888dead9323cc47596c90f963884b2056c9ad92237a916c8f111de440c62f8a69245648b47a990c9305e5a54a879625192e3354a6292231b6e44245ab88f32c7a3ff4a3f934329d23394964522d967e48b2b38c8eb11be17bcb3888e0a4072d5c47888eb11e623bcb1e910318be2e0464b88df0bde29a49158c2310c2480c4728b07219248bcc179695247644dc26191ad1c321a046078a8121ae5a2497b8cd526d2238c579937b24465d64963937f1c664ae4a62971b29d2409c7648c7318f144de89b8cd5192e317c47888ef22062c1c9178a6924564324c178b812d2a48ec90188e511d6237cb2984bf1502308c4798e4510c21be486d96c3181e572cb1e8f771d8e0fe41f9948d232638cca628b5711d231cc9a194e9204e3b2463c94af19ca57cc8809413201254049268cf5212e42c4b948d8d2c2d523646f84bf1502325c4718af326f631cca4650dba26e335447588df2ca612fc5408ee511e623c44778e451eee3b1c37c903b0df62c1c9178a6924564324c178b812d2a48ec47292030ca62184611963d2206122c62f8c970bde36dc86d8c73214e589478294c526f6361c579928f2722303c672907b2b961b14a2f91932c9257f47ad88b91cea20cca9e8e990ac64aac75a4d8799aa48bc534922b219260bcb4a923b2c4a5314479886118462d5c46f92232eb24b1c9a194e91b0e3b2463c92b91e1a4dfcb7c8c0f152e2a548fb908ca26f23ac47888ef1c8a3ddcb2588deaca75ec446f4f5b94d243249a18f5a9c8b2e04534922b160e4324c179695240623944798c2311e223ac477963d2206317c64b88df1c8a12fc2608a812076594c66a913711de3914b298cd511d623cc46f84c120764344a8e8c7311d623cc430883325163b1c5c08a6924562c1c864982f2d2a308c60795cb11ca480c9bd88df097e2a04917923b11d207845ab88f111de58f48818c5f192e17bcb1294c5291a2bcc2af95051dbe464c9a194e9204e3b2463c94af1f06447c47488f31b6e30e49fb86ad2f5a481c7d5511fa23e4dfc96d96d92d663eeaa8ec8eb11e6237c260903b2c8144de4718af12f3e59049118c0f1d8e3ff4963937f18e648bc534922b219260bcb4a923b1c6653146db948d268644dca7493f72a3952be5ab88e914d2237ca5791f72c2d464e534922b219260bcb4a8b5711d236dc96391932b664b6aa46d22f14d248ac864982f2d2a48ecb1294c51846303cae58b5711d2488cbac948d26fe4dd2b29c8eb11be594c4784e4591d6237c2f791c0a6eb4ae49ba4f0591de23c447988df11c62bc4bcf8f04abfb57f47224f05981e33549178a6924564324c179695247623c4477910318be5894a629223184623ccb1e8db71ffa3c14a3f937f226e4df49a193f72d413d6ea748cd511e629a446f8d872be63b248808c7928263d6ca80924d19ee42c4820974b1b1a3d7c6da520391be5e144705491a92619b4a9c949124065f228dcd53d23721da4c1356ad99ca5ab492d92252012509c92694a129853ff65ab88e914d2432446f97591ffa4b6ab0bd11f25b64dfa6dacdb5223d4b264798a6919aa361caf98ec9220231e4a09911f1eb64b24a8096f92c2e493295ccdb714d23c3495c911ea0df29a49118c9711be51fc9a194e91b0e3b2463c911f25925be4b6c91f72d6657b459f94b29e0b303c66a8a692456573c91c982f2d2a48ecb1294c518462d5c6db92232eb23bfc782937f268653a48378d869dfb14bc77e56a1a9d2447cb50551daa3a409a9bad34318f253a47649027a04e4404a09937520115a8663c8ec91b0d3c366118f0c9b0f33546c34e8d8c923a326c3d0272202504c7ad9375aa02530c67293749d2b31cc74a4d839b06361cb5050c9a456432447254c399fe530a926ccfd2985504e6829412a44b34149124e959d2a4932bc0d78111e948ee91d9568a1ff44dc87f5653891617bcb298ee2a0df3b2463c8c6720de5baa6dbca692456237c4768c0d1b6e239ca308c2321f223ac47897511c4e38aca069035170223cc80b9481077e0ff459f8d05211e48b44308e171ec233544728b07300a3d4c7ff8c9722be432460b943f24862bcc76d8c2b2b9636849de8ce51c62531492b8fdb19fa57cca74936f18ce31a46309589210657b45ab8ef8a90323c447994812ea1601659f88e514d248ac58390c91692237c475975111da385c9bd866d17025034c0296ff1f76411cb4684d9220940d646f88ed1b6e239ca3088eb11e240d4c0c96671ec2325c479908f10c2341432990f918462e046068a6924562cfc9168f5324862514ba8940d1c4e239458390c91db62d24ae593bd262a23ccb3388ed0cda552298ad315051a) (ReplayFast.packedGroup 5 0x3762b1ec8eb11be58f495688e0ac7b58f447a88df0bde23cc47888b31b6e1f246f095632c6e5b7ab1ec8f511e623c4b1e88ee9c8f23d447888f30f924ecaa98c8e711d654c446f84c50bde4702a98c8f111be23ac2f788f31b6e54c447a963d0f9222cc4778e472c6e48acb6f92ad11c148ae534922b29222bc47aa95cf2472237c475953111ea23cc47887c911665e04ae18c0f11c636dcb1e88ef05c25e6cab08e470406468c2f796371f520b5c63990a7229650cc7da8dc718c2335464b8c2310c2194c7fa97cd2a7245b4a6485251bea23a45ab982f11ca2c1c9c696bb24463bfc8078b3f23c648ecae594b32e324dfca3f8e95298a401425f88e115022e04af68f39257237b493e936f1e6e5ab2802c8df0bde36dc2f3900525ee39747365491aa6223d447888f32c7a23bc6db87c91166391c170979b2ac2080c6e391a306fa1f24a489548aa6323cc47888df2a6223acb61865310c2130c260903b117e580433d882aad87237c47585ef238154c647588f311be54c426184c110c25b0c475920311be54c425f88e11b6e3b94b8b84c111e6130c81d88612f0a3fd4478865311ca23a40f083d904060a3417085ef223636dc46f88eb2a625e1490184bf11c23b94b8b88e51b6e23ac46f84bf11c25a7c26088f3098640ec4308ff511e2194c1ec820311d20a3417085ef22a23ea484f882b25ee5dec8b69065214e3b1c9ab86c521661ba46c881431d6a1214a2983b507723dfaa29d4530fd21f948a7511b91c6446cb20926d2722541429291511f523b1c97b977b22da538485391dd26ae1b147248e7d0dc642cc75a8eab2ada46e41da83b9212154c647588df0bde4702bc2c8e924060a344798db710c25e14a9894932e6a0f64a73882aaf0b2384bc288dea40723ac46f9203098617bc8e0520391e6218447588f12406237c4779645207620acb7e9064a40723ac46f85ef2406130c8e05203a40623a447888eb11e623bcb1e910318be2e0464b88df0bde29a4915967105fa5b2470f97b1097e3b94540910912ba0fe41f991511dea23949a7933118e659ec80389992aa6238c578979f1eaa303c583982f2f1e488cb4a8ffd2a1e51fcb12934329d2482ca3a964b11dd51d666a947528264024a80924d19ca57ca803d10907f259c41f988eb2f623b9490188df0bde12fcb6482fd192e2e046db822122a23bd4472934f266259ec63988ef200e2a044798ec70f9a387c478963d2206317c534922b1dfa23a4c16806312ba23ac46f82fd11de36dc1109007091617bc479837d2d3e2184a7b90d1299e20ccb968d8303f259b4a9190f32c464c4c75993373066050c0e6956d0752))) (q (ReplayFast.packedGroup 3 0x5b84471953b22c53c5e46f91c111c212fc4754dd99b6e3764a9888f311e23c5c47a88b311be4704772822911d613042618f9727663dac8ab91532ac6526c85388e520f6456443088f2a2b336dc8ac820305c2371ca98836f045223c4479963d0ca63f64362906d2bca0d841ab918d21013dae8e08f1711e636dc9c995311dca23c47b5829120f1456647988f11e2e23d445991c11dca4e4ca988db722b250c4a934dd991be470447084bf11d53c5e8e08ee5272654c46db83fd1e2d470647588df0bde47029c9d39311bd58f647595312c7a0ff46db88e51bb223946db95312c7a237c1fe93b9257e58ba6ecc8ef061a) (q (ReplayFast.packedGroup 2 0x13042618229207641ec2f78dd911de122c77288f10ca61b0c41190652dfa3b1c4748ebb2c9240b474695fd29e23ad4471968502c24be29c9d531061a4e4c6db8f171bb223bc46f91c11dca08a447888f32e9a0b4cadf829705325eec94282412b9a5cecb704ebb9d76237c2f78f172a6236dc14b8299209a) (ReplayFast.packedGroup 1 0x239c4728e472f4e23aa723ce471bb223bc478953111e60ff447a88b329f5391e6ec88ef1c8e23944759393214e23ccb1e9531061a36dc43088df2382)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000008000000444000000000000000060084000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000008000000444000000000000000060084000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000008000000444000000000000000060084000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 91, 101, 102, 170, 174, 178, 207, 235, 250] 0x400080000008000000444000000000000000060084000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
