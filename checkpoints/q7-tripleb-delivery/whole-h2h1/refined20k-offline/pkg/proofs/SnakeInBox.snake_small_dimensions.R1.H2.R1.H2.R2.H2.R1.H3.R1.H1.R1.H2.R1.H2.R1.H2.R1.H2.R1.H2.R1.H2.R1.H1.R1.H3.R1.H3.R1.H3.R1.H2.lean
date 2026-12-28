import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x102159) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c436831) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x87)) (.fork (leaf 0x16e2bc53827) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x118a2f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2744681d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3b85f) (leaf 0x106605262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e29c4782f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xca18c22825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1942a835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19231c62889)) (.fork (leaf 0xf61ac2582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744c821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10e195) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de33c4784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x114a27)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b859) (leaf 0x130830))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1941a825)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15a29451825) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4780f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e2dc53837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722d454839)) (.fork (leaf 0x10815f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x13a2644a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3446784f)) (.fork (leaf 0xf61cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x6a054)) (.fork (leaf 0x15229c52889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c632c61883)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca1b432845) (leaf 0x120890))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1101d1)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c62ac51883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc32835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1322240c809)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61b435863) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x10e1b1) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17a2744d895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d636c6584b)) (.fork (leaf 0x1de1bc3582f) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da39471865)) (.fork (leaf 0x12223c46889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb155b2b4)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45b839)) (.fork (leaf 0xc217c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a625449883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61dc39833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5702e)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0xf21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x20220438861) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219422825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4e89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234466891)) (.fork (leaf 0xf21dc39837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c629451883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b45588b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21e434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023c4768d1)) (.fork (leaf 0x14227c4e891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13623c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1422744c895)) (.fork (leaf 0x1622b454831) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10c145) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x17a2ec5989b)) (.fork (leaf 0xd619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x79072)) (.fork (leaf 0x1722a452889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1762744d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b6354698c3)) (.fork (leaf 0x104177) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc35867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1a233c668cb)) (.fork (leaf 0x1722dc59897) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d432835) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d61b43582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19a2744688b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762d4598a3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17a2844e895) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021f43d83d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3346288d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da39452865)) (.fork (leaf 0x16224446889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb355f2bc)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13625449883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61dc3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x4f01e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646b899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x107607262))) (.fork (.fork (leaf 0xd212423809) (leaf 0xea1942a845)) (.fork (leaf 0x1de2fc5788f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xea1b434865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d432835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14e29451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21c434865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3546689d)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4568a9) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d81b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e434859) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x102145) (leaf 0xde19c17827)) (.fork (leaf 0x17e2c45788f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ce38c51863)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842f859) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee39c53867)) (.fork (leaf 0x1aa2744a893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc29833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x72064)) (.fork (leaf 0x1722a453889) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba36c6989b)) (.fork (leaf 0x18628c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xf61cc35863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1d432825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43282d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c61cc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e2344678cd)) (.fork (leaf 0xea1cc2a835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4c821) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x19a2444688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13a26c4681d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b235c69897)) (.fork (leaf 0x102a03) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde19c2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e470881)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ca38c62865)) (.fork (leaf 0x16224447889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb255d2b8)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822e45a899)) (.fork (leaf 0x1be17c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1de3a473867)) (.fork (leaf 0x1a626c49883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc31833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x5d03a)) (.fork (leaf 0x1161a7) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de3ac678af)) (.fork (leaf 0x14227c4d897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b899)) (.fork (leaf 0x14622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb214424809) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1a432825) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e2744d81b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2d459835) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xd619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45582b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f89d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19623c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b448831) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xce18c23827) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3983b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2b452825) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d2394718c5)) (.fork (leaf 0x10d18f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc738e3)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce19431843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1722c454889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b635c698c3)) (.fork (leaf 0x108177) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21bc3582f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd219431845) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d432855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1151c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021fc3d85f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x107147) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x85)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16228448889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb4561234)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc54839)) (.fork (leaf 0xc21742a81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc5382f) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19431825) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233464851)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227448821) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2744680d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762dc59893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16e27c4c897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ca33462845)) (.fork (leaf 0xe21a432829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1161ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc48831) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc5382f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0x10aa13) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c63867)) (.fork (leaf 0x16a2744a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61cc31833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x6b056)) (.fork (leaf 0x1622a453889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e26c4781f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c698cb)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1b432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1762744d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1b43582d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2e45a835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61b43582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee19c23827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ba2744d895) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf61cc3583b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea39471865)) (.fork (leaf 0x14224447889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfe17c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16626c49883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x5b036)) (.fork (leaf 0x1131a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c64859)) (.fork (leaf 0x12622c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1a432845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e234466851)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15629c51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d639c728e3)) (.fork (leaf 0x10e18d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec59893) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d439835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14620c11803)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844f89d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c456891) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1a433827) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac71863)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c32863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61cc31833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22a452889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17627c4d893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635469893)) (.fork (leaf 0x106a0b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7a0d416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x128820))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d639c718c3)) (.fork (leaf 0x13e23c4580f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17e2e45b897) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xea1a432863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c54869)) (.fork (leaf 0x1422644a889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d42a835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762d459893) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105603262))) (.fork (.fork (leaf 0x101147) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2fc578a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3746688d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ca31452865)) (.fork (leaf 0x1a224446889) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11a804)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61dc39853) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x5602c)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646b859)) (.fork (leaf 0x2022043f861) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa212422809) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x17a2ec5683d)) (.fork (leaf 0xda1a432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc39867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xea1541a815)) (.fork (leaf 0x1d62bc5582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16629451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44680d) (leaf 0x13583a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1762dc59833) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc568ab) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10f1c5)) (.fork (leaf 0xf21a432849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e899) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3546685d)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e434839) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x109145) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2fc588af) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d636c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x110a1f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1d239c728e3)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1de33c6584f)) (.fork (leaf 0xe618c29833) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x73066)) (.fork (leaf 0x1622a452889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de39c678af)) (.fork (leaf 0x17e27c4781f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10ea1b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca19422825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae35469853)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1422741081d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1d639471863)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1de39c678c7)) (.fork (leaf 0x1722dc598a7) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0x1ea1d439835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61b43584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1be3646b8c7)) (.fork (leaf 0x104a07) (leaf 0x131832))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e460881)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1d239462865)) (.fork (leaf 0x1a224447889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a62cc49883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de3446788f)) (.fork (leaf 0xee1cc29833) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x6704e)) (.fork (leaf 0x1171a7) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de3ac6786f)) (.fork (leaf 0x17e2844f89b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23646b859)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd219c32863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d436865) (leaf 0x120810))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762744d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xee1cc33837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2b44682d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1662ac51883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 38 (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc32855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12222408809)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15626c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce19c31827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2c45782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc778bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239471865)) (.fork (leaf 0x11518f) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5589b)) (.fork (leaf 0xce19431823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22c454889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc56831) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17627c4d88b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x10a177) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc5388f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3384f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d639c71863)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19431845) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1181c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762d459833) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1141bf)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021fc3d83f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a228448889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb4d62234)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x113e10a8b08889b202c21e444b9092213c59244499606026c18280fc887b24dc4988292887708cc14689e513c6273c58c8b150a5e147a217c42b0a9e1472212c55315b62c2a20acb0b0a9e02ac15544118a9e15443f4440f826204cc14743d792522c3a1eac3d307a20a221decfd11fc10d1e1a38e14876b0d1c70943b3868e38421d3c3471c1d0e961a38e0c85630ac469443a38562349a1d0c2b11a490e761588d2287330ac469041918322346a1cbc1911a310e3e0c88d16871b064468a438b8322344a0c9c19319f90e260c98cfa870f064c67c4385832633da1c1c19319e90e060058cec86ff0ce464a437d8672324a1bdc33919210de619c8c8e86ef0c346394317862e318a1b4c31718c10c7618e8c54867b0c7462942d1988a0cf41688c3686cf0cf46194365960222ea1b1cafd11490d76580870882e72bec0b9404595f601121aac8b5142d0d4e35b86b916490d4658a889d1452280a1a7c89d1452233a1a6c12716090d2e7138e29069322e458943479c12000470543458fe21fcc3fa87f7052625144a48b2486870844584433b950a2a0c584805d161d0c8e04880868623279c4f4828c861f31ac636809f8c3a027c58842e78c622c4a0c9ccf1053233ca0c8cd0f1a22063e0c787010e062c2c0c98b16831f2c240c7819116161c1458b42c799fe2d7c68042c59a5634b40e0c1c1039a2c1c3968b088563347414e8d1e8223337466d8caf16ae32c2083ccc5020e331a005c00b19ae331466382af00160cc419c8cd70222321464a8ca700160ce41868cd70222336465e8cbf195e32c46518c930686320a157cc9916aa326a088ccc7198a31ec5a58c7c80170d140888339192e0cc4644832318f20c5c63482c505620b1c173830f055e002c7ef8fdd17f1002e0058c06855f0abc60a430f861e307a173c2e718590b1e1638c3c85630ac462642c58622316a088c33906620c3418b831d195632b464c8c9b192a32146438c7b18fa31d46318c5502220b441628c35186e30c46128157184504466228c3f1882044419d434586720cc41868cc1198632bc658833f194e3254643834398e631ac5a28c6c867f32c46578c9916a2326a19ec33d18420a54611433d858a309219dc69116090ce6645829b19190cc6186832318ed0c361988339061a0b441628c471892310461a8c37186230940aa8c2286730c7462b4331862e3192191c323063a0c4462c4323862e319a18ecc4f0006314218bcc5d052e317a188c2b1061a312a158c2c7056230ea163c2e7058e30aa173c30f05ce3072187c30f06223f747ed8bf68623002c602430f855e304a186c2b105a230e2158c2c7056230a2163c2e7058e306a173c2e7061a3f6c7ec8bf4861b002c60142e7855e3042168c2b1058a309a158c2c705623062163c2c705a23f647eb8bf285a3002c60042c7855e303a162c2b1182e0b141638fd51fa62fba163c00b17f90b161578c0a85630ac41628fd71faa2fc2162c00b17fd0ac660682af95fe3022005cafb17f500260048b9d00150ab60048b9b00150a9e0048b9900150a8e0048b9700150a860048b8d0015001e0048b83001500160028b35000d0a760028b33000d0a6e0028b31000d000e0028b2f000d00060008b2d00050a660008b2b00050a5e0008b2900050a560008b2700050a4e5808afd16410a3e57f8afb163d0a3657e8b0116390a2657d8aff16350a16554800a84eb2a9c0054271954a002a137c8cd000d09b6465800684d723240034267918e001a132c8c5000d093646180068493230400342339126000a105c88b000507ee443800283f31c8400341f78e3e001a0fac71d000d07ce38d800683df1c5c00341ed8e2a001a0f1c713000d0786369800283bb1b4400141d98d9e000a0ebc6cd00050746365800283771b2400141ab8c86001a0d4c641000d069e31d8006834b18e400341a38c6e001a0d0c60d0005067e3058002833b1804003419b8bfe001a0ccc5fd000d065e2fd8006832b17e400341858bea001a0bdc5f3000d05e62d7800282ef16b4001415d8b56000a0abc5a7000505562d2800282a7001c2d1800482a3001c2d080048277001c2cf80048243001c2ce8004823b001c2cd80048237001c2cc80048233000c2ca8000822f000c2c88000822b000c2c780008227000c2c68000821b000c2c5800081d700242c3800a819f160c00440cd8ace0022065c563001103262b08008818f140400440c5871e0012061c38d000903061c58004817f0e2400240bd870e001205cc385000902ce1c1800481630dfc00240a3869a0022050c3470011022e0d58004810b06a40024083834e0012040c1a5000901fe0d1800480fb0684002407b833e001203bc19d000901d60cd800480e70664002407182aa0002037c153000101b6067800480d70334002406981960012033c0c900090196063800480a70314002404f81860012026c0c10009012605f8004807b02f4002403b80fe000201cc075000900d60398004806701bc002403180da0012017c069000900b60338004805700c40004029805a0002013c02b000100960028029000d008e0028027000d00860028025000d007e0028023000d00760028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x187e30f8c7e8d0b294c52b859311ee16c2341cf7f1f021a0427b8b16850309f45b082808d033dfc5438f808cff36c43fc8db28cf33b244c08eca8ce726cc58246718f4609041498005051d19be6f7832b1bd919666df8dc11b6236cc6d28b811b39193e73d89391cf919163f18b0a8c872c0c07c8b4d01ed19060c684808bc7017c2f18b0484330864584463f91c218f62dd88fe866b1cc439c828c86570cac19a8b0b10f22c122d5c30705e511f6131826105110eee3178698846708cc58c438196121bfc2d5437d837e0bca1bbc16f0b5d0cfe1fb898116210ce61dd8b0e86631d243a5828c861b11f458b42c7852a16c20b8c7450e7a0a320b7c16f02e22c1a158cb150912117a0c9cb0b0dee1fcc3f3419192b62564146410794ca275c30041059cf60f3c73e40e597c2265a005c2c70c7a0ac40c883171a1a064c1be837700160c34198833919da336c6778c99067e041464d8c9919ba336c6358c6d01ca19bc581410598e6321c0838c9b1932337466d8c7b18fa04143468b04820f32546418c93195232f40838cd286ef0ddc6518381022232e21bec38102220df465e8cd5001633ba31ec2c51a6d0b1e6a58d490c7a34e41638d3a8c7b0c5c684839707460e261628d34862f0e2431e837b19aa0c5c1be8cbe8c7b33ac1bd8ccf198a331c6748cdd16b2336a1bdc317197632e419f831d85a2327a18bc2d106ee3292168c37b0c7a18fc18b831d0c760b4231fc30f18e118f630f8c808c7718f431d8b05187e178c620463d961e18f431d8b051882178461f463d961231040318c3e8c7730fc02f8c408c7337ec0038dfc8c6f38d40028e368b3b390c4788e448a6f3c142ce8f028a673dd45368f768a37146c7d085371f3d146e58a851b1f4214cc7cf451b8a362c6231acfc1055a3f0a1bfcfc900123f2a1bec37719520dfc30f833119090dde1be8635061e0dda31ac61f19050c3e635830f16060274636434b962618d47148e2706960dd458b4635961e389c45b8e2885570aac585463396161bfc42f87ea8c63060c10f82188c432c241118051089d187e63d80ad18f9085666d8cdd0d861b04149421191be26842dc88fe80eb2c241088075042914662e089a10a31187614d828e8c331fd43f9843c8c2f296c5ee8a54894b3d542528f568c23191c2db85b08c1f271c45e44959eaa12547ab41e396121e440f1819d05251836303880d09d5182e4b78b108c13090c59141e3961216ac0f187908c0f203c409843c8c0b2c2443886f90b55180e01e804d04f5180652a8bc714b914ce29985ff8a6e2c52291c523163117f643386988bf7274c4ea828c8bf31d545834537956a14dc58c45f7960a1a740d186a9052517d65a3827e8be72c1c0da8b0702ce087c10345f1856e059c14045ef8a760aec13e406191ca23ac146405f80c2017c5844423962a1344211845a8bdb122c246828e8bd7036c06e82888bd310e421b82888bcf250c4a6829283472c1434e81a30d3117964ff8b148bb70ae414745d1813603e22e5cf55145a3d5a2e4ca6511b629522d7c27b168209fa2d6c16908bd16ae3c68b088b532c54246816908c1169e19685a5836211922d1c48316ca11f2030c0610bca2c3a2d0c7c30f82167e46c828c8a373e7c7d0851b156e2c422cec9b51625166e4af8b128b3326444c582928b2f2d8c10b4595945e28d4592459393ba276c146459191b623fa2c7c43d12010ee61dc8b0e8b1b359c6be458b9b620af46d94589974a1a8a095c12b1609137e45a8a9709bd12a62548b228b0f2c2410d8b65089d161650d8bd7143d04b6582832d0259160e36f86d48b031bec50b457f9f120a8c7c5457d9eaa3d5c51c8a3b052515e60968b0489e7210c2794127960a2d2409342e78e562962056c0ad05ce2c122b7ce9d1d5d15a63958a8d11aa295a2b3cf1105423c4a2adcfab0ab51596582832d024d158e5c585248ac31fb4585455d8842147a28ac5151f69156e28a8fb287d70fac5884553944e2894592455193862c4a2a6c8dd11fd136620d84d88467149c5bd851c837708cc0dd45438a861a7a2a4c2f516f20bc22a1cba30d410d861b088a3162907be583875503de1d4a0f9cb0703ee07cc3a8453f8a6a092c29145398f721b52295cac31649136658c854f09b1143e56a850e87d70fa45c283ea8a533d542478f568a373e7c2a18fa08a3323fc5ec88fc8a2b3ebc1538fb08a1b14345824513934213fa287c6ff0fc514064b385008a1b1a645d7869a816f1944343401b803602da285c6f90519142612d82f08a0f1cac52f450192ca0a3210dc21b161113fe32584fb936e265a279c85309e3094c17944ef8f1a2efc3c744eb926624d4592434986922c5a274cb070ea62efc3a841bb83760a3222fc45f170a118226ccb1904961362270c2670525137e587892517b2248a259cb03108612ca26ecbb70dbe0a34468889911fd13662988524898f29ac39584c5951a130e46a8a568983237452b417182e21bb458a40ad815a2c2c3198b12897b0cb417d44bb960e210c39a84ae8973148458c44b7912e23fa259cb031342195c34344af960e17045358752890b2c3c149843d115224aa040cb1508b6118c040848b051d11de584818d09ce0d0a23ac18d08f111c6182825305ed11be58486fb0f1911b614c86dd0e621b52235c24505f5119617d8b7f05e9) (ReplayFast.packedGroup 6 0xda43a78de48c7718d43a68dce8c6b15fc3a18db88aff15dc39b8da28aef15dc3968d8c8aef0e6431d8d7e87330e2c1cc8d6887170b141c58d5486470a5c00983d506450b161c182c51a8115d63d082390ce114e639d89cf05321bec37185388ab32204387441395ce254205dc413017514ce2bb8558880315d420042d185a21d6219ec2d119960cf431a8ce287070b441c1857f1999146e299851a8eab14cc3aa47518ea21d523d7cf531ec91e767a88f648f2f3d4c7b147959ea23d8a3c9cf2d1e811e467968f3e8f1f3bbc1da478d9d8e3b723c3cec51db91e167638eda8ef73b1476d47799d3a3ac23bbce771d191dd673c8e8c8ee739e47474771874239821a3cdd9068d1db66ed83468ed736bc6e147659b5a370a3b1cdaf1b891d7e6c28d968017002c6ba475b801635ca3accccb07050b463ac82d119411d6664e8cb686ff3ee41bf43a39f6e0dfa1cbcfb91f790e267db8fbc81b303646ae436781b2356a005c0d90016357a18bc3671a8503663ac838907460e5c06c83171a151d661b38d468eaf0d9c6a2437f9f760dfa28acfad0a29146e7ce851a8eab3e6c28d468d9f321a323a9cf970d1914ce7b985328ea33dc4299461f9ede187a2e1cf6d0c3d159e7b485c2876b3c041da43b39dfe0eca29bcefd0ace14dc78545678ace3c62337ce690c6f0d2c72943a19c4a0e821cece2307390e3e710838e8b3b38741c6434b874a167431b8e1b069638aa31bc6371c7116762ce8e46868f37ac1a343859bd20e121bccde706f118e66f18368874b1d3c1d286391bc219bc6f846398c7237fa3a7cdcb0e9b36d43a1cd9f0e6f3624396cd7b0c7735941cccd5107170b1469e438399c20cf2162c635058a0e641c58d0319be0e0a162c2c51a5d18d6664857f993a32ca187cc31061d0ef6617830e86ff0ef41bf86351f8d0dfe1bf8fce877b0ef42bf86351f8915fe1bf8fcc8a6715fc7c385331ef915fe2bf8f908c3f187c7c285331ef5187e2bf8f8e8b87170c7c185331ef1170e2bf8f8c876b0ed429b8f0e876b159c78e43b3876614dc78643b38ace3c6a1d3c3a70a6e3c221d3c5671e2d0e861d083a7069638ca1d3c6371c810e862ce8e4e873b0e741d0834b1c610e8631b8e3e873b1674726438f871e0e741a58e2e873b18dc71e438f8b3a392a1c6c38d071e0d2c716438f8c6e38ea1c6c59d1c910d1e1a3838d0cde37e21c6c6391c0d0e161da83850cde37da1c2c6391c090de61d983790cde37d21bcc6391c050da61d383690cde37ca1b4c6391c010d9e1b383a101b2341c1c74367858a34ca19ec33d073a0e341c28d04867b0b14698430f86f2187c1878369067a0d9c31d45518b86010c581440d8aa22c142068b0f137e2c4a392c30302da09fa391c1bf0b55056653584c281570a6420f816302b1021e14b80d30156021a2fac2b702ce17d42f84611852a18422c1c2990b0516b658a848d0b591c8614c81c50312056226fc4df161d149e182846a869f00141a7442f885e2c62102c2f316da0bda0d6c29d091a060c10f81690359080e583820316b60812290cb190a4e2dfc2904127824e04aa22fc45f1629034614d80d08a4b149458c451d8a3a2c6238fc527163111e623c8b168e3b1fac585471b8fce2c2a38cc7e916151c5e3f28b0a8e2b001c44247138f262c22388c75b160d0f961f28b108e17280458a470994322c5a383ca21162d1c1650d8b16854f0a9c5714703800a233a380ca17162d1bbe50f8b168af7248c58742ad855a15ea07ec0fd16051a1e3438b028d131a2458146ed92fe2c4a1aec18f06b902be0568aff015d0d5e00083568dc30a844e446db925a2c3a36bc92b161d1b564938b0e88b7116c58a46d3853205621f1c3e316210f9e1f38b1087d30fa458843ed87da2c4220bc2a1082d1b4614e87228a070a5c04340f781ee2c0a080c101160503e607c8b0281f703ec58140ff81fe2c0a01bc295006d085e10b8b0888c7118c58a445988b22c5222ec45d162911862308b1488f711ec58b448389062c5a240c481162d11fe23f8b1685470a8c281421384262c22104c209160d1b3e1018b0680f3000c03c41ff83fe2c1a366c205160d081e1038b068d970a6436a42b385662c2a1dbc3b7161d1b265018b148d8f281458a46c58eae2c1a360c751160d1ae63ac8b068d431d4c583469f940e2c5234ec2ad15d50efe1df8b0e8d332ac458c400980122bc2345c9fd162904960928b048247048c582451f8a3e2c622e3c69f1609125e34c8b0489231a8458243878d3a2c121bdc491092e2c8a18ecb070e5629ac3ab40438086171c58340d9870e03646728ce719ba336c088837b01b233940888cdb19ba339c3578b05198e332c65a831d1932038c64d437b960604e45828cc5199632d418e82af9932199c64d40d98d160dec6638cc5055e0dec66286b90d16036418e8cb7193a0de430f830f06d20cf431d8367185e2ce461846b986f633143458b03196232d406c831c855f32bc65a82af0639036664c80d919351ade122832905f91ab676485991d9508061008b068d570e441c982888d472c240e38187068508ae11582128d372c240c0821f04351a5e6b0879f1ac504a60948b048b630a5446b85dd0b611a56542869194b62f6c529463b8c76310a1bdc37b199d146e28d8fa48d1b146c7d1468b86f63342187c30f18dd))) (q (q (ReplayFast.packedGroup 6 0x26c2a083e2942f0c141024a07837216aa357ccdd0d5e336a502c1cb14070c9c17c4a019ebe3d842e58f451e9127fe58385b713fb213435049fb9eaa26747ab49f98652035c17b49f7861e1a041c5858d07321a5c6a745cd960603ec5a080fe8b6717342d982c693d72c24193818d043124ce2a0893293cf39bc4f2ce511cb1278e7438e510e6d278628a87530ab6275a4efc717179219124e4ca6b112126a63fa86230e3524ae516849f162d231e27684fd11ba1d6e5328a5c80171a043ad88c71a9a220c4e4800a918f0d9c0054883924634e2341cf1f086a3c82340ccff02de34021dec683161e1a0458b8f8111062592187c30f12562c0c2e283bc891312244638b1091873bd477988c313522c0a4ebcfbf06fd272618b80d8938f012401e80fc84cb16ec31f82651201270e0df84e589ca13224dfc6610bae203a4ddcb0301ba0c1c01f80f893731a5c69d49b582da08024d3ce671cdd26765248a47052513e627c84e714ad26162018405164526060e581cd14a921fe06b887e92ff0a340b889778cc2175c163496f99ba04e466d496d8cba1984146426d84da0934376488f960e1e6c395888e88db0a342c986fd08d921be4378b0a80b301644b3496b951a15ea4b4cb07051a0cd436e819492cf00fc01b415582ae055424b417b8b8e05ec24b45f7960a0a4c2e985f68d4f2c1435386230b8d236653288d892cb2a34584450794d6141a4adc1cb065a15224accb0714ee1bac274495786b625224a8cb0f151a177c2bd494d9202099447f494b9612016c58484f5031a07241a1494986e20d5a359c0c507fa0a3a286cb050c5e1432277c4ef16111ac635986b116490bd618381bf05e9251e042828e928b10f4149889d120d22f645e8906927b0f1414740a7814e022244ac327112924ee3cc8292926b3d7c7b085291e863d22499c09b11f914f66b082351ac50cf66d888031b650b4629e82ac82230b44088833c925b010c2e080f892570ef4021830e9253396473749279ac21ea46b146118bb21842492cf5514923d5a018c0fd006203e2491cd61044e358a443cb07051e1f74020820890f3221c5874713961e24dc43c41f796121bd437781f70e250c3658b830d170e120248fcf371e91246e4038292923302542f648d9962a29ac53688d9160d23064608b08911b2234362418596120e0437f8184922b35843d18d629227361c6c7490f96122c2c379871303ea1582485cb0916161bcc38e81f50e2523f60b6827891ef04cc58248eb865a0bd2472cdb1100e36ca46cc16d08c107b638c81ed0c8923465358a54919f13e458448cd86420ccc2434251849e094414443d7961e1b545ea83d69197174c36a456994d615a2464cd610f42358a463ce1706c23862462c35b0511230e77984071de9122670b88a11c31121e244848686030c241808b2291831bfc5428381030b061438948a38fe2228a45ecba1120922ee2ef8b04905f2c2c3f9882e9173337466d88a9828a052c14748a5960a0cb409148a38fee2c9244dcec11dad02260448502912f0cb444ac1cb05e10dce1b9835686172c1c446830a8a130ca42844893961e10f414988a90db5065635081950d71224619a8a5490f321e4587488f863a22365da85f891173cec444cf4d1ebd221e45a8a830db5221619f828e91073dfc27c8f8091031d442e185150ea60e242ad83a2890f121c591487f860e169a43ec7f5052521ee535872b150a295a360cd8f1b490c2e36086c506160704232487990f22f5458785d5151a0f5a43ccb0f0baa2a3436a48758bbe137a437c7f50c4e1c62435cb05137a2c1431785df092d21961788b6b05ed215e2df8901033a17e22dac5b5058d214658586f30fe61c720cbc8ff032e241a425cb1514ca272c37448479632094c420c5350a3d17fe2e08a7711fd136e26d84c8863f0c0418f84648a8b15142ff46e9962a1fec37447ff8ffe2c2a419c83b0e5e20d2418c28d102e0b1a417c6f70e390a16544800884e309c41428a56905b29ec415ca6114b920a65818041029603ea104cb070d9e2d74104481f8c461a9c35245b98b720b1a40bc73f0e760a322c2c585162d204e19382fc83c715ec36a824d03c51cbe399872f0519203e2dd82c6901b107c20e8288886b27ac58c843513be2c5a405c16103121b4a0d2c1a50352171a404c72f0b051ba658a869f0d8e22743748292900b1b1c13585e48aa726644cf8552900320ec39a88348fff188c3fa87fd8ac22ef438c47fb945228ac149409f813e2c0a2cbcb090b2e113a3f6c73514ce297a2e8cb03062617423f5cb190a6a0964291453f8a7e2c623f4c83504b61f9e4308b0a8fcb097c12e82888fc70d6c1ab4187830e1b4a3f0c43308620a223efc2090fbb087c111828e8fb7026c1f247d9864e0c1c0d882fc8b47168c58b4407880e269c58847d7973e2c0c02189a3133603e43e5c09b16211f265818101168603ea3e3cb03028a1f1604b80fc8f633ccc7a343a79e4a3be41d347599d9e3b8a3a7cea31d7d1d367518eb88e873a0474a47379caa39aa31cce551ce1167631c859c8e5b36dc6e6470f9b6e374a338c5771b4119be6c58da08c77362c6d34399873235f2162c2c51ab118de69f8d58874b0b146a9438d9a7e354a1b4c34b0cde3a0a1a5c34b0c6e39b21a5c34b06d20e341d28e1e86970d2c72b43698c76) (ReplayFast.packedGroup 6 0x69e34481a70d0d2286182885384a60bf23c8c25b13f11c860b2872089132cbc58c43b5876a12221c7c3b50f210de61bc838e86cf0d9c6b7479381b235c2244c8a10f250e864508f3c873b0e7424483a11cc51fa61ce8e5e8ccf0e7472e43b39dda0eca27ec4f7162e2a1427e8b088c9b038c3268b048aab2c4c56d8555161513de27b8b0f153a233a18cc0e30cce2c1218ac315160e0c644298b028ccb038c3328b048f7f1efc39a883b0fd1111e2fd8b40888b11142238ad083ef07dc58b435586aa2c5a3edcb110a821f6a394c729137d26a64d48b0a80b3035402c441d883a255a405c1af1015190658b854f0c810c8e0068322885b0e442164a3591c228d2236c11908d9126e7aa8f57092a126a247c4ad091d287e50f8b0886c70d841b146378c6a18da5afc32b10c211925accb03026211223e2c7c516052d5e195832913bf277c5854b5591de23b41464af7960a0cb457b4b5194d625325a6cb190bd2147a5a5cb190ae6147a4a4c42b162d10b6216894896933bac1d94b47886a276428f4b45839200de02d803696830a340b886f90f6a2cca59dca6b0b8223fa59cc6f9166527a62c989e9162e153c58c4b35929a0a4a599c6e30d9528d62eb8a348c8f175c3234b31915a23041494b2795aa2c9c58b4b2f8a3e140c5944b2d88ba118c0b78a6d0d412cae129830504f903fe07f8b4f01ed2ca6213842905112c9e56d8acd0a42106c58c4b21960a015c096446d822e044c3da846c963f037c0708288963b17ec30046838d061e4258dc5cb162d280657d8afd164517861c583990b1a248c6a6457994022c4c33c8b1080c7018c2f08b0882532c140948b3d0af12c3601e804d04f92c064e58a830fd929c6769853794e23b9c29b4a4194823d5a11bcd61046e358a2b2cb0500ba1592034c06700da09f2029c05300d209f249dc79b12752bfe3e187c10519280676483fd1d9504f6011802119ba336c45c813d16061abc58249d7962a3cbc79b8f4f0f5e1d4428a89d70ab61d4c50085c295eb014c57a4afd9cf60f3473e4afb9cfa39ec1e489398c9e2c3a3acce7b171239f21e6c939079a2c3a1d3c759074d2be64b18b1289c72c8c2718225089d167e46f859e95ef01740924af580d209ea36acb0f136e177c36a4af39612072c53a4af18cd619a42c94aef960a26dc24b4aed8e9227745294aeb91aa29b452e4ae98e322eec38d435595060d52573c1b9037a0a22512ca2516052b965428ae382e2294a570c487028605242f64adf960e170442986a095bb030c1474ad18bda2b1e13c806504fd2b165858d9b0cfe36946dd49fd960e17044fe488b8a82026c1414881960632c444046318b86228444545db8c622c2215bc2b70bb5120623c80b90901143e2878b0a958325744b0828c821f2c0c06b810f0f910dee09a813706f6103a32ccdc10cb2366c6d242f185f22d3c1784abf848a17ba2a1c54316092ade14485eb006d16de2ee87290b6e0b1a408c33d11ca0a4a24dc49b164512a67aa8f57094a12a2367cdb1102236ca1bacb07060e1b3a1a4c375069108fe55087c8847708ec11f8b229543034c06a8288891f123c2558b17051e28e45504ab591423cea53ac4ed068528b641f8a750d391f2e4cd87cb1551127624e8a2d162d2ac6335866905192ab6588835f154d2aae0918b4d02492aa64d1899b07d12a9e58883ed16860f9a04fc8610c89027604e809e954b2674001828e9547059413c4aa180060a4a26fc9af09bd2a7e58482171676086254dc16115330c4c13c4507950a23742834a93863209e251ec9a313360f92336c6570cda136c0804703947a1c0a47bc337068512ce58185c10965136e32b866311ee2c0a265c16f0d9901261a680490245090626584da847335846b1823904820a3a100c20100fa1b3a548cb05070e2eac2484a8f91a62a1e4d08996918709e403f827c916f04d409b8b228bc72c1c3758a670d41157658c852f0ab9018e03185e3161d1fae034805304ed149658c852508721fac2f44525963214d4292871f04ae0f523f5c3d50fd50dd645b8375161d2206088838312de33123c7c5d9101d1d5e29a83e48d032c240c1821f042d0c5e3408d4f16122c1c69d8923062e355c6b543bd877a2202341c8c30f1d0e9e34188c3074d159e1de85668a6f230c29b46358d021d5a2cec4890b390e3e244838e861f1a0418786351ba50e76244839c8ee312243b843678d020d9a53fc681062d0b1618786810589036634080d886971a04244830f069519c6340830f0ce115fe340830f0afd0da6187868109120da474a43a5861e1a041d24a73861e1a0431a8dcc87331a04187839887171a04187838a87071a04187838282231a0418781108aef1a0418785771b4d1d7e005875e8ea30ef43a8451b877a146a3aac3bd0ea9187e1de861e8b870ef42e147938d061e4a3c8c6830f210ece46183b2876b230c77883b494e31a0c79448a18d063caa1b0c8a106c22c4252ccb03026601040804a5183161b4a526c3290a4d292e58a828f0bda0d7c22e4a49840200cc1034a43838a07241444a37831a0aca323c6470e8a0b1a51ac6470e8a16e2519c1d303aa0a22518c58b1b7d204640a8811052528be4738b0e944b03fc59b80fc944302fc1474a1f84262dbc10d4a1d961e177c54b857a943736c41678db294332a1458b43e39622)) (q (ReplayFast.packedGroup 6 0x237452f4b7d80c22df2160cdb1058236ca434c86900111b4e0b286d28c2b185419a41219796048260dc6f90d9507be58385c114d607ba60cc85f1069305e19582f093c7272c3f645098cae192c2848b048bef35344f18b08824304842fb4c078e7a1be45d04bed916a301a4f1c3a513c52f8653288d514bd278e2c689b901c527067338e5b1cde278a2c2c9c10011048609081510b0917de35385f69797047409d85848f431e843d18292915736c41658db28b0b2c5c3fd87070b0a22ac37b8292971b0a6c14945b991ba1d142dc4a3994720a4a50acb171e863d245c647538ea6156a2f0cbe11795038e5f080e30bc1275e5f689d693ef2f8407189f6877b2fb41de4743942a1d0a187c0e317c20c3a3bcca150ef115be50a856e858b038c162467181c62f84338457f81c62f842bf43a581c60e92539c0e317c229ca1ccc0e317c20e621c5c0e30715044607181108b1b2f842c6457797c2038c2bb475f97c21d7a005cbe1001636146cc451597da14522adcbed0ab5305650a8e9898272f846c14c1197c23602607ca151d3530361988a5e8b1316242e34c0b887a0f5a5becb0f137a17642bd460d80be0f5a275c8b50e0d1136306844d09d51c7e58c871f16fa147a43ec7f310f930260b186d2980f2b545684c0582da14c422d4369937a25421a5cbe1142a038c1a587430eb20da24f0cbed0eaa2782601c58b1b352676502829b1339001e0038b22980336f46c3866e97ff299c39a8a5497fb26dc5fdc8e7132d2fe64ec869497ef010c163470f8e1e0de25a7c165169d2fd6062808b81160a3a5f9c8610f66200256ec02d006a161a01cc06b00722b725f8c62917b1078e2df829283472374300417f8346078a0adc17f02b61b4a5f7c16d169d1d6673287591ccd2fb65898bed162e3e9c56b8fa897db3e9c2aa8fa8942b2be474846599b561962167c18f0aaa285418642c18ff20b0458542cb859e0b2c14741b78e8e06dc5844be782c6061a5f0cd7704aa35e2518cb0b1b3a36a451849439cf6250c73e4387870e19ec1634b9196322e4428e4bdd806a0a3a318ced70c612f6e55a8f4c97b3238c474828c85cf29ac1734bd78e821a525eac329163e0bda5e9c73717a31cb42ce4bcf8caa268446f89968b6f195447485b6874f1d341d34bcb81c61a5c5838239027a178215fcdb1057e36ca5e4c329037e0c1c06b857305f922060718b05198e25bc1c5438396262f8c37642af81c60e0c44040e39932326c15780e316092f166c88da517352f0e2ef89bd125d2f064a98b128c37199c739460b9622269430d860a91c314bc210855d16fa1c7a318cb490c61236e46d88e105192dde0b68b7697232e442914bbf8f721eec1464383870604443578cc68e53237c3944bbd8396204a5ddc7490d950df6181825306f92ede02189048b7317742dc4081962a0a3c1af8080976b2c0c099870a8b7319542dc4bb386f236ec6e84bb181060a3a235c30308d51a2e5328b1504a6106c2988ac70bda23621f6c16308b5019e1f2806707d9062e0c580aa86f31a2c1bc459d8d1616721c2c68b07091db6345876c868f1a2c1a3434b8d160d2a1b4c68b06d12e3e58a854102da11645c7845a975f2c54297841b08c52eae4ec8ba9950629721aacb13084a0d520f1cb0f136e078a296c253060a233a156c52d05592b8e2b9890e8e172c0c02087c88b432a3457142a591be16820fcc70b100a07e4149429f854a0a7c1a14ba792be2c4a5d2c16d0606094404982789747257c58c4ba193aa2cca5cfcb1502d6123423049139b7e196433f8912969f150413c4a05893a24ac14749f194da27c421a845a921f28145a7889492172c2c4878bad12152e766b087ad1ac52e6e2c58dba954b24ac552486b90d621c45824b9991d217742bd4701962e1c045f38708972f21c437f87ee971b3d6c7ae85cb1e621ec2247cf551eae28ec24748459cf639f4082893c8e231c445d086b8907320e44228b24971700141494aa5893a2a925c4c62b092d225e44b8b04970f0aec15a8b22970b13dc5418474815302a40944b3d8e8e1cac46783bf86062c1a19ccb0f077e2cf419c45e79cf6179c73e4b838dca1fcc3cc86d097031bf43654b7594da237452a47f7962e13d423a42b98572025459547938fee1c6a345cddf062a377206cc79301b213f46ab40d981b235ba27ecd611ac6353c5ba8d4c891f3d542478f5689ef13f427b8b0f15062c5a329c6530b7117963458be70bc91ad635a86bb052507661af8458833f067c0ec828c96ef026c189827916ee09da5bdc9030fae241a3f3c32b05fa152412287e696f318bc0bd4b6f9336268c55480bf07c90db61b6835688eb2c5c2a78474908323744e58a8514ca297a0e1cb1907aa210202cc1c300b12dae55083228e172c543858bd30d8d196e32d865f05192d96112822116452d8e14782b701322d860298069161a03425a0ca5d1786294a59ac47d16521b4a1c0cb090bbe0e02409c24510252cbe19583270e312b6e7698ed50cf23ad43a64063860a17ac179405f80c6017c582434986922c4a568cb170dfe2a14380433b86760d0a54ec09b04f117fe44c85fe87032c24438838093f3069c59a450d960a26f428649bf9b620b2c6d948cf85e62d4c17c489194ce22423b5cab9054d1d8e3b587631b6236cc6d48d9d1702366a344c8ef14a9) (ReplayFast.packedGroup 6 0x21ce4bd886e86d322bc1b4400993622b4c439800891770c4c4da406384a2018a408c8bb15dd04fe5828cc7027d188e408800311550e5e311856086ff0e5c1bf4c6b91ba295a5c4c47d18d921ae18c80d710d52146585885f0f66214243acb0f137a21d250ecb0f116a26f450e465b8e1e31ac187465390ce1cec40b865b171117762ee865287673b4c1d94c7184a631b606b8c7082ff2c3c5848b0510ce26dc0bf4bad8fd239ca101c0410405097e63685e6810f097c04342ad86360ab2428cb0b0de61fcc42845d5961e10f444985d507ad07d60fa82928bc32eb42b0413f9b362c2c6c38d4d1a7632bc157838d16062c242f0866f027d2d4e72d8e5116b913ae0df837d16a6307a1d1cb17159213aa1c4c38907451c0658b86ff0e01328e37a870897e32c145f88aee90a315845d68850958b2b1461546b599ba1ad466d4aa59726147a09fcbd1067a286c5528cdd19b6085409f8005115531c618381b118e13246088838c98af39cc619ce891821280e759874c8f6306c4501427d8a6a026c13e450d960a177c438850c8acf3ce47a48f610b86146c1cb837f1866159c7ad8f5d0a523cbc3d84c439ca22d72380cb1715aa22d43804c0f9b0e363c31d8c56974b3b0c76b49a7934e31025b5cad30b0908f66b0823d1ac52d7631c8c41182a193c733873694e7361c2bf8bd1180629ca20ac25f08290a165698284882b2c2c19b8414954b34ec5838bd114e623944f0cc431ac105860dc816093af2b9c23247af9eaa2a947ab47a19ac21e846b143a18742275c7a685291ebe1ebc4f04b35802e004c59a476d802a00345d24721802600545b54607821a2d7220fc9dd0f72181a127c41f049e1c821cec76d07390d1e1a3839c8ee31db43b84515868e1dc21cbc515072d0e2628a83888ef3303c3bc4c13981e3ab2608cc0f1d550d9e1b38c1281b3036460943859bae0e12603cd6d18212cb62318b2c9803328c58c497f99222c62123cb5512fd058612381608a130c642844bc984b62f221b4c369161d2fd6581804102960402470c8e116310d562a7835497332e64587425d8852097236cc9cf0db12f163da8c0690131f044e786fd101105ce0b7817286cb0d241b24a51978a30024f4c117022627a2363c06d17e9067e0bc819e8317062c3638a50994714d41ea85208e5b0104099822300a201e22cec72d0b3918c6760863099432ca46484325960a22dc1928b22993f0cc446d8a568f872c2c3e1862d10be143a2e7c6fd013d16d62e785b498d32c2442f81f68e87337466d8c69117107de58b8ad503ed027e585862f013d0dae39b87431d510d5e1b58356993b2d6c7af4c9b836606bc1444a7394e616725adcb5b1ea932664738a5298a72c2c56a885f18a5325e42f8c958f6620d2649c2ab009a0aca434cacf10d12fb65f68b1698f736ec3874bc598f62f121bcceb31d790c3e1878378992314bc1ea871e991f2c2c37e87b50e353236594851e991726bc43c4b7d961e22d45be4c898ca2321e32a828c990b2c2c4ef84970dfa320e0ae828c983f0c0c12982f883ef07dc60f492f926e17544974b5782e211943168b5691fb14c447e4c819652301263fc58d0c752b46194825b10c91cb6338858b0e59156e2e1855a91672c5c56a88b313b62b4263ecb0b15aa18bc4388c538dfe277a59bcc5318911b361038b370d990c5e18b8c10982b3a1c60a4c5394ca1d243a588db18a530663a08c1898f731ac6dd4c799612353c491834a92a32c3c4db895098ef10f436a4c3f99ba04fc66d468d99ba336c61f88b88ab7146c2b385150d1a0e5c2ad837e98eb21941968b0898e723bc47684468d8f05bc363446388c62c525aec1170321118e2318b5d08b931c619682fc98df164c348482f8ffe20bc1494c6d853a2112635c67f1b39311e2ee85928c3b311c2ce457d9eaa3d5c2be84ad09561872634c0050d69319e57382f284bb06bc12e4b9b97362c2a632c4ab08c5318e4738c4898c30e847a64c47986a1cb236cc7b50db117866578d3b188e163400285e098bf17ac2d54c5d9cde31020a7ccdd029e336a62dc32908d531666248a5714da311262bcc010b1636ea62ac7dd0411314e2fd8a5c828f051c5704c5182e21a422e6cb03091a0dec2e64c4f86420bea626cdd5070928167aa8a051ead190e4d18642989735ac6084c4994ae2fa45294c47995e2c0c69d8b070b1a038c4648214988b2c5420d8c0482c305845284c438aea358a620ce85182930fe14e86b4987b0e342c64c3b84ae09641444c39808623fa526c0d71499246646a891896b72f9c7ab427b84f62d6c13e4c378b1a36424f8c9f114ad1c961228724986b16343374c338d1a156a5e9cbd30e8530c67428c151d4d0f1673d83c51cf927064e08c14985f22ac0028810985b35846b1823905361e82600cd911801309655a8f95184930066cd8ac51b4a3002615cdd106f130a62c68d911b49309e15b8282984b3d347af89e18b862782444c4bd16091d6e4e5875a877b1e5455a888907792f9e25584ad051d16f62de89009233272c541875a8b9b1734581804112322892378cf55133a3d5a36cc6fd16650c96192834c8c0f1b643788bba84bb09745f3444d8c0e113235bc0d7060a1ada602cc051629308e39b87429843213c34e4c1f962e2b545848b3115a130763da87b705192aae5558b049797)))) (q (q (q (ReplayFast.packedGroup 6 0x108421a841b14320b9a23bc4771611135e26b8b0880fb01f4582409384b2024a38ecce11629057e007815e8bbb32fc58241c78866071a2b3c73f0bb90ab620282ac8ac72a54434455b8ace156a28ecb190ac6147234ccb1917ca1a6218dcae91615021e1e980868113034c04442d186360b422f0cb0b0bc21c7265bc807196d01661c9805896d721dc5b54885910a3b22691c01f003208e2690c025004208e2415ca79105532f63ee86cc99072a0c65e47c588c21f141034bb186b61f6a50fc29d0d59120e2418b108bef17dc50f4b6782f60a4a5b0c219005e2ec2241c53504962c4404d83e507d2230c05f8b60849b2c5c2418b6708fd05060a0824c95c32c1c19a8a6b1a4125e60e88c828f5b1eb42fc494786be118a0eccbe703b20a3a442cecb0af2221232fc97912fa12422fecb050bae197c2fe45818b022c5a3e2ca49128d188602a844e828f2c24196862082832b840a381410bd9093638587c50bd90926124824d1205348636e89fc9a3f010c3504d1d962a1064243845e9a3704c43e24c0b961e2a346054d198656017c227436d86b20db25becb0f15062df222ec35b08b934366868b1699ab165c10c805519a900be10c802f0685326633189b701c92da65418af1193122ee583831302da22ec5b481fe927f24fc52b4d1796d2084a68ac18f068504e624b81390d49344e4af8b18810f02440434d1192be2c4a687cb170fc234361b787f68ffb2c2c45187b30ff9234639a88d09a173b0c3c686830f2a1d441bf87530b863d7c7a68ab5169234261bc8ed88beb091418185f498ef29943004c3d961e234c63b4a1f9a9a2c245838d390d2e30f203bc95f162501ce0398277010601dc50f4a9d860a14d41298a9c909f3b2c7648849109e3412683c2530a6a230a2c0c9dd150a1602682c987131e2c9267bc9cb19ed10962128acd0a392f0e54b8bc299c719e474f4b87962e338c14744b394a230aa19cc35b0079027604e809b0965030e76a853680fb0cdc054407380e601f450f40b392be2c4a058c0b1154e030c059833887830f045c3420384060a3a54fcb090fba0a3c0c18a9e84032c0c100840f0f91340e581821f0fba103c680c097144933fe201848699fb1c84667c6ab199d0226052808887db0fb458a49ab9356265a016c02d01ed33ee585886113bd285658481b509da135a2d7c313056e2d840b385ae8ab73d0c79c8f49142a3d842ad4ce599ca2c62351cb0909da01743514cf9913e1536532854c85a310141684941898224fe5f58a54868b250449f834482872c0c04b8403028603da67bca8514b5169618385a4806f290c01b4aa991ba2a1c4cb8b03012e2aa2489cd8f146236ac4894a8791ba2a1a4ebc30713ad1c0658b8a970e0100f601e804f07cd33d658789af11ce22d42bd406580da01941f34cf3851a25b4407430196060c043e44cf1839606c44e48b0699df29b4535820694a30abc31a8d57189636442bb8a51061d2a665338a548cb72c64298841b0a3d15fe2bf865a8d9b1b34583408f811e2a625f9c35f0fb918f65828cc712de0e9229ecbf303622c1a049c00d07aa024c28142399ac2358c11c8b070d2e2c2429e863c99db08241008bdc99d7257c58c4ce992be2c4a45dc8bb160d135e11180550b2d0b4626b82d0981f235453684d11755300e58c8573108d16366588b03160a331c4b78a7287433d141d08b16861f0abc31a8d5718960e342c68c0f1b0e15fc1878c030e1d1ade51986b6937f26fc3a14941914625041a24c958cc63252673c3cf06de0eda672c54f0971338e2f6836f090533860b5848d08b92a660b68a98927b254c58944a792a62c4a1e7c3cf1279128625084a7116d337e582840f051e0294094477d86561df2212c425162532564308c9499b3198c5f94cd78ade1dea66ac181051d334e15b83c7170d33460da87dd0439333e02c828896a720ec37586b88ce70174339410598822d4c1e2810511562f42351c3370d451af666e86bd19b533363cd86c499972c2c57f809e81e718bc58540f181e603c25b0c2b716c20a3a078c0f104ed2cd615b8149170d18f6116828e845308a4591417d91be18f2077c0ef1185057e0af817d166911de19b84768efb063c3be834290170b34164828e882f095c40543cd960a01741e683c9064904de09b8416979b060c23f4a4183060872515c7170e362f34585455194823d52022c5510089269e04a81008c7f2c543738a2b0d910ec631f85fa87370e6c1d88e7b134d2d8604a8b60999316cc1464b0191ce2c02661c14900f1330602f805d092d0aae585854f031a0aaa51bcb0b0a9e28da65fc86107750c362b980d7197d071e0e3825703121b4a054cb05026202a205ecb170306123418640b1816202f419c48db8b8229ac46d88fe997f072c19688a0997b2354606ca651396303265dc66317f932e66dd8384996f200c5c582ca9903320458a4cb5886a294a2e7cb0b15aa173a62bc66718ad32ce4138a52834306840ab85fa8ffb1ff45854cad80d20a3a440cb03196222025efc01d1959182e5ef860a995b006400f888699573a243bc4ca994e619c433f8bd093e327c45294c4791ce311c2d0486584c6037c4324ca7961e39943278c22994b31cc6244bf191ca181650d89e082ff2c3c584885f160a198c2ef860517e205fa577c00510f926d6422829b0bcd) (ReplayFast.packedGroup 6 0x6a257bc29310fa189c3f741a98d3226cc0d48b6683db2c2c430862f03d92b3e584818910db13d41a148239632153c28e435786b20d5a40ec2270f522c1a171cec907e63b2a038c2e300e11ee6586805315ed0b8e46e8c6480e30b8c58187b9103a01c454e89531621207658180dd01b6205458a87b90fc22c5c2f48289000225841988d148f73257c58c4387961e399c422877685c710d4332886d103a208c3de87b90f762c6456782e3161234942198431163e17ac1c34d25962e2d546764387870e2c0a68ec05f09ee1e2c1a14bb994a633b427b834285c70b8c43687b915811a7e34f8bb90d910b8e56782e305d221b43d987bd16320a5401d8b171046205468a8b149a032f8c4cb4acf90da1ef458c87bb0f72199421c8437163e17ac5828b0313662b3a5dbc6eb0eb92b3e4d08bb6870f2c144d98ac116aa175c1c3899690db205458a886d1606037406d8acf09ca1f8458b8d011a2b2374532893e9a031d243a58ac0959f17a44af8b1890db19945f18a868e1f19c42c5870e8db31d2436c4585959e21b4540858496672ccc29c8d1489cb139458c4cf7964a2ae4374433b89ee0cea01dc7e100760aaa40ac665102a2c4c67b8b19084e10a42f58b1f16062c144d98a8699f734147654cf792be2c4a679c16d149133b63a08a8514a512de4d284b699470d6c58f4a5b94d6296a072caf901ca31a62ae8b1098cb26843328be3132d08be1178b22902b0ba417788151622319458c852f15f2147a632c95f1625306e0a2809701ed01ee042807b0431188658482230c4113ee46984fa902b254c58946a18b821a8224ccac70f890b1e47782c689272d2429b83b507410dee1bd8493093222da2bacd631ac236c46d982c1102a15d25f3cb150a5e2f9c60d845f02d20a3a60dcb1506be31921bac28f0fba01041ba4c178426076c1a14c098dd6214a184c30905f90afe5e882c1057d11de58481cf00ae11da5eec96d176f167c4cb4b9196062c1c00c801f008233b43854b8d8b5a2fa45b0c02313ed2b260b28017187614c456344eb8ae613aa4acc55515922e42399cb150836121c23046cf960e17044ac42bf8cfe1b3c5858003057e0a3a26dc10d0b3e1cca0f1cb0703c6136a59fca3b19452ce667d8c1713bd296e46e890a944702145ee49d1962e2b5445a8708843720ec5788c1884332c2410c8b3f0435242e39a893e91db223419a87ed11de24fa446c9db11da29723f6c3350b26296a34ccb050c5e26cc43086630b8d17564938b8d0471143e2fd87ec89cb274434c44db960e1cac49d888c87b31ab4001888486672d840c1828e8643254c589420184c230220c2cb131746195c0c28b031792198c58241858cd619a432b8185161608045898bc7161220944138b0306422574146432198362ce40b78a9c86231554566851c84df267c135c999114506160c28b17085615cc26d8665037e2c5454a84d10a5e2fa4011865716060c1c168826b09ca198c1c88393160a11f44fb82fd08060ccc19088cd1a3a2ebc0b183d90112333a135cb13178e2c244128821104e2c3c546890b04d508061008657160508061008bc90cc62c12100c26f030a2c5c26d86650402195c02c86690cd617ec2158573037e2c5454a84d10a5e13945f483110722008c5be89f707aa0f641f6420196262f1c58488251042209c5878201151a242c135426f8cc62c12135c185162e10ac58a852f09b613445f4829b178e2c245878a8d162626bc47385d4840319a433585fa830b33dc58c8cf316262f1c58488251042209c33186690cd62c145e48593030a08045e38b09104e2102100ccf71632108429784d1104e20843328825178e2c4c67986690cd6195c3318b051792164c5858b090a1e189c56a86ff060e136c0df88dd150a141c63488c112162fa42d682931662008c4fb8a230402101c135826f176d061658a8a8516162c24287862715aa1bfc485818505261fec4568a2299ef257c5894cf38cae2c0a670c09b1a0d136e32b866516060c1c26d870a99ab02b44ef4be1963211f42ae469995661a62281c5fb17c1023604680a50a0532fe4dd83d497d316b44a34be594f62a244514bc79626198c32b895f160a2c0c1868b189777063c5dd4b7d963211f45524423962a0d6c2114b739e8628347a248cb961e24dc465469b836e13dc5e384d683672c240d9833700ae1a6a574cb190a5e106c67243a3962e2a0c1d140f3960a0cac19380f3092d2b8629b8a0394063b520aac62f02a922ee45d8b088e671ccc4074aa596322a942914ad9962a106c4a3cb15051e17b44a349058e5633da074c0e701d20f922e2c5c51209214e583872f0d41203618188528da72034369446f9612177c54b846e88b302fc062845895af0cdc02e821c952b2c5426885ac93ef2c0c2078d01051d24ce1898932938b2c1c0b4821f0d9914062808b188bef0abc2fb40e393ee038c58345558aaa2c5c56b8b128d6b054409d896f0d6a2c122abc58b11ca2c2a2a1cb050c9626cc2a144df89be2c3a1b3c3671ac2036453f8d3b1a722dcc6b1444d962e2c2c56c8556808b011458341a5960a113421e89c5034907660ec8b1494a3335458448698b3e33ca2bfc57f061d0e661cc8a50806f004401b44b3873212ca42bc857160d04160828b0e87632fa41d846538ca62c1208cc11915c11cfe0868b7c85cf)) (q (ReplayFast.packedGroup 6 0x30dc69d86971a9634e2305c89f157a182a5cac75f17292cce31d875d0ec634ac6b740ef81de2c224e7c9cf16650b166b582c498233a2c6084c139d16304a3bcce8b0ef11fa67448c128ee71fa43b94d758fd239d2333c6670ee535ce3338e74870b36f41c24c2b9b7a30aa68dcda91b810d9e1b38d9296eb0d9c6ca400b86ce002a06cc0d91b251d7606c8d948c77036400540e381c618ea337c0e30cdd18de0718d90855f0abc31b4635855e18d2088c1110c6d1c3e09d875c86eb06c41ba439987321c3a10dc7b30435258e4b18b18835706ac58946d380261b4a2bfc3990afd2cfe2688b748107020c585481f8c96207a2e2c5c516110cee542833a9593346c5814a2d957628b2100c4290401136e59f8b1681e70cb407941af8226136a055c1af015503fe07f8b028b131624582486390c62c6246bc96116251cfe0078ac88233044c39f4117822e04620afc1c502bd159e46b85668ebb24ec372875c98132c1c41d8c088dab2c3c54686d4972b1d8c5ca4d7192be2c4a6b7cc4d068d2e565ca83469adb1d046964d6b822218d2695cb0b1b3619fc69541038262025c0814b978c5e2b545cb4d69881e040a6b3c3671b0e002c6c987629acb008c012801f0aaa2b545c34d5f96ca1b32278c30309e13576541875a8157062405546bf99ba1afc66d4c179342195c68047118e222c1a54dcb03080e03f2049c0130125108e2118cce84af026c29a825715352fce4af8b1281df05bc5c086cb1616063c19b8c1681db103c07680ee811f00540068c3b011d0fb65838b1502c606bc1f68bf30d99356e4e2840e9ab3240c480836114792b6e3a78ada88bb117458a404b960a0a3c207804b024d355642487148503008c00c8305056e0254122828081532c1406b832901512e1658c83d5108d0e061c08b0892cb2e144b2408396120c9c12d81cb0105345e58484f5031a204419b805d1a2d08fe58180230042103c11f482390462c626a9c5bf0bf105ae0b582b71115280e74f874f1405219e3d9883710cd354619585e0834f2c0c2e081a6948f2c2c3d988610ffd1e8e7aa8f57148e12746b08d631a4617543788b070f46352e4918b08982b2c64298841b04963392059c5350166218a35bc5730d6d1cde6208c150eb21cda6a4c5bf061523de0c7886c90232c2402e84f511ed1fde58b83710fed18a6582865d0c5220421ddcb0513660eea6a3cab3154935162cc8b129a870fd41f78b648be30c4c2f84d41960e04540868a770b76214a041cb0916162c5c273808294f329e45308a5e9007200c15e8b0a95e72c2402e8af299f713dc2738c488687345c1a148238856208a633c7731ca2199a5d4c8e717510f0e589864b13662a1a01bc5eb05121aac01f803686d30f0c1e0406180c20da24bbc1b1097923be3a288ef12ed207e438881e945f1554322481f8bbe26dc40f4951945e25425e1cb091a9a1a5c69e4b95922631320c0cb09036206022c8ca651132164253ac30318cd258e4a98963162214d4431c523172a12e22e2c1b514e90a164518863050909fe1b085c480ff2c1c0b3807f04fd17de2fb866e973305bc1a84a1f8e82210223aca1f110902e658788b5152e2e62041cb09162e190423a80b9010522c667d8ec88eeb2c5c1b7848b0499105e21984168ee71dcc3ba87591ce51cee45a8bc28af72c3c2ef8a970e7615ec40b4269960e0c4c455804104d115ee58789b711622f642bd4381952e0e021c6c2af071934fe4a98b10887b0634436433d9342234c19e88e508792b5e27b8a85151a120458787dd15ad16f632b89af151d10f621e85bd128923de584818d11ed2e6e2e78ac094532c5444e8a290d3d1f7e5cd8c2a84d32c1c6d88a1b04d21f7a69ecd57189534de3808b128d3f1a7c58a4a19886a295452f842b143134d63258cb090c7218c4514d338046009400f8b150a5e2b623cfc25b0f6117962f28b148487090c3cf8b069a632c5c3828beb0e112d462e08b509a5f2a344738a5683df23745838a6b03dd055608a8b0510e2091c4d981549a5b2a346314d2b9b5236fa694cc3f185d1a962fd8a988cf719ec3524d279a0225845aa4d258c9a2f8c5434c7791ba34025e5cbcb1625319646e8c7697972f2c3268be3150d30364ae817097972f2c58180d7162e037406d8b1916260c643f08b190a6a098414c8b05162e26cc4b18ac119ca175c1dd8b0a97071bcc5c14bcb96062c5c58c80db01ba1f846328b030bd6037418c80d717962c0c06e8b1907aa2c5c06d87e118052f2e5818b1907aa2c4c6068b0513660eec2eb88dd14ca2f2a606cb1506b623744a98c0d1a013196585854f180130364d187da9797258458e49f9961e39943278c5c90af2c6412d882287772c1443883ba83df2c0c4d085c103de215c4fc48e9828e2a7a471c0711625219e42a88348bab2e742ea412195060482329c555105d18ae46e8553132d189646e875a88df2374606433394ca2f2a0c0c181043e08620d5cb050c4a171c0d586ec85df2c144d98b0910ce2c3c50e88110bbe23a4471862b0ca611bc14642ab92a63194588407180e20bbc174895f12c6254c58c851f0a6a2c42103c05504460872041cb0b031a00bc51b82ab009a0cca03fc07f0106081a632c95f12c6211a003cec91d960fcc0038d0490db21b45844b67858e2b02350c6a1160d06a6582862f10c2) (ReplayFast.packedGroup 6 0x1a8c0438dc695df2bbc2f044159616063420a4dc7962e1f843fb82889b672c4c58289b30bba15cc6d1cde102b9367e3358ac0971315cc5c44d4b8e921d2c56045dd960a198c2ee40ab84c202aa69fcb0b1b3619fc6a5496589ea135c0d843d7961e0f5c36b834912c9342640b8c969a0719bc63d4cf79606195c39a81ee997b072c27683931b151ac64d184fa86a7154449c83530d61315e7288b0f1cca193c62b49ad9b462f42493cdc71589134e72c89f8893f3d547ab8925093e1d0a156c4d3055918766cd861c90b332c465446bf924e2e7442c46bd8d7a2c5466e8cdb0d6a1afc35d8cf68fd326b44cc89968b93274c2e444419cb21b0a21fc441087e32f2361c7e91b3e304a219ccdd0d86336a0adc43302b50146028858693f739945878bad13f533f63a18ca89917135c27b86909837369431b8837186d156e5228b8b0d190e9e1d3855a976f36cc4018db0971700940118844948f046c08e85e6948b05440a985e6945b006400e884493f7193c61947bd82ba344c58944e596321ef42724859971608e23c6ce51188618e46094493933e28b21d0cebd1d8234243c6849307423b4c5ef88848d633d547ab855113f6291435843978fea0e5a1decb491f2a0ef20aec15d04a5139e0c184e685d3306c58142df85be0ba4681858690ab322c58748379a421d0a237cdb915810576589815d106e2c5c4e588dd14ca36e46f1415d9626254c0ae42fd950611ba0aec2fd160e20dc58b8b011626072c41b8b1705fa2c1c41d86eb1a82057402f8b0f09da25744b0885485fb2c0c0da815d05f9194e41d8a77176d0576329883716262c5c4e58a8302ba0cca329cb13161620dc58b8a4715f22c0c69f8859087210dc2108435106e2c5c5858ad5161e1ecc5888b03013e17143298b79023e33f2329ca650ca534fe5828c6c948f2c1c41d86eb10123504560477d96161ecc31387f50ef921664af8af9162214d428f483390b220ca329cb0b148e1ecc430865290ab2efc198828d064e273a41bcd3f16251c5641b88550fe21c526f8c8d30e6a25846ea49438cd220021e2cc410e6e250c1e285d5195134fe4af8af9154a14d469f415d82ba1d245604def96060c326f6c15d158137ae02f84f70f160d0a6d3cb071a72249c6d34ab39a022c4a17ec327060e238c12d82fc8f03017c0c78781042d1ba663f8b9e8b8b017c0c787810b89194e58a86e91452194c5594de986be221a6f3c7371d4d36066ab8d809bcb228c2f04de39a2a05745604de1970e2c4a3ecc25b00e21f626efcddd0cfe32e26eecc371add376e062846298df2a0c6374dd99882304a153cab9054d375e5c38b129bab29942fd8a54970f237460b406b80d60faa05ec0bd170d374e60a8d728f4f1e9c3564dd187ee0a3a6e7cbad13cd373676483fb1d95372e72c89829b8f175461b422f9d923b2c23a83fb07e608ba6e2cc3718fd1e9e3d388b09b870a744224da1831a13d41a149839aea3682372c6e50e211b864c186e094c729ec5318a5680f308d403c4a39960e1bac51c490d95062bb2484c909121a265a6e0cdc911c5342e5418d0a94a710d40db84bf14a5130e53684c29a17342c58b4d959a9a2c2455e83a51b2930465858d9d0b1618724f3c9e718212e7e2c58bb29407361c6c84537940614da447c5bf111d269e2a5854716451d5e5818131134d02065cf808081ab026c3ab404b960a03540254dbf960e13444e24cf5950633d26decabd161230dc6ca8dbb827a08e26dcc74914a936de111805500f135ce6958d8712252e4e4718564970339646b9458f851a0cc45c043098ada0c220d3c1a70b1d2b6e72d863894072b6c501447b962e11ec5c9847e9b6b06241ea8d1316252de658289b30cc621845bc4c2194ee2aec4cf8c2091d7035c4754daf9d923b2c2bc8c231322097a6a3c66f186a04f44f04b718a8a351a17bc2fb16e20bda6d6cb03116e035c18049399eaa29147ab4845908a24e26d5ccab1b3e1de26d4c2af178634ea6d3cc9118692af66a68abc9b47175461a4da1986630446cfc7591cdd366654c8b148a4f0c9c06d852699e72c1c1818cf29b2f06fc18182fc9b2b30dc4dc86369b1715cc21084c89a1713dc5468b09066e063402883428efb1c643be8a2a94732c1c53b86a0920f2c5459f8be889fb245c488890689b72c5c38484db14710abe1578c4b180e13f41c64cc38fba330c14743a19e5e3b043c68683162a3d1475e8d091a162d247aa8f57124a0e844958d8a86870d0c5844d939a861f721b5c36b1d792ace2a28ab30a451eb62df87ac9b2331fc5d98c2b1b1b162c6bc4d8b8a6e0f647694d899612017419680749b0b29fc6b586351a723314657831312ed360e5828cc50d5e0e926c0cc4b11060442669cc35110619ba660c7dd051e08b43884af396120cb45794c098b3e305a5a9cb0714ee3022339c6731981263660e831a87972d4c58343c187820f2c15b4989989a319a1e0c3c119a5215e58c857310ad0a9e153898d13120a4a6bfcd21136902ce2a7824b01651b3e42686ce9afb0e3461a4c098b7630226bdc96116251b4640186d09af3366c61a4d779616217c3224cd18b82268448044e789ce33426b7cb0b1b3a162c6a5cda5197125ae473896a9a7f34fc58941118222312c60384fd19212af66b58d57180e2f0c69d8c908c17182c588489f8c6e))) (q (q (ReplayFast.packedGroup 6 0xfce61989e7148a249a114cec91d9622141fd83f304511b963b18ebd0d061d7c3ca8b490e1e2f6c1bf8f5f0b861c0a16fcb070d5a0b7c37242c5858a301a3c3cab50f2d1da655a8f4e8ecb3b0c76c47639d821e1a3afcec11db118ee31d87648017002c3b247558c761d8a3a9c00b0ec51d463af87628e1f3e4c3a847039f261d4a36ccf950ea11b5e7ca87548da73e543a944e389c62c2235eca151915163e2c9858e82d700740b546bb8b2e1e4a35ac1530e1d0dd61ba8b0688772be421d452b804614aa1cbc3971615194e2108ba2887b10f458444c389a2130a06ac0d5162118de6d08b088c1b1eb458343c1821a2d4a1b4c369078117364af896282ab043408981548aef003c369456b873e15da156c56b0559038e1cf80e2840306e410041af8cd606ba1cfc2af0c6d0a8e1cf82a28ac32c3c46a8ec91d9615e4442847507ee087c3898937153e161c27b860c8a570064189816d012a139a287cb17162a094c32d44e7849614c461340bd962e13d405e44e5960e2c441898de901a910fe1af843e89a7376c55644a7879e1cb2237ca9f03ce2fa20fecb150ba205b42e681fd08c110c6582896f198e32c4588867101aa2d641af823887af0b1462543a186be0ada1b6ca651396337466d86b50d7a1aec55d884a83171f84506818b0a8a33921abc56f0f090d0e58b84310fed0b7e35687a50f4d0b1e72884d283eb1c440ca81f485672c3c4de86d6834b33d4587415d8f0635da041cb130926020c0ae81a518ca299446e84e5170e287c3a0843513a627546978b1718922ac458784f90f121e0c53e8a8b1a0206c44cd899913460c1c0388b11044e1904686818d0a9e0c9c12d820705662b2456b422796161ecc6f241a5834a287c0ae41a581062c4c0d2895f16320b920d2c15d01062c4c5858d1310be06944d986630c5e0c1c4a9895d12c22c44684883d0ae601c46d181390f922f140218246834b0694335815d16162c4c5e28ac0834b089c582805d0106016458b8b131a2610ac1838071065a23745c48b87034a34041c883d1176a268c1b68ac909ce27da113cb130106257c58c822716260b92113cb13161e16f4469895f163226bc0ae8b0b10a21ecc42f85730f7a25ac4398c0a82bb020c589815d044e257c58c895d12c20b1c16f80831626257c58c815d05c90b7e53288dd06622cdc52a8d151baa13dc21a8b17052a190468687f7031a153c4b287e5064e0ace58289b31bd61774649808b05650b1e5898227160a25844ae895f163226cc0ae8b0f11a60b1c5898b0f12ba25840ae8c8305bd0b1e532833114aa375421a85d9058e0f5a172c5730fb10b7e58989531622257c58c8b170856215a113c15d01062c4c11384e505be345c58b8d150e921d2c56042df91ba0cdc58789af12a6258448c8b11166e2c5c04384f7031a0d0c6f580570fc20f5c16387490e962b02163c8dd14ca29546ea89d50cd60b1c47a8d26844f020c0ae8b1309ca2f220aec08316262c2c68987b302ba0b94589822706ae06940ae8b1709ea2c4c1138b870106237402e8d13036201c419681471b122b3c16f8d0113460a144fb42e5960a1a645bc89b30cc6254c3178861060e17744ae8961162219cc0d88da30ae60d5c46e8b8706622c5c680807105ca33ec4d187c710da113c3ee818f15dd0d5e46e8a651a2a272c3a5846e85bf23743358669104e3752142c9a3013614d465f8b6e844f05745858b131a26020c0da84ed00b2089c4ae88dd170e1b640d28ab11a02268c03881471b122e244fb843707220f441ab42278106057402c81b500ba2c4c6898b17085623745c381a50ae62f1c5798b8918da34046da839106da268c16f41a59626254c588415d96161ecc5898d1301062c3c2de89af11a625840ae8b13161e25840d2895d190506964b78b13161e16f465886350106248c6a78d5718961d746958b0b12be3e544a98e9f11a625843278e650cfe002c6cd876509263b7c58b81a5094e2c4c6898572834b3d9c59b84f714f62a241138d3b071a30dc69f8da5073a1ddc2b78285198e19c463d89fb060e06c419685db1ca239644fc8ea71d660e820aecb050bba198c3f4805f02ba17644ae8b9b162e06940c7897919f60b941a141a596162c14430862f0cc61ecc249809f0ac22b4c4bd89730fe606a40d288a3113a1c0a23bc03f0ead0a164698961135e2c2c3d986630fd218bc430895d050a0cc438c88670a55089e58987351be211dc2dd81b1065a017c3298227089d129e0418b131a2631c223bc8d30e6a37c4335880e81072c1c41d86eb1a82237439a871101061dbc3b4850f0f76250a041cb0710761bac5898d411be62c1c39a883b0bc623743758d4114ee124c5898083139625744f18a79177e2a0423b8b0710762e843758d411626020c4ae8bbf064e1cd46f189cf158111de58289b30cc61fa4680896111f220cc4e5862b164a2ae45044083960e2e846f184a716222c4c2728b1708ee10ac6d980829bc72c4c2728b0f12a62c045888b170856257c42b4ba1960e20ec3758d41162637cc6f18b07161633645828b1310761cd43d986eb1a822bcc0c78ba1158137ce39a88dd12c237526f1cb07161633645828b13107601c437584e51a822c3c6f881cb0ae60cb445049cf80ba13b44e781ca8f27085c227818f0656277a351cb0b15861e4a23bcb1708ee) (ReplayFast.packedGroup 6 0x1f2401f828907aa0ce2114c7dd14820a3a10ec5e110de1234167403d81062c5401c8b07007a06d45888b17163234cc58284d11ab62a545898b0f135e2054183818506ea025c2de8a9b17f500f67b38039160e06c40418b15060e2f7c5888b171d662c64582832d16262c3c7328d3b14fe331c088875d0eaa25bc2948f451d3e3cc432785611dbe16f4658839f1ca219643b887770ade1dec34187950db20dfc36985c31ebe2f6c5a4889b18ae094c69f8af915d100e601c895f162500e601e8b1901062c5401c8421162214bc10e8af916321c7c2b9421d99b22c2a0fec769126a170c369851b06fd06ee4418d3c833b323c56041838da60dfa0aecea70101031e1178003045102f61c8895681632c1418640818ec63af43418765010100f65898039170e2c1458c8dee8073020c58a8b110072296c66c8b0b1632198c3df8b1715f22ba201cca5b15f22c640418b15162e2c4401c8ae904b500e60418b15160a2c4c39a8a6b11ba29543af805d16222c642978815018e268c680866b007204c456081d7017900e658988dd018e268c680866b16222d0c0418b1516321cd458b8a6b09f22c14585803d1cce3acc6cd8cc71ad619fc31d881514aa39445c38cb10a523d144b78f671dbe14bc74f8f31007202c411c83d70eba374c3b8815d0006007451683870ade2b040eb87ad0a1e1dec34187950db20dfc36985c31ebe2f6c5a4889b1866186c69f839f05b6296469c415d8e6a29ac46e8a550ebe020c58a8b13160a20ec58c8b1709f2017401e8b110a5e00e405880c713463404334866b051e060c0dd8cc10a1e0cb4176821c817b2c2c5898b271042335409640798222220c1eb40399626237406389a31a0219a43358083162a20ec40a8b050ebe0174535873514aa00e40998565072a1cb44ae81bb10a61c44021807880732c4c46e80c71622100c2028083162a2c6439a8b1714d613e4582875f00ba2c2c3d9803d1d66366c6638d6b0cfe18ec40a8c6b1ca22e1c658841b0a523d144b78f671dbe14bc74f8f31017a17b42aa85470a9600e41d4847f030622144a38d3902220e7c3ae8dd30a1e34fc3b882c4807302f42aa8b0500ba2c5c2b288a5064a00e4056810906de11cc0ae822b051d031e0418b1516321cd458b88dd14d613e4582875f007a3acc40a8b13170e25bc6638edf162214bc11f80c70162067404d8b10833b09c416a8b1516222c6429783e506c20fac7288d9b1ad62c2c33f863b196208e41eb875d162e374c3b8881500ba1cd446e8a6b09f2106c2948f451ece3a7c7988b13017a15542a581fd11ba29ac7658475033a267c0cb41fd858a34fc1cf856d03fa34e2162ce671626319c30d856f0ef61a0c3ca86d906fe1b4c2e18f5f17b62d2444d8c3304be0bb43be4271962e2c645528252833b1cd45358c6b11ba2c54297883b051e0a746a285bf1ab209c40cd819d0bf21c542378a8b1a0908fe582805d1622025c09883eb009e04b2063cb1317c6020c58a883b16321cd458b88dd14d613e43af8b0b0f6600f4759881518d639445c38edf162214bc063823f07d60f941af834905aa2c1402e8b15162e106c05e85ed051e155414e818308fe0ea42b288a5015a0424376815d1a8a11bc162434981062c545888b190a5e2c5c552825285ab00c416d42c58c1a084a11fc09b1621031e7338d9b198e35ac585867f0c761ecc582805d19622c640418b15162e106c2948f4512de3d9c588852f1d3e3cc4589834912f625c44be815d1d96353c31e82c5113e1d746e98d3f0ee2319c30d856f0ef61a0c3ca86d906fe1b4c2e18f5f17b62d2444d8c331cf628b41ca8039089102063ca8b49184900e658b85ed076e11fc0c1828f00722ab201ec73514d631ac46e8a550ebe020c58a8b13170e2c142638b17124206bc4888961135e205402e84f916322c4429782d5168610144d18d59132e13f4560804306c20a640408083162a2054582805d162214bc1d783ab007a2292040c41d07be020416d823e81032c1458c8083162a106c297832d05b615c429082ed0f9219b42a3844f0102031c45b43df96322a9461d8b4485ab1d7c39a8a6b18d62c6416a8b1101062c543d3891101062c5440a88dd14d62c4406a836107be240c49682da85ab2c4458b8083162a2c642978aa50f4e24440418b15102a23745358b1101aa0d841ef890305aa24b23d6cecb12e62c2c76586ad12ea1fcc51547a781360faa1d5c083162a20ec5858815160a017439a8b1711ba29ac27c841b075e0eac2b288a5026602b405e85ed08de155423f818f030606ec515840f0fea00140fa475f962e2c640418b1516221d7c57482528ebf3a7c587864f1cca020c58a8cc71ad62c4c5c38cb1160a25bc2638d4f0c7a0b143ae8b171ba61d5472887710eee15bc5888b190a5e3b7c7b387a7113e29ac39a88dd09f214a47a28f311d6639446a78e9f16222c2c6cd8d3f0cfe369462b87630d061e5436c837f0da6170c7af8bdb1692226c3af8ec91d9615e475e83f71d4e08e44fc8e5918f619c417688e91a711e9e58b8b19154a094a1c4cf37071111be58a841b0a5e34cc23743fd9622025c1fe83ea877b1dec44d868307791e961ad8aa68e071e1c61246318c621c0a1c4cf31162a1da449a85c30da60e2428dc51b0f2f1e743c385291e851e4e79b876887f73994587864f0eed)) (q (ReplayFast.packedGroup 6 0x3a7c01c8d3b14fe331c088875d1a561d545838923013e10d401e8b1101062c545898ceb08362c1402580b117ae353c6488c371a7e0e7421384291542237460b8e510cce15bc6cd8da5058225bc658867118f6372c72c802100722c1c0d8402196161ecc00c812d134634045f986690cd6100c2028edf00423d0c7b38f3108163acc4ae82211581012e01c8d3b14fe331c088875d0eaa020c58a809f162600f4675842708522c14550896f08363d0c21a8b0712463a7c5888f31018a021c5948c9b00ae259c01f88f119da353c0d98c91108a30dc32c80cd170e3b7c7598e5119621dc42b58ddf0cce15bc025801f16b622143bd86830f2a03447b38bf30db20dfc36985c31ebe2f6c5a4889b1866186c6598a831ccd034668089a30ba1012e58281b3066e1f7402583ad14a10336058803c818b00e4582809f162633ac58380c50a2e144463640c581062c5401c809f1d3e34ec53f8cc702221d746958b0512de2c4c583803d19d6106c5c38cb1073e34fc3aa839d086a2f5c6a789230ad62c2c33f8d9b0ce231ec3b9856f1dbe3d0c7b38f3117e6031400f802516b62214759877b0d061e5436c837f0da6170c7af8bdb1692226c7288dca818b00e45888083162a027c06280a5019a209c334866b018a00e45838083162a027c21a8b3f138a08fa066c083162a2c4c46e8d0113461f6a062c039160e06c2058c1ad1625029621f8b06813f2c4c67580a500722c1c589809f05c90296589809f00722c1c0418b1519d614ac0418039160e2c545888b13007a33ac29788dd15f208bc4b0895d066224fc53680a500722c1c0d840a5938a0dd204fc039160e2c440418b15016200f45898b0b0f662b540528663136631f4430862f03da1c6433980cd036a36fc27688dd0d76088c0628b0b014a2c4c05880cd007a31f456a87b3013e063c57940c58b8e06a4002828f012e051401c8b070cc60c1c0418b151626378406240cd961602944308b130cc602c43178673007a1ecc2e78c7d136600e45838b1101062c5446e8541060e2be41178dd7019a00e45838b1101062c540528b131bae150433188dd15f208bc18380d1012e04c406240d1814a198c585853d007a2c4c3d98039160e02c456a809f031e31f43ee8219065903362e380cd012e05144718a9b1a01033601e8b1300722c1c33183070a7a08ac3178ad501062c543ee828f0d7605a427b8cef111a258464f40c59a02205454d40a5814a257c58940a5807202c45828b0701062c5458c80c509a201640528b15162214bc5838023045e0fb41ea40a59632020c58a8039160e02c40628b11036a1344589803d16162c1402e82ad1b7e14bc3d9840f01a619ac3348319047e04ac5838b15036a134446e8c17003204b4201809708162574560858f053205bc211845f0d9a116c0528b6507ba033406840d380722c1458c8083162a2c1c05880c5162223745898c17055a14bc68089a301de006409680d315f2058a11fc03d16262c2c3d98039160e0a3c3ee8041099625742c741639622025c58384d1036a2c1402e806707d60d6c02783f907e2333c0b186cd16ca102c1a08aaa81df2c1c0da8dbf09a20dd2062c083162a2c4458c80391a7629fc66381110eba34ac582896f1b362c2c33f863b160e00f44918e9f1e622c4c7b388dd1dbe2e1c658839f1a7e36941ce8271018a19a4578823f17ae353c3388c7b0ee615bc077801f004634cc5ad88851e863acc3bd86830f2a1b641bf86d30b863d7c5ed8b49113639446e540ef960a2c4c0418039007a2c545888b070162237413880c50cd208fc2078e9f1a7629fc66381110eba34ac4b78b8719620e7c69f8d9b161619fc31d839d1b4a248c5788bd71a9e19c463d87730ade0c643358edf1ece01743d98f31059e006409684050806394472c8dcb0256102c16a84f5160e2c545c38019025a100c202805d08162574560833101de2cfc1588d5e85ab3acc4ae8ac11e860882167cb13010600e401e8b15160e237413880c50cd208fc189888684430cc42c7890d083e2cfc0b78e67136a1b347378221188212a40ae412b86322c2c56a834d02560cac05689df0dfa367a062c27100722c1c5888083162a2c4c46e8b190a5e34044d180c5162600e40418b1511ba09c401e89c514da24fc3a4874b15810316167835f08c603141f142cf96262e1c46e8d0100722c145838b1101062c544d1830717be27dc40a423f962a2714536893f0e96164c11f42c589ea1a02138c039160e06c211fcb15138a29b46dc8ac0845f2c4458a835f09a502c601e8b130162046458788b511ce26bc54186db197625842c98d4b11e6297a058cb1312be2c6401e8b13016206b658788b511ce26bc54186db034a06b458788e715062bb43a58ac0835b2da449f88f3121100f60418b1516262c5c01e841b12be2c6201ecb1312be2c440418b15162e2c64297803d1616153c57c8520807b00e4583808316222c5c58c8d33162a14bc46e8b13007a198c3d988610c5e0c1c29e881515f2340429089a308221fe40d68c17110e01ae0358b108457198c5838083162a0c1c29e8bde80d7025c0358a24807b2c5c0418b15162600f420d895f163104b60108b60807b2c4c4af8b05007a017401c8b071622020c58a8b1709ea2c64699852f16262e1c40a81b1060e0cb40558bdf045200840988cdf025a) (ReplayFast.packedGroup 6 0x1fcc30c82b30ba609bc4a241b396160c9c2a785a501ba00ec29a8520835b154449c8353164a21742c4419991aa224419a81a90bf5058e58880ab0bd60d6c06a404b962e2c3c46a8b130106008458381ad1626254c129808316262c3c096862f1a7229fc5838a6b11aa39444de8eb30042372474f804b0ba62e7446589370e2616fc53d8cd10566353c4808cb1115e0e3469e899f1332058c61b875d114619643aa8c4d0ee20fec62b856f0ec625844af897112f6265419a80d31d962cbc76f81a90dba226c4b486c516920c540cc83b50cbe035c17b8f671baa00e20d6cb0b04b62b8c4a9896112be257457c8b11066a272457481a90bf62c52025ce9f1622094c58980830c5e34e453f8b07162e2c3c46a864f1ca226f47328eb3004237244b0895f12ba2be40b18335035a15cc0528f6713923b7c65882af0eba1d5428a87770ade06a45608dd503ae2c54798852f1ba62ba45938c4d0e36315c3f987630d5a012a0d6c2531626020c3178b07162e2c3c46a8021154a14bc58a8305040a0c6406e80db09f61fa43c787e1133e3754281831103962f9459782f0835319843c7415d858e05720b1c7b70f6a307419a85d910d105263178b0f1d923b2c4b9897113162cbc43e86190ba60aca0a2ca050292126a096ca8916d503ce4de86610bb203ca095cb1308da2b02077c43508363662069c96d1991034653588dd1281030e29783d51549020e04189531625022e58b818d0a9e1904240808a813f2f441b58a708107020c582830c8107020c4af8b128107008404f8b05149a020c58a80c3039a3452066cb551121030e0108b05013e293404f8b170a9e2c145888087038a07243f08c00813f2c14010832d01ae027c1828464813f027c0418b15039a345204fc021160a0cb406b830508ca07240e281cd1d66030c76f856d0ae2027c7a28b171b92331c6b5887f1a7204443ae8d2b189a2ccc5838083162a299c3758f2f1ece3a7c588896f11ba13044fe8981196210d41cf8ac50ee615bc29a8c010136151c7288dcb019a00846e48b0510fe34e44b78cc7160e1bac533832d01ae11940e689fd19620e7c5628e511cb207240e283d51b362c2c5ae80d1196223746cd8b0b14ce035c4b78dc9016224446a78d591952010c4968237080636b2068ce671cde0f146208d4f15f62bf43b78dad00860c2a066cea701023d547ab837b13da1f2454d80c5808623fa061c021160a035c1968470813f0084582832d01ae027c182846481631cac69640a5822e2f3c560409f96263d147598edf01062c545878021039a34b46a78e9f1b92331c6b58b0510fe34e4088875d1a56313459983fb0ade39946cd8b0b160e299c3758f2f1ece25bc4fe8cb1073e2b146e787630d06394472c89f91d4e3af404087651eaa3d5c49287a3169224ac1ec8ca917b629c4653879d074d020e0108b05065a035c041830508c902361f783f51645020e0108b0510fe020c5838a6b11ba073449f40839626257c0108b05065a035c041830508c9020e04f8b1100422c5c20d852f1d66020c76f856d0ae22dfc2948f451ece3a7c6638d6b160a21fc69c81110eba1d54583896f1b9207140e48e5107aa237453585151ba62ba42908981189a2c2c6cd85470cce19fc2b7808d1d3e331c6b58021160a21fc69c81110eba1d546e48b171ca2145458881c503920f546e98c4d0cce15bc0418b7f15d22c2c33f852f083614842a38d9b039a2c1c53584c111ba260416b8eb31dbe15c42948f451ece035c4b784c71222353c6688cb1073e2b146e58e59014a310c75380811e6227d45bd408d9cce02c4658839f158a372c72c876301862c5c27a8b05065a035c7378c411cf639f45c58a2d079a0e6c1ca87e31486023466f85ed1799030e7538ebd01021d947988b4913de0ed43ca86d906fe1b4c2e18f5f18c229c40618ec91d9615e43a6898b1322097c61180a51a9e2e0c0f140b191ba2c1c08b89a112c2236c680820b190d02966588b11160a21fc69c80d712de331c6e48bd1195210c46b08d63046e08c44c2409f80422c1419680d7013e0c14232409f9d3e00846e48cc71ad62c1443f8d3902222c5c588808316fe07140e483d515d22ccc3ae8dd3189a0fec2b7852f083614842a38b07161e239c0e68a631d663b7c2b885291e8a3d9c19680d712de29ac26381591302353c5448c911ca2315c3b1809f1622044461b839f1ac2358c11b8cb1046226140528518813f2b1472c89f91d4e3af404087651e622d244f983b50f2a1b641bf86d30b863d7c6308a71013e213c4cf869c814b0d8406a409f960e22c442782df0f563522041c021160a035c196847080fb3cc41c440579e6207f458a40219626254c010404b913600f63418b4900733cc458a8b171e8a14a4381402181062c54589809f0ca600e45838083162a2c4c0108663007a237457c8c171a02268c0358814807b2c4c010866301062c54588803d19d614bc04f843500722c1c0258bd711ba2be402b807d00722c1c0d8407d814a2a9c680896112ba28f41988091167e1af459489c5052a016c1478ac1177e1164193816f17762ee202bc0210cc62c4c01e809f11ba10d441585851616218431787e91a02267c3fe404b961e0464469890d158100860418b15013e2c4c01e8ceb0852109c5828aa1009602c403e803d00962c1405881311726))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30cc728861a80372c4c4a9816316fe012c58b801b16160c9c1a18a37005e0bac06e803b0bd609cc0c3402f8042058c5bf801b16160c9c017830505f500be0b18b7f00362c5c58583270a9e06346498a3700960d0c5888573008e2c540418b1309ea0b5c5218297012223740e68b0714ce1bac58b898101de1a944ea808b0cc227fc69389a30061006e5888b0702c6020c58989b300962c5c27a862f12be006c1938343031a029418c82d901ae0bac06e80db179617ac68787e1087a27ac01782990c82017c042828f1a4e12444d1867d11ae2574560899305d20cd45fb40a59622006c0108327160e011c58a81630ae62dfc0418b131366012c052810b0ae6237458b818d06860c9c5338b7f136613d40e681c503920b5c521898101de0f5414b8091010e029c4e985fb13aa190468681550cc2203c5ee805f1536288c109410b85f60c544b088dd162a2c1c08587390e622b0200dc01b01062c1c18c8b1312ba058c2b98961066a23740238b150d4a299c52b82eb05c218bc3758c210fd2042c2dd880f0d8a347413a818f0232277c0a080aa80372c4c4ae8b070042058c2b98961066a020c3178b11008e2c5453386eb16fe26cc0258b1709ea23740528dd50332130408581130cc216cc2dd8729101e0c545ee87e90d8a017c4d18275023206cc5898b0702c615cc4ae8961066a011c58a88dd0216020c6ea86610fd2299c26086eb0b761b1413a8119136602940cc872902262f744d1880f00be0c542d98295162e03bc57c8b1116fe078400d8a4300962c5c5b6808302c623743f48047162a3084589895f0c5e299c4d984f503c6119c0f68b110a0a119c1098235045a1acc5538aa9033907b61098383046a1ea41248365133a21f445f876b0ab202ac1ae89de83c707146008b1083c3058c2b988dd01062c4c4d980a512c225740238b15160e0cd46ea8a6709821bac2dd86c504ea044c5ee89a30cc21fa40858315052a2c5c0778c210c5e2c445bf804b09ea006c521837108f6168c0c7855513be050405541b3897a2d7c35d89df0b8e08d411687a906ba1f1c386828f0c1e00141b281ab052506761ac828e82831f3435140f9936a30c2055c85d10ee2c92023c0ab008e2c2c0b18b7f162e2c4c0358b108157254c589406b92be2be457440479626254c58980830c5e2c5c20d81630ae615b42b88b7f1366012c27a8b110a5e011c0d88307015623744b0895f12ba2be425c8b2719ca151c035831905c217ac5e58d010c42176c1ad89a301d22a9c033828f128e350c35d820900be0cd44078dd480d72c440108307036221fc58b84f501060c7c5af89df031e01ac4d18403130a2f745b2848709aa1be435d82a308f501ae58888dd0a5e2c5c20d80f90cc2192c4b6806b03a2075c6ea8b3f13922e4448340f9831e2c5c27a84970b8e2a1c3c087c702821f741b7847a808f2c442978b170836058c5bf8b13008e257c57c8ce4808f011c589819d12c2257457c8b1106322c4c0b18b170ae6237468089a3160e0cd4170808314d6130407c85eb06b603520cecb110a5e2c4c0ce8af9164d067658b8b1316222be44b08b0702c615cc4ae8047010618bc5bf89b311ba02944e4819d06560b4c4ef818f03ae2b045ee82951346006c2bb88c50fb50676010816316fe0c1417d410b960e1a942dd85e281f30a640c48d1d10d1011e5838b110a5e2c5c20d81630ae62dfc0418b13136607340e281c905ae0bac1ea8b2711ba29ac052895f13021304672896112ba026c07c89a3147a006c02340f9960e2c4c317899717ba078436e81d70d46277c38d89a910ba21dc34787d30faa1c440fa869d04ea09b43708b24808f0d6c5214045898e399a00dc3230122271c07c80fd006201140858047003602ba0b1c16312a62c4a0b1caf904a62c4c5888b1712be14d45524149986a36ec669412b9e5e247a08ccac315a6112a025cb1301062c3c4de802111aa012c08c887902562c1c0a4832704b6169418c896109f6164c4798ae3175105265898b0b0c5e2b5430c819c82572a0c589802114d604ac585825b15c62584476404b96262c5c4a9895f15f22c440d98b150836300c58989531d3e3994587864f1ca200846e48b1715f2257c0d98b1508362c4429785210a9e2c2c33f804b10fe33146b58d9b0c7614543bb856f010618bc2aa8f3112ba258418381b1124623547598f6702922c5c57c8b1303662c544a9804b161e020c18c86b102c505262d28b5f01e6277c5608c1d03ae1be40a489c91a9e1dec69d831719221d746e98c37189a2b1462b82c711363a9c1c78ebd076600e20d9cb1312a62c4457c895d12be2584010804b060e06c443f8b1701062c3c4de8a6504a606cc2b98ae30856157410282f916e22c2c28e831106320cac079862f02f62b0460e85fb0dc6104443781f88367094c5898b170096254c5888af912be00840d98083161e2c4c4b0895d033234ec7b382530096299457c895f12a6008418381b111aa3acc317812d03c62c3c0418edf1622008443f8cc51ad6248c7a28b170632037406d8bcb0d6213ec3f487e11a9e267c69e8c91186e06b40f6853519c907b674f80211b9221fc6628d6b124634f43ae8659189a315c7328b0f0c9e39443aa85150eee15bc0b18ac51e5e05720f1c5a516be0c9c0798ac1183a17ec6ea882d03a2277c2f0839712f6) (ReplayFast.packedGroup 6 0xc1c5898b0b0c5e2b5405380e500ce2c544e5887f13662374532807b0ae6022c0108b1514ca2374041801b03620c1c5898b0b0c5e2b5405380e5139621fc4d9804b04aa098413180470d5600dc195885d10ee10dc3158d010d3e0d8447c842d06e634c438386fd0b8a293c5b3408b85e22ce419586f712c2022c6428a5e80f7019c58a8a6500422374017887f0106006c58981b1060e2c2c3178ad5014e03944e589b31056345468087e912c2268c4cf8c850156289c34f836101a9011e5898b0b0c5e26cc023406795f202940108b11005e2374297830703622c4c03d83270f3e09742d285710ada0c642f58d0106b6268c553806701d2364c104407b805e012c58881b1162601ec2b984ed09a2362c1c8895f197a2f8203dc0830036012c0108b11005e06c41838b13161618bc56a80a701ca3a7c6e4887f198a35ac0528d3b02221d746958c4d1666248c63e8d4f192230dc56287730ade366c5ef88dd0a5e26cc7598f671dbe02146588d0112be25844d18e511b9639643b1807b005e06c458988dd0106006c1838b0b0c5e2b5405380e51a02268c4e58d150c4a20ac540802116222c4c585802f0362020c00d80a715aa18bc05288dd0a5e0c1c43f89b31a021fa44b08c85133e21745af80ab114618ac3b583fd131e0fac55680d280f73cc434180e702d2087c0af820919de00fc49f8c8506562d7c03d80db0bd62ca422e40e79e6234ec74f8eb31626221444d8b4900ae3cdc5388ebd1d4e310c654813d09c90396585831912da2d7c37e89de81a7039c62a40a580422c4c00d80c714d623740418b131366006c58580a508da029c4b680d3014e2c4c4b0833481a724fc2b9895f01c9031e53588dd04b62b8c49f8731018d00be010802f04b62b8c5838b1300362374535893f0e721cc456040c781a21ce456040a792ba2c4a01dc52f191900be00d8b07161611b4589802f0ae6034439c8ac0805f006c0258b1111ba2c1c5358091161611b45898ad5010618bc63e802f06322be43f48d0112be25844ae8ac1066a21a406985bb127e017c27686bb0076267c5838a6b11ba2b544e586eb0666178c53c86c515022124451844b0f52154c153403b962a02942ae402f80362c445838a6b161611b458980a70076006c5898083161618bc56a825500422c1c53588dd08da26cc4e5895d130225b40638b1300362c1c585846d005e0a54560402f962214bc0418b13009626cc46e801b160e2c2c236895d15f229ac4e589810c5e2b5412a819304c60984594802f06b62a9c4b08891060a0cd406986ab16be20bc6a2837304da0d3a063ca29060a23ac5af817b105d029e58a852f014a25844af895d15f22b0419a855d168e1a22052c04b00362c2c2368b1315aa020c31782550326029414a8ac0814b098c1308b110a5e29ac46e846d16262b543178b2908fa0f54000835b154e258419a80d3127e35143558373070502460e581cd127d011e0bd8046811705ec5088a0b070606ac270869e808f2c545898b0b15aa18bc3ff882f0ff622b434f8267070500ee0108305040900be010847d060a081200dcb1312a6008400d8307036221fc0b18b7f01062c4c4d9804b162e13d4588802f06320b8406e80db0fc200ec0c6854f1a1e371c103829902b6061c693828f1346324c317895f179618dc4f5805f03d2022c248403b91ba00bc18c8b1302c6008468080831366372400d887f198a35ac4918b110ae6011c58a8b0b12be2f2c6a78d3d0eba34ac6268b3300962c5c27a82e10362176c31088850c5e3a7c7978edf1ece3d147598d250fd2267c72886670ade1dec341803b1962248c6b58d3d186e0e9420b8285117100ee5628dcb113600ea045c67d05d100ee5a48bdb0f3a1b641bf86d30b863d7c2a889390de202ac0bd402f8042372400d85a5064e21fc6628d6b01062c4c0b18573060e2c2c4b0803b1a7604443ae8d2b189a2ccc0238b1512be366c19581b1063e3a7c58889231e5e3b7c7b3856d0ae226cc0258b1709ea3d1475988dd14ca00bc58e8d4f192230dc56287730ade02146588e511b9639643b186830122016c01f86810116085c0c780a50806126c4ae8081183a3a9c2f08c430fe633f2052c5d1162102460108dc901062c4c759804b162e3d140b1857316fe15c42b68047162a3cbc00d8923060e21fc66281b1063e169419583271616258401d8d3b1ece00bc0488edf1d3e35ac088875d1a5631345998a6511ba2c746a78c91186e2b143b9856f1ca2372c3b18683136602146ea8b0b12be18bc5888f67064625745608c1d03a20e5c32289731d96226c5a48bdb0f3a1b641bf86d30b863d7c3d7849b0806271a048c95f0c5e2c443f08091031e06244ef83d50aaa14d42904091962a23746ea8b13161618bc58b84f50fc202445858b1700020dc41468c1d08f20744517409185120a64560408b9d662c4c1118225018e226c5a48bdb0f3a1b641bf86d30b863d7c5028143093502163258a868077237401081630ae6011c58a801b0b4a0c1c43f8f2f1ece020c589804b162e3d147598dc9005e37543988ac0805f0c9c585895f0c5e0cac74f8b11198a35ac0d889231dbe26cc089866102aa03cc5e78d270ce6171c6a782c51cce268c3e388291a7a21144428a050eba2ccc6958387189a15bc3bd86830f2a1b641bf86d30b863d7c5ed8b491136)) (q (ReplayFast.packedGroup 6 0xee58a81891632094c01d8af90cb500ee073818900962c4c58a8b0916062c5c4598a8502c6029c0b18b09162e039c0c48b1904a62c5459e88dd00762c1c535893e814f2c1451a819316122c1451a8871162e2a144598b1904a6029c32689b30d4e258421d818083272c1c53589610fd906060b881f680772c641298531014e1db418180e1119e00ec1e88ae682c72c4c4a98b1081cf2c4c5c38b0280972c540c48b1916263d9c7988d87195e027c6c7863501b2244c3aa8d4d16122c0c5858d9d1ade162c1258da5073a064c58b8f4301ce2c140c0816318f61dcc51a819d1d66068c6e48bd11cb635d46d589531d3e260c3b18edf0d062be44b0843b158214fc4ac86fb0b020d544be89711ca2399c2a18ecb0c721aa402541a396062e1c589419d9626254c58840e796122c540c48b0b03262c5c5428b13160606745c380e7160e1cac53588dd14ad039e1948b1915a2307c43280e101cd0676588895316250666733861a8327136458c418b9b0e308c5c58a2d108a22ac0c5418d9866279c5c58a2d11562eca0adcd4d02b62c220b1ccaf02c62c0a082cd87195e2c0c6208105148a17dc10a813d1b85062e09e834a8313257c589418794da068a0c0ccaf1b062c0a0a0c74114c229f4635411993ca36aa085cb091b0e331c5838d9b1a9a32bc69d838d03022c1404f8d8f1b4a2c2c5818c7b02322394219810a80ff01fc4a98b1282332c246c38d3b160e3534657838d0232027c6c78da518f6286c0a0417f960a05fc314857a830330d44dc8118818f361c657809f1b1e366c6d28d4d1612031c581417b9b0e32bc04f8d8f1b4a18d406c8913160632e41c281430bed058e5828cc50d5e17da0afccb91b1a0e120adcb071a721a5c6be415196122a5c37f84ee818f031c1d28bb3028710cc69440e587a20f4c519407f80fe2c3c5848143151a03943a08c628287050c58c80e516222c0c129815116262c143248b190ae62c3c584850d1616208c1778b1682a30394588814316322c2403f857304a62c3c589807102a22c6412985350e022be455241519616208c1948b171b2e2c045834119995e2c0c08c8c348287257c58941419b0e32bc04f8d8f1b4a2c0c0a0813b02a2155c0a141419b0e027c6c78da51a9a0e3458489e11a8e05020a1c2151a0505062bf8d2918f50466464866f1a8e054410a410b9b0e35345848c7b0c0a15fa072cb0f01ca01fc5848b131a5a258460640e783723282072cb0f1612042c58b811900fe042c5848b0f1622039458c84eb02820c540734141963215cc12988cf03aa074c0e1843717aa34dc5854119960a177c0d28b1282172c440728b190ae6094c29a8af9154903ce61f843308e9020e06380830dd226e407140e98f0e1e742e58f4481cf2c0c58385b70b8229dc46989a109d21b9c26e8651034d03964af8b1281a7085433740ab8a522c6a03fc07f160634945894083973e031a03fcb1500fe020c58c842116222be460140a5903e30f2041c95f162501fe5888b15161e2c24581807f0106034c0528b170ace23544868ac1162501fe581807f0156257c58940ab96262e1c7a28b171b9202aa069c8d5151a15042638b0702da1db42898b05065211ac3a380d315cd020e1228b0f11aa2c245468e9f0c9e39947288caf0c6a361c06c8755013e244c3b887770ade2c4458a85411b1e35342b48b071a7605b42fa83030eda1c941c68ac701061d0465a84c313e20d6c1af80e881072c3c5888dc9189a039c58a8b170a523d146e48b0f0ad22c1c181816d151a3d9c7288b110a823cc407284351496348c6c88edf155e020a074cae70f89039e4ec8569160e0c0c58a816d151a15045fc8c0f01ca06dc52481d907462c4a072cb15160e05b43488aeb036e2e3c52483a081a70d6c4f840ab9d3e32bc31a8d8701b2027c4898c4d18ae2c5475985291ece2c3c3278e651ca21d543b887770ade3cc46c78d4d1612131c5838d3b071a031c76f815c81073a7c041407f96162c3c46a8b09151a2c4458a85410dfe02ac2b489d915962c1c0b6830317f22eac57581b70e7a1d1467980d304a61a2c563807f03b21bba069c5011625031e6cd8da516162ecc5f88d9081572c2c5878b0916062c6426385b90156164c4b08b1281572c1c1818b1502da2354546869515d618040db8cf30d162fb458940a79632094c2a084f10eda06f40dc8b290385029657c8c14813f18d46d4401b80362c644af8b1280a3088c028408d953630e2028c32d00a1022e19a8616810739947598b131cb227ec73787630dca1a0c753879518821c3c5168a4706fe11d4318407d960e213c45882df0f56354a03dcd611ac608dc11c82310119019e21b843918bd012e79883bd113615f45a48d23145a01f461a8c41013d011e5338904807b2c5c58a85291e623d140408eb50cf21e145d2803c806f035c25e402f83760aba010cf670b85006e00d89531625006e57c8021005e00dc19385a501b603740258b111dbe096c5718f670036019c58a89cb0b963cbc43f8cc51ad606c44918083162626cc74f8eb31b92237453288c7018e1894632808512be20ac5d484d71a760c5c5408d4f030232c41b68e670eba2214259839f0eaa1964626839d18ce373c2b7876311361a0c5a487870db20dfc36985c31ebe2f6c7a1854f03161f8460040378106006c010802f0362) (ReplayFast.packedGroup 6 0x254c58940e195f2157204ec95f16250126585828d15fe1be42f040359626254c070803b160600d458381b100922e1c589404996322c1c1298303162600f46928888806b2c0c01a8b87162500d6581803d1d3e01245168e67195e18d46c3804b1ca2372428a87770ade2c5401d8b0f006a2c440708eb316262c641298b031dbe14a479880d9160a331c61f809d00f234947b3891300fe313406f8e591b9e39bc6208ea701023d145f1807481cf23745358cd081c3257c5894049809200f458140498092067458c404980922c0c5c38b1280933a7c65786351b0e03646e4803b006a2c3c27a8b11160a01740858d39055e2e544898c4d18ce15bc58a841b02323b7c58385411d662c4c196825301c23d9c7338f311606394453585c111ba2684692861b19a223fc1b0871d110a1dec3418049081a01d401c806b1692366c44d805713cd0126587804901cd042e196810a8233257c589410b84a62c542a0816d1a660c0c0d88ac70451039e673828e81c32c4401a8b15160a00ec5898b0f013a2e1c58140bd96062c1c4218cf6813b071c20d809d01c202f458f4091849e0cb40488b84817b0f5405e40df9b0e34e41578d8f160e038c1c58bb31436361c6c88bb301a7155c35f40c79cb23a9c4da8c5c806b2c4c01a8b03014f26cc0424035806a2c4a04ccd87198e04446c78d9b1b4a2c2c657863501b2244c5828b0319720e140a1866e80af361c66381111b1e36945828caf00ae2ecc6158005115630fc337409181c207242a4407f860625da03aca8701a219444ae8334806b2c0c5c3803b160a0cb401a840d0b362c6458b8b0311ba2a1c5e78d250ca202744ae859319e227241df8464806b2c0c5c3803480af04446c78caf160636945d98c2b176e034a01ac59b16322c1401d8b03006a0c0c69285a6806b2c0c4d0859b1632094c01d8b05065a2c542988b0f00ba2c1c2e08035009201fc3dc864d01be038416c8165062a2ca414481c30d0e07bc0008615162100d665786351b0e012c6e48e510a2a03646638d390222244c6268c671b1e2c0c58385c1134200ec582832d1dbe166c58c8b0f00ba3d0c58b8e671e62029c2c5809911e2340432a83190ca2049c091809d1d663d9c5358593012223b430089c909ee165c25b829f00ea00d474f8d9d110a15bc6d2877b17661a0c02b40a79cce39446e48caf0c6a361c06c8cc71a7204444898c4d0c36012c28a8c671b1e2c0c58385c11342166c58c825300762c141968edf161e01747a18b171e622c2c6cd8ad51b4a02644788d010caa0c64328834d013a3d9c0828a6b16a2164c47f809111da272425e84f7067612dc0fd831500ea113c0c78e9f0e0a211401a856f186607cc44282150f0a19bc75986831856015a04ec57312b502664d08b0f11ba29ac6928d010122334432a86510a92164c2b980e7168213dc1dc8075079d01fe3018af50249012e06c875480772c0c01d803d810a26cc589403b83122c54063803b15f2305201dcb13161200f43a38191018e2c6446e8b150a620274583818900762a344a98c5916220d6c04c403b8076031c58189a103222374680865503120274583803d1d662c2c6638b051b3605ec0858caf0c6a361c06c809f12261d541ce877305da372409f8e5b1aea36ac76f8f671612012c361807f0cf20604053407f962a2c640de81b91d66106c298816d0a523cc45888e9f0eda30047538ae7010201fc22e40998eda2b9a03fc4691e8900f65898b0b198e2c146cd817b013a042c65786351b0e036404f89130eaa0e743b98189018e394472c8d751b56064401d88dd1606268403f8b09170e34946808dc90caa194409f8c430f1a00f475389531d3d00f658c88dd1dbe2c5420d8f670a523cc404c8f67007a255408c40999622026475981870102164c7a241198b262b92063c95f1625029e65786351b0e036404f8b95122631346338e67198e2c1479880c7175a04643bd868300722d2444d8e511616331c5828d9b02f6399c30d80c7014d027604e8953162502760c88a6b16121cac58185c10076131c5828189162a01fc5888541032605b4181819d1632094c2b6841b11fa2c4c563809d1a4a268446e84c10c022d4466888ff14fa0d841058c4508c61c741b181e7088a0f3c45382fb0006104c46682a1129d06764af8b1283273a7c5848191098e399c34b8cc7160a3d9c58a81890a523cc46c38caf013e363c31a80d912261d546a68b031a720e3463f815f073a319c2b7819316263acc76f8b8701ce37247a28d91175a279c3b180810d063a9c01c89c1169229cc079889a8327257c5894191962600ec2b9895f163106265818189010a26cc5894189961200ec58b8ba7163215cc0738b0716062c140c48163162506265d38b19161200ec2b98b031616041458940579e622c546e78e59113639bc5a4805717b63cdc3ce8a710db23af41bf8ea70da631042e18a2d1939060630385930d2a1cf40c8416391ba26845c38d251a02316c32a86510e8e04a62c98694820b2c5c54288dd134222cc68086550ca2164c62840e78e56034204ccb0706062c540b6854108b60d7c3e280e701321fac16e8277009a04a2053c0a7088100ee01d8b151ae22c6421082ab1625031e6c38caf013e363c6cd8da5018e2c2a073cb15160e05b424c40c79856031c0ad40a79cb2012e7338e6f0209))) (q (q (ReplayFast.packedGroup 6 0x5aa0cec8df035103be21580ee8327334c2fb4191822a0f020c4c079113d038e03c8d4f074a227c0718b08830f2e541fd40e398fe220c071405180a22c22004ca8b0011060629a8a7507a62a920bdcbc512c231cc4d988710c9618bc6808ac10bae19ec323416385fe313a0aec9a118ed052629a824b19ca02cc07740f381e60a320a1c1711a5d04fe5468171194904ae5858329162e2c24408894b082a07146e341279ac2358c11e8608818f031c1a5408b94ce022a03cc079013d029646480a5161d04962e0884d14d61cac35a4123978a2b0208cc4d10832270a01ac0351625045e501892301bd02ae055812a81e71be42c14035806a094c4af8b1881cf1bc45028a4714362f4a070cd9b029100d6589803512be2c6201dcb8b0075031e0638c2281330e7c6d2408194e2338c05e4047946a111a01ac03512be2c4a01ac047161e2c0c01a85bd162501fe4ea8db880732b5437f885f15ed00d60238b0f006a2c0c01c8b13135e2f3c08b8ac08073020401c85731626254c57c8c6880732c0c01a8047161e020404c8dc91ece235476f8513160a331c58989531a4a25844d78b1115f225745e7852f051a3acc07084c7151a05c42d08d3b196a31bc2908b1713d214a4699807f007103860238b1316062c3c69288d50a262c1403f8b08813302642b980e115f21572070c60b1625026646a8a650a262c1458989af1a4a25845e78b1d00fe2c22040c03516062c544d08081008e2c3c4698b03134213fc5828b1501c215cc0738b13135e34944b08bcf1baa06dc62d4081960e21342e08081013101460d8805081cf2c0c0238b0f006a234c58a89a109fe2c145858b131a4a034c03f8b0881c3011c58788d31606268427f8b0501c22b443268d01162503860238b0f006a2c2c5818b151626234c4d084ff160a349463a80d3978a16e456040cd91aa3572023c04712a62c4a063cb8b1859011e023895f1625011e063804716222c0c06980e1019a2c4a070cb1511c22c4c1e883d301c2142451940e19606268446e8d00819b2c0c06980c7006a033405b8047037e14244d088dd1a01034e0238572819b031c581804716122c4c46e89a1182e340432685731129031e063895f1625031e02380c7162a15cc5888af90ab9031e46e8b03006a031c0668b130caa2c2c5e28ac0819b2c0c4d08d011625031e5818047018e15cc5848b13014e349444b40c796062e1c58940b78d9e2c1a023c0471625026658385c1109a28e42c8833481032c0c30980b6808f257c58189a111ba340432a8035018e020458180a7160a3494023809901a6011c0668b03014e34940408b0516222c5457483d107a62b9c62d40d382c62c5a063c11715810266582807f1611020658189a111ba340432a80350132011c6e48e511b3632bc31a8035161619fc31d85151606268446e8d010ca219540538cc7160a349476f8b11019a2c542978f311ece3a7c06980e1020a106c2948d331d6604a47a2807f1a9a027c3ae8d73189a199c2b780391a7621342e08a6b0d6a131c59d8b511cce0d8410a861b165a36541d283f3091a2b14063808081c3011c58180a7160a349403f8b088133045c56040399d3e39446cd8caf0c6a2c2c33f863b0a2a027c3ae8d73189a199c2b78d4d1e8a3cc4581838d1b7a2b1472c8dcb013202043418ea700722d745a4889b1d923b2c2bc80f31322278465440d39606268446e8d010caa034c39e8ac081a7011c58180a7160a349403f8b08819b299458180cd134223746808a550caa19442fd40cd94ca2c0c0668b090e8a268446e80d31a01033601a8b03019a029c58140cd934223744b08d010caa17ec0708b07022e17fc06640e1808e2c0c5828d2500fd011e5898b87160500d6589803514ca011c58180a7170e34944d088dd160a01fc68084eb16121954069c651163902f63a78ae0813b0de43b240999d661d8a048c2911b3501d64718bbc8097200c48d4047808e2c0c58385c1006a15cc4d088dd0b22012c32a86510bf62722025c8dd160626846808b12808f00d45838b030b82011c58889a519f1011e023804b0a6a2be45524047817a00d45838b030b82011c4d28cf8808f00d458b804b16062c4403a864d160e29dc2e089a10caa19442c88335051a0a6436f86a115be13cc1028b09008e12fc0ea8b8480eb2c0c4d08b1311ba340202bca1b01a5012e4af8b12807b1cbc5ec8610807728b44058a00806b00d401e8b02806b2c0c01a8b87162500d601a8953162500d665786351b0e012c7288dc90a2a00ec5828b15013a14a401a8f3116062c4474f80751e8a024458c82531dbe2c4c75980e11ece34944b0806b12ba01fc6cd8b071a7229ac07383350132015c26086671b9624442b7815c82172444480409192be2c4a03acb05006a00ec581809100ea257c58940759632094c2b98b131a4a26bc03f8075160d02465888b05013a00ec58a8091162200ec582832d162a02741278035021600ec58280351606256c3268a8f135e2c4a085ca8311aa27645a08b070362303c2a48ca3171d024658c841b0121030658a84d508b6118406084a3051d027601a8b0311a6268427f809d160600d44698c171625027604e8b1902160c0c01d8b051606169c6928b128217042c583809d1632094c58a8035162e2c440708a8314d623b44b08b1281c32c642b980e08217) (ReplayFast.packedGroup 6 0x6ac10b889b015629c475e822512a63a7a05bc2dd19622994585867f12a63a7c7288d9b0016145433388dd16163b7c6e581b3016e027475e80ab14e202047648ecb0af20b8c6e686ad1322097c0938ca91846399c49b8b7a821f2c2458b8bcb030103ee09c80fa816f366c5858e51044a30c46bf8ca880fb216c6aa40479a9a2c2c33f8d9b001614545848bc518ca274c16e8cb104ea027c6b98c4d0cce29940048b071a720b0434b84c70e5630840238e6700fa30a430d8bb3125206ac087826116122c1c34b8b05198e25bc05b410f92523b7c0c4889b015629c475e822512a63a7a069c01b16122f2c0038b19162e106c072407d960e1ab403e8a3f1705001e00d8b09162a001c58988410e7a1d14560408d950a1892003cb151626006c5848b17000e2c3c04682d918ca34b44e9896102e102365898007161e254c74f88d30c9e399400d8b0917963d147978b151b92394476f8d4d1616366c33f800b0a2a1ddc0468307021e1c4c069813b19622c1404f827512de2ed46b982d70de231345d9821282772c3c4698961135e25445e286d5115e2f7447a8246821f006c5848bcb011a2c642b9837c811b001c587801b16122f2c58b8b19160e131c21580e4800f006c5848b17162a2c64003825b05b2319421a8af90a6a3392003c01b16122f2c58a8dc9162635345858d9b021e31945e289d305ba32c404f82751ae631340bd8307000e18bc4d9887112da258456081a9048d001e589800712a63a7a003cb1916262c5c7a2801b16122f2c6cd8b0b0cfe043c58a8bc518ca274c16e8cb11ca237246a6800b0a2a09d404f8d73189a199c0bd8cc70c7a2c144b7809917662e0475981810ada15c45bf8307176a3b7c6e58263000e24a47338961027d001e58c896f162a2c245e28c6513a60b74658853501363d147978edf1a9a0ac458c853501362c545e28c6513a60b74532800911ba3cbc76f8c210e56312453e80071716059c09d829d1706097c20789ed011a1d5a158cd3b195223243d1816703dd098e0d98f2f162a2b6c112809d1d7a02ac538857908ea281452381ee8353175c02181390f91001e0d98f45162e07f40f78c310156125475e800714e1059e4da82d302ce0b0c14141819632094c0fd83d1030105ee728801b1a9a19fc00585150cce2c545848bc514ca2c4c00488dd160e34e4610872b098e31247338a7d0c3601f41308e5100362c242638e670cfe1a5c5898b15178a31944e982dd1962027c0238c29176624a47a28d4d160a331c4b78671042e06a4759817a84c31ca4560417b9dbe226c0558a711d7a0acc4a98e9e821f2c2c00d8b0917962c64158801b16122c4c2b98b15178a05ec16f82f50e46098413182e5060e043c66780430002258412342e582aa2b02158cb190ae62c5c21582b11609039658c8573060a300c12980e485bf2c545e28b070e522b0216ecc8902b90b6e346859c834b06940d38d2111921d0a16ccb190856215a033c5731806094c03342d7998e2af46a68b090c7a026604c89b918510a8e15188c918510b5658c825b10450b4e4da803b1402059c29d8282808f25746a68047161107ee58c853504a62a92023c38d192232c46638961008d02de6cd8b0b1a9a2c2469c80b710b1054e0a9813b023a21c40fd42cf84a61c8a163c5bf1999085e6ec821703110b163a38b568583223c58340a59a9a2c2404f8abd1a7a32c40528cc685630ac458c42bf962a0b8c6e683d9164613542d642b39862085c11240e581ca0bca158c52d04a607540e981c2854f2af46a68b09160e34e434b8c9118510a866628d391922369c15042a3998a044460d8b04854333145828c35106e064a12ecb8b148a09744d6429f886a2734423417f9612217c5878a9702fd0a6613a8752850b2dd43a94275805e2dd2139c1ed16e907360d881cc84e33714137cb9f1af230aa12ecb8b145a22aa0fec89b013a19e40fe40ab969202aa127c9b10ac50926618889b045102ae1da80aa81732c3c4d780b8847f14bc20d8baf08d2148211aca71045f1e1c3c9822e844324a40f741bb986606ec3418c310306027475e848f169215e4110422f838a0764116c6d306fd07be6ec81bb03061a0c74f87950cf207ba115c16d09cd08a65a48ebd076a088653880ab8156088458a422595b6379a110cf310041087e22184550a3d00863c98797038a0dfc36981d9004214a47a1891e842f2e2c52282be80c31cf40308170842b18d403c875d146236741c580991bba15d465c42138c36081e49481839bb230c40dc809d030507f674f8c30839b073454c8b0683f721f414986f30fdd03ce2fd80f283c73d6c0f141b99d6606e2079caff01e507e63e08d2683ef335c44d81838d062d240c141f5969202f405540df813a037a055cc610f3a07141bf86d303b202ac01041f38f2a07be44d81c501bf2d240f7837e8107361c04180de83072f6c3c381e103b2060a0f7cbdb03b21b4a017c635005e027a0f6cabd1ad63602010cf610041078e7b0861e83c33d7c36b41d99ebe00820e3ce5b1ae907167b386d8837732ac3b141b98ef21d8a0d9c56f0ec506b6655877a83571de43bd41a98ef21e120d3c39f0cb1069661b865883131cdc60940c7818e31e2041c1890105068e0d68b0480731ecc01c40079b9a001a08bc189022d030e0618b1882d72bfc2c74025804a)) (q (ReplayFast.packedGroup 6 0x29b45c683e107b608fa040ce9f1b9606cc3418bb50a5221ec69d80810c9e26bc45a81fd186224bc5a48ebd08ea08d2040cf311dbe39446e4801b1a9a2c2c33f8d9b001614545848b13007631f46638273157a35cc6268667000e3acc6e581b30d060c1c58280d7176a32c458c8d330a5225bc2978e67030215c42b680811ac2348411e840f13ee1f2420181f103d21cca040ce511dbe19c465482b3013a3af45a4822f14e236bc040407d9e8604144598cb1176a0b1416b893f196a2ecc5c0807d14da2c245428ad50dfe39446a6892915b6399c65488b513a224545f3829b09b6236203eceb319623b7c03e857d0236291c0dd89531d3d029658780b910aa1864052801b1612141c6bd8592814b2c1c05280b70c5a1edc18d40b7961e137c4ae8c46814b006c5848c7d160a035c2b982ce81332e046a68b091b96060c0dc8b8b148a1a0c61687950ce2071415980de80fb07bc5c58d4d161207bc5238a4508ea30b40d586710d06085c0f9406d92c2057432a81290e7a2b02026c01b161231f458280d70ae60b3a023c8dd00362c24589803b18fa2c1406b8b19000e2c1c43d82e701c900ee58c800716262c5c01d825b00d500ee0038b171d6614a400d8b0917963d146e48b191626394476f8d4d1616366c33f800b0a2a00ec5878e650c9e234c4a987771d3e034c2638713151a2c1c69d830714fe02945ba8d73189a315c0d9804700362c2c01d8b0f16262c240698bc51a5a1d1456040479e621a0c3ca81c506fe1b4c0b6818103b215c42b68bdb1692226c1718dcd08ea010411d81ff04121d1c261403b9ca2372400d8d4d161619fc6cd800b0a2a001c58b8eb31632106c2948b0917963d142978b131dbe034c0238f3100fa0c1c699804d136602144a98cb11d3e027c13a8d73189a199c03682531766026c0b68181050615c42b6803b19ba336c09e814f117205345fa80c1021d00ee04c8cc5176a202c05b801b1612131c0cc8b19162e006c5848bcb030215b42b8816d1a660c1c7988eb3083614a47a2852f176a00ec4058c3303661a0c3ca81c506fe1b4c0ec8bdb1692226c2bc82e3110a030407d40b79a760e346148d611ac6348411e8243130a27da036cdc900363534585867f1b36002c28a8cb104ea027c6b98c4d0cce2c5c58c8d33060e3cc4759841b0a522c245e58f450a5e2e046e581b30d061e540e2837f0da607645ed8b49113602747648ecb0af20b8c6e682251316264411c868d04be060c4948e67098e34ec6548cc5176a026c129816d03020a0c52580c10ae215b407d404d808e2c5c58c801b162637247a280070a523acc0698f3100fa34cc18388dd161619fc6cd8b09179614bc6a68b05198e25bc55e80b71a76324408e8253176630a416b8d611ac608f461682391962026c0b681810506090c02682cd00da26840ae86750ae215b43908127130a25342048137020629b41e4803f04fe320208ec01b1a9a331c05b8d3b1ca23724585867f1b36002c28a8273157a35cc6268667160a25bc0238b1716322c4c7a280070a523acc0698f3100fa34cc1838b090a5e3b7c08e892915b6399c4a98e9f1b9606cc3418795038a0dfc36981d917b62d2444d8ecb0af208e4654809b04a605b41418cb10ff216e44ae897312ea263208ecdc9003635346638273157a35cc6268e5117022c2c33f8d9b001614543338047162e2c4c7a280070a523acc0698f311dbe07bc5168a470eb211d40d586830f2a07141bf86d303b22f6c5a4889b13ce254c74f4099813e353458483a50131043e1648b2281f70b0c59140b780362c144b78b131b923d140038b170a523acc06980471e6201f418388dd161619fc6cd8b0917962c642978a6b0c0202dc1298bb305ae32c404d816d050626840ae8b3b0caa1fe41b0820b188a0b7460e81e703ae354423240b79b92006c6a68cc704e62af46b98c4d1ca2034c58484c71cce186c585867f1b36002c28a8667160a011c58b8b1916263d1400385291d663cc403e8d331dbe24a40f7803b945a2bf457d830700362c245e58b17163214bc04d825302da060414185710ada00ec405816702c604d409281e5060101f67288d4d161619fc6cd800b0a2a3b7c5848b071a721a5c2638a6b14fe34f473382c116ea35cc62686670c3601f44d9808512a632c474f838d18522ecc4948dcb03de06e4516868308ea07ca03ecb09160e131c7338e511a9a34e453f86971a7a2dd46b98c4d0c362c2c33f8d9b001614543338a6b05823b7c66382a719222ecc49481ef171628b423a81ab0d061e540e2837f0da607645ed8b4911360fcc4a98e9e808f034c5858eb300362c245e58f451b922c4c7288c65178a274c16e8047060e01f44d9862f10e225b469389a312c22b0412385d7008603ea03ec01b1ca22c4c6e48f45000e3acc0698b0918ca27bc02383071a9a2c2c33f8d9b001614545e289d305ba32c413a809f1ae6313433389f517962c642978edf160a331c4b78bb505ae2ecc5c0810f16fe15c42b680b71a9a2c245858bc518ca274c16e8cb104ea027c6b98c4d1ca2011c33f8d9b001614543338a650012237476f84c70e5630845c18e67189224a453e89531d3e372c0d9809b16f6059c1a28c3103fa3af40558a710d5a22c43cd819b00f902de69d80b716162c244948e6712c204fa05bc0b7023a232423a86711952) (ReplayFast.packedGroup 6 0x2c642b9800704b6002c57c855c80170024000801b1612287c58a40099632001c12d8b13162e01ac00d8b090002001c58b82d90e822c4c5c388dd162a319462485c9020e29944ea8ab11a02268c0048b190a9e026c0b089bb180100265838191079620ec5df87671069001e00d8b091626000400388dd16162b543d98633049e1d04012801b16122c4c58580070002214442f8741118200e4629862716622a14004800b11ba2b543d986330fe21bfc1278185008e30646808709107e26642ca402582822f5c49f8af114d209ac680400b80362c24000800716162c1c10d850680132c2c56a87b30c661bfc12787c310be214458a895d092614e440b859f15822ac464b8d010b6a1f443e789990072089c44e8a6f0bc9001e58b801b16120004585885f0f662c6458988dd0e820024003803b0a5e011c0a0800b0cc618bc64a87e915f220fc4518b270e31002e58b80070076011c7598b19083614bc1838e5100363534585867f1b36002c0008b13170e32c413a809f1ae61dc4584874111ba217c3d98071160a331c4b78bb505ae32e433380811ca2006c6a68b0b0cfe366c005800116262e1c6588275013e35cc3b88b0512de0b5c65c8667000e0c1c0388bb5162e00ec0238eb31632106c294852f16121d0446e8f4510be1ecc4288edf100229ac26388d10cd619a45878e671baa186c7988d33004a094c04d816d05061fe440585e10092063c105820100da15c42b6804d057e0b0c1ec404d835a1a0c3ca81c506fe1b4c0ec8bdb1692226c6198e9f133630e402640819a7602041298c7b0ce2358c690823d02da222c3fc85e1031e1d841008c4918d601b469988d90ae215b467f89f68103214458587b310be2c5c58c841b010239445c0808502822c5c58c841b161600243a08f4510be1ecc4288e511dbe2f142498d6d0b922c3c7338ab112a6009449488671d3e376461881fd116206cc11440859e622c5c58c841b0a5214bc3a08f451dbe07bc4948e6712a62a342618e9f0b5230cc1ec81f68103193c0128b0e80db2ed458c8d33013614bc0b682831016106c168851d0186152c01f804d8eae1f2406088b6804b2c2c5238024808f2c6429780011626006c5848b0b10be1ecc4288573008e04641c9839115f22df2023c8dd16162c3c38989af151a2be44498b2710dd00ee003830700362c2c0008b13161200243a088dd10be1ecc0388b1514ca2f14249803b1626006c0008b1511ba2c642b98b090e82299450c82aa8077050463585c91562219c68089991146089c592877f15860c6c31687d71061001e728801b1a9a2c2c33f8d9b001600045898b87196209d404f8d730ee22c243a088dd1e8a2c5c42f87b310a22c6476f8b071a721a5c66c8a6b01de0e346148b05198e0b046ef896f0cce19c463d8b81000e2c5479885291d6600ec58c8b1700362c24589800111ba2c1c0038b150a5e1d04077825315f22d2a01dc4c7161e399c49481ef004b29144da85e710fa0872003cb0b10be1ecc58388010cd6048a000c0470076001c6e48b191626394476f801b1a9a2c24542804d160e34ec03686251e6200045828cc51366021455e8c9112a632c474f80251b3a0a8c3ef807d1e86021c00d8b091626001c01d8047009a2a1446e8b0700da189458c8001160a01f47a18e511b9234ec6a68cc519222af44d98085196209cc0d28c4d12a63a7c0128d9d05461f7c6e582850a2a199c7988edf12522b6c73388b50e7625842ef892f12623acc0d9868301020c6406e8c0d0d090206183809b163214bc12d816d05060aec6588dc9010215c42b680971d923b2c17183f7024e0b6a04bc1f31eaa3d5c252857d09562cd4385408790ea006c5848d3b1a9a324455e8273034a31346e58b81050a14543338b070372021c7598f551eae28ec25683d9136a0922043cb091a9a324455e8273034a31345c082850a2a199c0c1855b0131020658c825b0b56281c52981bd12fd01f658c825b00d500967288dc9003635345848b131632001c01d8047009a2c1c46e806d0002331455e82850a2a2c1469d8c91136602146588273034a313433389531d3e2a143128f31060e096c76f8ad50c5e05540128b1904b601aa012cf43116630740a98b970fea179c0128b8100fa399c4948eb3037501f630c873a804b01f4012874280fb353458484b31a461e844f08005012e08aa000ca850c4a0c1c46e852f01ae0ca4043879108ca275c2b8856d0e8e294c000835b0d2a118c4f889dd02d2077c16e87c90942103a036cb1904b614bc2108af91695013646e8b1904b614bc43d82e715f22d2a023c03b16262c2c56a8b1900362c2446e80a50076006c5848a8511ba39446e48d4d161619fc6cd800b0a2a2c4c63e8cc704e62af46b98c4d0cce2c1406b896f15aa1bfc58c80070a5e011c183804d0c4a21ec7988d3b00fa006c58488dd00762c4c58c8007008e013443d8d3b150a189463e8b0512de331c585867f1b363724728806d19620b5c040830701ae2ed46588b191a6625bc2978dc91a9a32a46b08d21047a08e44fb816d03021d5c20284030ae207c4399408197662b6c01d801b16122a145898b19000e011c02686251e623b7c7288dc91a9a2c2c33f8d9b0016145463e8cc704e62af46b98c4d0cce3acc58280d711ba0c1c0368081176a2c6420d8ad50dfe14bc4aa82c5127e)))) (q (q (q (ReplayFast.packedGroup 6 0x145898697173a348c6b0825304fa02a405c803504a6022c06840b9962e04ac2f684f506de106c3138d6508f6093405c818f14561192063c06f160a248c5838081006a031c6888a831632094c0458158818f017403c8b1106be150401a809b1626358c6b08231046e2c5c57c895f154e0f940fd8b1907ea15c44c2407992a62c4a037c2371ac63584118803500ba2c4c0378953162501be588854106be01e41298af9154e03541fa89a3130a23740378d0080f32c4c4af8b1880df15c403c405d9626027c01a8923160e2e746b18d61103a08c411b82390baa0a0458580c11632031c04f8b190a62025459582cd060a094c0348053161a1cfc58980d700de035c1968b190a62094c02e812f0812102c591856d0612072457c848880df0c84588832301962c3c4d788e70536029c242806f0d261ac2065cb2107aa1e9404b40c7960a26cc3178953013e14c4182825300d20a04585809515f223745898aa707d62c9c1b089a304da22f2060c95f162502e6106820f08fd028e58b84f50ee9022e39a81c1006d021e4af8b18810b2c4c2b982aa806f0c1401b40818102254c589408195f202040e58b11010a2c6460181fb04a614d421084370872148c01a8b11013e094c4918d21060a2a742f5827d02e6204c45080cb02ea0cbc299844c810b257c58940818ae62c644af8b1280f7027c6c38cc503da1b040428c2b12460a82033c1c10e4e0bca031cd87017101366158bb3010219ba00ac00d002a018a00bc035002e2c444a98b12802f0134033830d16122c3c2b9807b0ae6004400b843719d22e1203dc6b7161601ec043842b0e022c4a043caf9108d01ee4af8b1280f30c643318a1680eb0c1403a890e80cf019c4af8b1280cf019c5e08b1080cf2c3c58289b7009a01ec58485df006a019c2b982d500f22c5a033cb0b010e2c245828871006a2c3c2ef838102a205fc57c874700ce2c1a043cb1708562c4c2ee886b01c901ee04f853504a601340e58b0f160a26dc2b988e7006a026c1828d0700f615cc06e8af9169901ee50b88130fce32643318b0b15f21ac40fd8523108e035458b8555086a0484061407996122c3c4738b05143a2c4a026c04d12a62c4a026ca65161e239c0268b091a5e18043a285fb12c22c4a026caf9161e03347a28b170c9e394401a8001060a2c44670809b153a14d40608dc904a6361c4738e651dbe00e406b80dd06322c1466287e1009a1ac45fe85131ad603541f4899f16de32c406c845700d222e411c80791e5e244c0c38c4d0c362c4c759895f179633946a780e316160214096862f1252068c0f74039962600d41298305161e01ec6a78d2f0e8e00e4444407b961e193c7328e511b9200d400082531b0a361c06c87550a2a1ddc18282050ada15c40668f45162e2c44670809b04fa2a7429a8e9f11ce3b7c03d8b0f135e03347a28b170c9e394401a80011622026c74f83051b0e239c7328edf06c2115c7978087006a2a3c4d086750a99021e658802f1226313430d80c30806268c680895f0a9a25744b0804303421f240458053014605145838d3b0306248c1c68929010e09ba03dc0d5154e019451e840300f634044af895d12c234f44898c4d0c36031c44e80d3161e03347a28b170c9e394401a800101360c146c38e650086068433a87c9011632c40518145160e34ec499838d1e5e021c137820681a7240449b80a9019e10d44ea89f513da339475982dd12da3cbc7ab8d9b03de32c431e86c104de24a2063c95d11ce340401a830516f615340cb89310342055c0548a5513022b040cf80c708c9033e4ae8035060a29544c0819f02f2119456080c783a20cac19385e081870fa401880691441030601a800104a60c1458788e70182254c58940c1962214d404d8ce101822c4c038896114ca01fc30b89d30bf62ac46808af9134603541f4836100d202fc1478211006103063a5874915822c4a05ccc3104ba011a05bcb05161618bc05b85fd0a1502de5828b0b0c5e17f466540a9857a012c58540a58ff624ec14986f50da1015e6e280568143028406580cf1645027e000803481332b34589409784a22a8c144400982222c246a686970011023e4d08a9a810f361c3608dc51b362afc0934085998a2c146c3827117660e94040cbb7137d015e6c38cb900ae057a03ec2af0d82361c000406f812a04c407e406d8a62023a030cc23148a031a026c8d3133226aa01dcb151e5e172c01d404980de0f52023ce510449011633a84e88077247c0f081e3045900e6587896100c1009631387168037237443d400b868e3b7c3b98cd70d061e540e2837f0da607645ed8b49113601146e7400180022c444a98b128013324413840019626257c0004007858e2c1a000cb1300362c24000800900162f5c46e874113ba2bc4680893f11f6001c4778ac0800f006c5848b1300020024005803b1cce1d0446e893f14da01c452d8b07060e2e1c0468b15000e2f5c21a8b190a5e00941768b9115e234044798855007201f458a40399e8639f47598d4d19620a6413a8f311a7605047288edf160a331c054896f17ce2d6c0d3803911ba34044cf8999049e1ecc42f86ff15aa228c698897d0fdd00e63b88d9d042a1ddc01c861b044100ee5eb8af111ba34043a0893f11f625842d88c6e80732c546a6839904720d7c60240259632096c57c851e8017) (ReplayFast.packedGroup 6 0x9c403d838d1b3634ec193828b03d60862023c03f1ca2054404a80351622094c4998f2f162a053c6e485351b0e237476f8e9f008e399c06680d1162e3d145848d4f025a04bc43f8515160a331428981ed1962244c62687731b962c4c759888503661a0c01a889b169202ac5ed8a7102423af47aa8f57140a04ec112849d143605241d280e117a1011e01f80c102a2025401a8b1104a624cc7978b15029e3724189809b04ae361c46e8edf1d3e24a40238c65011a043c4e989d51e8a04dc5898eb305ba22140b889a31a0225b45828cc70b4e2af44898135189a335c6e5868311362d240558bdb14e2048475e892501f1011e01f8151006a2c2443f8b05008e054404a80351622094c4998b1514ca04e40b7809b0a6a05140a788dd1e863d144e5875b16e6284c50786c906c22c4c3178af9070601946e88aa6808f011c65880a71625011e6e4812d02a202546c38d4f006a2c2443f8cc503da244c626861b026a24a4588825312663cbc58a814f1dbe3a7c0988151012a00d4588825312663cbc76f8dc9025a361c6a78b0910fe33140f681351226313430d89291d3e372c0dc8683162a14d409e8a1b02920e946cd819317a2011c094809d01ce049a098c845140a030a068c151012a00d4588825312662c545328c65098a07743a28ac1162503060a88095006a2c441298933162a29945878017052e0f4c06d8039161231944e9814280db3a7c58b8f450a52030a01fc1511622025429a80350626026c12b88dd02ea00fc1ea8b130182237460b8151012a00d43328663160a01b4532866b11ba01fc560406d9622095c1ea85350626026c58a806d02da2ca40b980d104ed03066808b6f0f96031c129403f806a00fc14a817502a22c4429a8313013623740bc80c10cca195c331866902022c146ea813102f6103a060c035007e00440ba81511622025429a83130136095c46e8af9162634044d18b6f0172030434c417b962a2b640b6835f13e22c5c5f58a5b150a2cfc45d4179852a1d245608b1282eb2c440a88035029d034606883e682e70c4c1ad835f051211dc147417184a62c4429a89bb07aa0052025c27b04f22e640254169817a02aa094ce9f044a2b6c04e81b9169204a20b3c105162d058e01a86990172349a094c38f0251058663d80051869008e0118b1112a62c4a011c93d02aa057c04d853515f2008a0afc9a311ba3404589415982aa26bc4a98bfb15f22c444d185350136008a0abca550d3629720aac0871625054e5828cc712de0c3a0a8c087162502e6454867d01ed00de5ff8036802b02e41f24013802600520a7c30502563382000c0010069030e061818280df01bc58140f3866a03ca03cc079160d025e095809681cb030c072409992be2c6203ac24500e901a60348098822f045c041414d818607ea0a4c12b057105160958b2a8283094c0618b4a827f030c423413b893e00d209cc12b153904de0958d8701b20d9c6c28d4c80af361c02b413592262e544c4410b922e042a041cd4d16120e94041412997b604863ca812103b204a41bf412f9a9e027c6b3412d9a9e027c6c383668257000401a412981861b4a02ec05d1631026604c8b188077030c01d400b8186002a055c0c30155049e06181f4824b030c10f412381860522090c0c3038900860618020823b030c5e5411b92be2c6208cc0c310c5043e0618bca80ef01dc58c410581863392081c0c30e3d03f606181c281f7030c5a640ef81861492071c0c30ab9037e061823281a7030c21740d18d8e118a065c3270b4900de01a81cd006d031e4618cac8187257c58940c1954235a2037cb11013601ba011c02307d102fe02c8aa1199e30ec19140b99186030a04ac0010069020617b82f103a617aa004cb0716121a5c6a68d39001237243318657160a331c658896f0afd00265838b090d2e34e453f8bc31a9a00241388cc71a6a0e3203cc313036a17cc101406995aa2524212405d92be2c4a002c00512a62c4a002c035000a2c4c4af8b18800b2be4588800100ba00145848697160e0c0c6b18d610486094c54e893300d2076c58a84050806023458985730002094c181827d0a6a01e42b9800104a60c0c13e80dd101a02842e6407980f2036c4af8b4c80f315cc129880d0142173202ec05d162501a65888535013603541f480bf00d208e202ecb11006a026c000800516121a5c583830300ba2c4457c8b1700f2257c58c857303f501e603c8b1115f200d40008b17000a2c2434b8b07047a358c6b08243153a07a44af8be312c225740fd81710ada2f2c01a800104ae2c5c46e8dd5020e0a545e78c010ba2100c4d3407992be2c6202ecb1517de094c4af8b18804702fc06a40059ac63584491823704622c1c04080351626001458a80c1163201744a98af912c225745888335013614d401180bf07ea03544c285711a2a07ec58b406f8186035202ec09f01822c644918b070102001458a8b13006a0c1411c85d5012a017404f8035012a2c641298b13060a1514034802280bb01740b78a9d12a62c4202ec09f04a62c545338b13100a275402e853500d2254c57c896115820fa45aa89a304c9017658989531621008e01a895315f225844ae8aa707d20d844d188dd07622722002cb13000a257c58c4005818e2c3c02e80791622027c0408035060a01bc58280d7065a248c58380230d7e)) (q (ReplayFast.packedGroup 6 0x1dc1298023160e2c4401a88dd14d601dc3958a5700121dbc01f800b00462c1c69c8b11006a027c46e801b162e29ac03b8033196200fc6cd807d16162c4c53f8d8701b20abc4898edf0e56295c004878b0ede000458a85291e8a131c733854101363cc474f801d003e22e40258315152609f40b7831d0086011418c866d006204046e480ed026a31347288b05198a186c026838b031a00b2025c023160e1cac5358b11006a1ae40b781388017012c0118b071a722c4401a809f11ba006c58b8a6b006632c46cd807d16163acc5898a7f1b0e036415789130e56295c3c187890f161dbc0008b150a523d143a8854101363cc474f8315152609f4461816f110a001c18e8cb7185e010c2f08cb9008a20646e48bb30015012e35c816f027101166808643077500fe0118b1100022c54583801b162e01ac5894009804634e453f8b07013e361c06c8bc312261d4434b8d4d162200d446e801b162e29ac01f803319620e3402b839d098e319c3958a57151629f476f83051e8a399c0008b150a82026c129811d162601140048d0115f2012a022c001162a2c445898035013615040a285291b0e3cc474f8dcf175a01146e48e510059012e4d18014808f000458a8b170a523d147988e51025101160008b150a52008c583872b1e6200d474f8b11029e04e40b78eb303661a0c0908bdb1692226c7648ecb07b2263c4c3879910721ae2019cb0714d62c4c0ae803302de04e201fc11b16250006000805c806719dc022400180462c1c0008035162204e40b7803f09762c4401a814f060a094c019809f0a6a2be4037403f8e6a299c4d185c911ba01fc5588ab2807300c44d18d01162500de6808b128067238c000c05115f200d40118b0714ce00e458888dd00a22be40258b17008e000429a803501360c141298037021e035c18c82e105d62c1458980a71a02268c5b787cb018e015456e8587006603fa01bcb1100a22be40008535006a026c182825300462c1c533803f1cce018c73388dd14ce268c03d80351346399c46e8a67006e022c2608b1302160684680407b960a1ac432e86610d4a17ec19a8a5d113213f2031c0d5002a0d8428c403f804600fc69c82af022232c41e18cc6807f34e453f80011b0e03646e481351622237457c804b1e8a008c69c8a7f0002361c06c8535006a026c76f814f060a094c0028dc9160e3a7c589807b13a6275401f82dd1d66366c658801500fa0abc4d18d1b1a023944626896d0c3622040c68271186a06cc4948063013a3af40558a71017a15e41ec8845010500e600b80db0071020e5db8bd280f723740118b0714ce295439887391581014657c804b1e8a2c5c0118d3914fe2c440008d8701b200d40a7830504a600146e48b0716122f0c39580b1021e399c09a88dd18ca172409189d51d66366c5898d8700462c1c69c8a7f17861b0446e80d9122631346a68b110a6a00d404d8edf1d3e0b74658801502b60e344d18c2b1a0239446e7892912da06cc0318cc70b1a02740c581688097008c5838b131a2a1cc439c8ac0808f2c440238b1715f20532023cb1300462c1c4e588dd12ba2584448402d80462c1c74f89290252030c5c58a2d04ba0adc6cd4023805a054404a80351622094c4998b1500460c4c04d825711ba319404689d313aa043c58982dd02e22ed44d18b0512da3402016cb13005a37240a88035161221fc66280951a9e008c00e801f11722c1458880511616011c3258cb1074a045c0968d8703da244c62683191ca22e0474f8dcb172a199c330825312662c5432e85fb013623741898d9b14ca3cbc29a81451a4600640018edf019e2574025880713923d143d78d3b195204a2028cb090362094c4998b15013614d40a28041003e007400c83130bde0c9c15a87b10a4e15c42b6801706d2015466184e2808f05440168035161221fc5828023044606c404a8b1104a624cc58a8041003e0074189809b11ba01444e589d5162e2c4c68089b3008e268c05c8a911bda33ea028c0231612088c01681b102a200d443f80951622094c4998b1514ca010400f801d0626026c46e8a5d09ee2c4c023cb051a0226cc31789a301722a4468c85c6805b00d40118041003e00740a8809506262c4404d88dd0cda094c4998b1514ca01fc0168095006a094c4998b1511ba299403f83130082026c3368af9003e007429a8c65007e2c2c58988e3182e2ed4023402d961200b40d88b0b00f600d4189809b008219b400f801d13962c5c5898051008d01ee52e84f7028e011c5894065927e24a403640479a02268c0b1402d94ca2c2411180350626010404d866d15f214d446e824b007e295452e8157005a29740ab8d0b161d00b60db84f7161e2c142cb85130d6200b201fc4351396059a011c1511622025429a80350626026c46e803f16162ddc12585f116c62c5402380230cd619a46ea8826808f05445888095006a00fc585831304ae011c58480cb01ba0c641ea815f0905011e0a88b11012a14d401a8b77162a092c46e804702a22c4404a8535006a2ddc0468b14808f2c5c0838af9020900fe01f80c1008e2c4c0a88095006a2c441298933162a026c29a814502723724189825711ba0194632808d021e274c4ea82dd196205c44d18d0112da2c14663896f0b4e020a032c0051b9202546c380351612353c43f81b1160a331405381ed1962) (ReplayFast.packedGroup 6 0x6c5368007002e286c584801d14ce0082012c4b10035005e58980111622000400b8663006a026c0088b110a6a237457c8b6f1a01005e01a801b160a001c584830c802700d400d8b0b000e2c242b980748023254c589400f821a044c00080071a9e00bc0f68cb1007a331a000c00112a62c4a000c0010ae6001c58480350396004c1298a1701ba17a45888af9027d000600089531625003601a800d005a00045888253004900360038b09002e016c006802d0002003c3558027039e004455b80348047008c5894017803a003400b40279626009c00e800d002d009e01680010ae6001c584802d000213b40148421012a2c4401a80e50136009c01581cf052a00c45838531003a132439a824108a6133c2288af912ba258456083e501be040c07185fb0dbe100c0788b0b04aa05ac36580a111ee2c5a018c03502da00b45888138805b254c5894025860a15cc210809501362d3c07e40159b9201c2003cb13000e254c0004007802a15cc0128b07006a0c141298b130066019c17b82f30656074c0ea800712a62c42003c01d004a2c1c53b8015006a0c141298095027209f401680fd07aa05bc0188125000e10d41a840338ae600d406e8032804b005401a8b13004a15cc0df837d002603742f482aa804b2c4c4a98000800f2c4c5858ad50dfe00745838a77000e0294054802480672c4c00d80db0bd20aaa018c253162e043c0a6804905e500b604a830504a609f400d80ef050e0bc404081d3086e03f200ac037160a2c4c00a8095005a2c4429a8035013605140198b0b00e2006c0df8573101a061412b8313003a2be44b082ab029a10dc58b87010dfe2c3c01880bf0f820a940848c091536340201bcb13002a02540168b110a6a00d404d814500662c2c038801b037e15cc406825304ae26cc57c895d12c20aac0a68069086e2c5c05b8875023e02fa019c071003606fc2b9880d04a60a1c2e64031812a095c00d805907aa14d405f8c3b015a04642aa8d76805b254c5894023805a007200ac035012a2c4c4a98b11013614d45f18af9004619ac46f8bcf060a094c6808407002a238a011cb1312ba2c1c0188b0b004603cc00e4031803a006c589895316222be40598a1f162d00b64048ac0804725845894021960e1f7403c401d803a254c589401f8122367200ecb150a6200042108af90281006e00089531625002e099814b0d31002657c8140800b3a7c75981b2800305540008b15162214bc0048b0f00462c1c01a8253060a04e476f81650136239c7288a6b0c9e131c5848d4f00160f5400d8cb1003e001449f8ba90e621ce44ed859312da0a5c3588bb1012d001601082531dbe002458788e71ca2008c5838a6b0c9e131c5848d4f003632c400f812b00022c5458880350272059400583d501360c14002852f01ae022c00a819d003a2c4a010ccc504a63b7c0048b0f11ce39440118b0714d6193c2638b091a9e006c658801f1cca04ac0028d3914fe34f46c380d912260e3402b861b0ea21dc43bb80351622053c0008f31162a01b44948b1304e215fc6e488b90cc6056200fc0091cca008c583812b000a34e453f8d3d1b0e0364489838d00ae186c3a887710eee00047988b15006a2c140a9808b00c9006e0048b0f00462c1c263801b1611002e0048b0f00462c1c2638b0911ce00d418282530392037400f800b0a26222200fc03501ba0a54728812b000a2c4404d830504a6000458a852f19622be400a8b13003b00d420380091cca008c5838d3914fe2c3c2638d4f1a7a361c06c8913071a015c30d864f0ea21dc43bb88e71dbe00047988b151a0225844ae8ac113922774036892904e2054c3318dc88013002404c8b128013008c58388dd14d6007c588800b003a00245848001162a027c2a080350136094c182814f11c6008458388dd14d6242c58b8b13006a04e40b7809b0a82051446884350e6a31ac27b80a309160dbc23f818f005a2c2c410881b104a065465b85e0805b340457c8b6e8043031c14780530042040454d8361018900860008b151622150401a809b15f20f9a00fc01d1dbe00246a78b0911ba008c5838a6b1a7229fc04f8d8701b21d440008b151622150401a809b1e623a7c6e48005029e05147288d3d0a2a244c6268667003632c41c682711b962c4c44283570d063acc44d8b49004229c475e82250b1a30444d9862f003e2e2c1af8c3115f225844ae8929154e2c9c19a8e67067e295c48e86ec803f361c45582b70c39006e5888035027205bc129802300362c4a00ec0091612008c5888035003a094c09c816f00362c4a00ec0091a9e008c69c8a7f1a4634f401a801d003e22e446e8b11013e026c6c38cb1071a00b413881530afe37246e08663198a0c140998a9b006d00b60118b0711ba29ac01a8b11013600b46e48dc10e6a0c1409c816f007219b440d8d1e805b23740118b0714d62c440168023160e1cc439c8ac1162500b649f802d162e2be4091402d9a46008c583809f1b0e34e40048d4f19620e346cd8a7f1a7a036448980571d3e00b47288dca805b008c583809f14d623740048d4f1dbe24fc58b8eb31626000458a85291e8a348c6c38d3919620e3461a8a7f01b234f4489875100ae0e743b9801d1e623a7c0d9868302422f6c5a4889b07b22edc5e881c7008d006e583815d014e19dc582808b095d002e5c38b128013))) (q (q (ReplayFast.packedGroup 4 0x361c09683171226000c65c839d18ce399c000801b16122c1c69d8b13002e004c0088b110a6a3a7c0068f2f1dbe394401a809b062600640048b1715aa001400b809500222c4429a824b0b5d00166cd80211b960014341800b0036009425a8b130555002e2f988b90016006c0038b090619002e5828cc50d32198c430862f1152002c00a8145011e0b2c0fc8718801702546c3800716122c1c4918d4f1a76324461a8b1300223a7c0008edf17a2089404e8b4900162e1c29b8cb100c10086001801b000e353c58480951b0e0584648830d1989002600d842b00222c4429a800880330044003801b006a005c584801900422c4429a802515f20502005c01d001a3cbc3c980e9162e3d0c01d40039626005c00980111622000400d8007161236c450d88ab004e00d40058029160e00840da82ad0626010426682690056004c000801711562c4c01a800b00222c4404d80030aae2edc00e833d11a603dc4d1894480572c3c2768db70c420f1c05085cc8053006c0138029162e10ac04240298052258458940299626257400e80010026202400b8623006a006c1468295005a2c4c456801315aa0044588809b07a600a40158382805b17a4042402b9626004458885351316099c1f489a302f900a612c8b130026004458880ad0c5e1c845824027806a) (ReplayFast.packedGroup 3 0x1c584830c801333140f686c11b36092c0698023162d0016001809500222c4429a801b000e361c58383170d82366c1258119003e09ea001caf900222c44001809b0069000e000801300062c4c002801d10122b0400e801116220014000801b000600245828b130026198c4d9862f10c2125c2b9829f029a01c429a825302322de400b800d052a05dc07d8d010126268c53382a907d20f94064804f06c202bc31f80b501761664200855f07fe03ac226400b803615ca004c0071612006c1868034800b0044588801b162e10ac29a8af90281000e001800500022c4c4b0801d12ba0bf2002cb170011000e003812f012a)) (q (ReplayFast.packedGroup 2 0x6bc6ac805f0016004458880950136004c29a80010036092c08c829106ee09f413d831510a5002e6cd86c1005e07b40078cb1198e331458789a100160844129894d01f60d842ea80890e420f9c06a8d3d023e03d453f8073018e129c69c4009803615cc0018013012a000400d80071a9e361c00480350036) (ReplayFast.packedGroup 1 0xb13010e2be401a80111622025404d8003002e14d4000801b000e353c584801d1b0e001453b8009021a045414a88df0b76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008082000000000000000000000000000044010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008082000000000000000000000000000044010000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008082000000000000000000000000000044010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 86, 90, 205, 211, 219, 235, 250] 0x400080008082000000000000000000000000000044010000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
