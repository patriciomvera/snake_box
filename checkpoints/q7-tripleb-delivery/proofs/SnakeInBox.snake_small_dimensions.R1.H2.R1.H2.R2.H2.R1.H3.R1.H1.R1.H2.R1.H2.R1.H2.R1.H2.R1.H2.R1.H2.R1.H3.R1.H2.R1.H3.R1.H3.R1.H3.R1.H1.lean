import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x105603262)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xd259d338)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13866927e)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb2d5e2ba)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11be3026e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe9dcc252)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1546a128e)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3544e895)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x110619268)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdf5b736c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x145e84286)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0xc357f2fc)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13c848)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x12e82c)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1656c3298)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10ae0e264)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd9dac248)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13ee76282)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xbbd702de)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13a844)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x109145) (leaf 0xf15db256)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x15deb4566)) (leaf 0x1f63cc6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5b8b3)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe45c124e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x104a07) (leaf 0x14c691520)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xcad8e240)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13365f27c)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0xda1342280d) (leaf 0xffdf825e)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x16f6d729e)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 4 (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 49 5 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1622b41882d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1328b4)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xd5da4346)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13b66f280)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xb6d66234)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x10615f) (leaf 0x11fe38270)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xeddd4254)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0x13623445883) (leaf 0x1498e2)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f636c5d89b)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13583a)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x12789e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148e8a512)) (leaf 0x1ea3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc758723e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13d8ca)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xfcdf225c)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x1696cb29a)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 52 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023e440879)) (.fork (leaf 0x1422744d895) (leaf 0x2b3))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x10d613424)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14267d284)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xbfd782ee)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x126e46274)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xf55e3258)) (leaf 0x2023045e8b9)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x161ebc296)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x117e2844e)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe6dc638a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x14fe9828c)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xced96242)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13f84e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x102dfe260)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x151872)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 29 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15a29416825)) (.fork (leaf 0x1722644a889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x106e06262)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xd45a1246)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13a66d280)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xb4d62234)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11de34270)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x12a824)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x15226444809) (leaf 0x156ea6290)) (leaf 0x1ee35c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee35c5b897)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11161b268)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x104177) (leaf 0x144858)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x11f80e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12ce52278)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xfb5ef3dc)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14d86a)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(bitC h 58 0 1 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10c611266)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdbdb024a)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1428d4)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xbdd742e6)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x125643484)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x12c8a8)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x15eeb656a)) (leaf 0x2023f47d8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c678c7)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x116e2626c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xe5dc4250)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x14d693524)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x121892)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13466127c)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1308b0)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1508f0)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(prev h 49 7 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xba15426845)) (.fork (leaf 0x1b627c4e89b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xd7da8248)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x141852)) (leaf 0x1de3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb8d6a236)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x121e3c272)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x12b826)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15b6af292)) (leaf 0x1fe3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc578a7)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11462126a)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xe35bf24e)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x149e8c516)) (leaf 0x1e638c59873)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x120810)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x130e5a27a)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xda1442684b) (leaf 0xfedf625e)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x16bed029c)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x2bb))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10e615428)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12681c)) (leaf 0x1722dc598a7)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x143856)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x11e80c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x128e4a276)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf7de825a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x14c868)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xb0d5a2b2)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1378be)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1478de)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xd0d9a244)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13766727e)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x103e00260)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x1776e72a2)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 20 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14227c1081f)) (.fork (leaf 0x1722644b889) (leaf 0x153876))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x105e04406)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x123816)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x140850)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11a804)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x138840)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xeadce252)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1488e0)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2dc4f897)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x110e1a268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xdfdb836e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x146685286)) (leaf 0x1de3ac678af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xc4581300)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12be50278)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xfadee25c)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x16224446889) (leaf 0x165ec4298)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xba16c2a853)) (.fork (leaf 0x17627c4d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe615429843) (leaf 0x133836)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12589a)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13f6774ec)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xbcd722e2)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x124e42274)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xf25dd256)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x15e6b5568)) (leaf 0x1f63ac5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f63cc5d8b3)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13683c)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x128820)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xcbd9031e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x133e6027c)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1005f93f0)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1706d929e)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 40 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [117, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 7 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xea1cc1a833)) (.fork (leaf 0x13e2744d88b) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10960b264)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x124818)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x13be70280)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xb7d68236)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1398c2)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee5d53a8)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x15a6ad292)) (leaf 0x1fe3ec798eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da394568a5)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x113e2026a)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xe2dbe24e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x14968b514)) (leaf 0x1f63cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xc7d8830e)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12fe5827a)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12f82e)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x14e86c)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023fc4087f)) (.fork (leaf 0x13a26c4681d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x10de14426)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdd5b324a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x142e7e284)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xc0d7a2f2)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13b8c6)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x12d8aa)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1626bd296)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3cc728e3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x118e2a26c)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x20220430841) (leaf 0x150e9a28c)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x122814)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x136e6627e)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x1035ff260)) (leaf 0x1d633c6584b)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee62a2)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x620bc1682b)) (.fork (leaf 0x1b22844c889) (leaf 0x154878))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10760740c)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xd55a3246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13ae6e280)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xb5d64234)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11ee36270)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xecdd2254)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x157ea8290)) (leaf 0x2023e4748b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec4e89b)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x111e1c268)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x148689288)) (leaf 0x2023c4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc658523e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12de54278)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xfbdf03de)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x168eca29a)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 43 4 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0xee1cc33863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10ce12422)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xdc5b124a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x141e7c284)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11d88a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x125e44486)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xf45e1258)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x160eba296)) (leaf 0x2023fc7d8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f63ac6d8cb)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe65c5388)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x1468dc)) (leaf 0x1ea3cc72875)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xcdd94242)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x134e6227c)) (leaf 0x1ea3b4748e5))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1025fd260)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x1aa2744a815) (leaf 0x1736df2a0)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 33 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 4 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 74 [78, 106, 10] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xba16c2684b)) (.fork (leaf 0x1762744d893) (leaf 0x185703604))) (.fork (.fork (leaf 0xb615429843) (leaf 0x10a60d264)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xd8daa248)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13de74282)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xb9d6c236)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x122e3e272)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xf05d9256)) (leaf 0x10f1bd)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x15d6b3294)) (leaf 0x1f63cc758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2ec5a8b3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x114e2226a)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xe3dc024e)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x14be9028a)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xc9d8c240)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13e8cc)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xda1442680d) (leaf 0xff5f725e)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x16ced229c)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 49 4 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1348b8)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdedb624c)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x145683286)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xc2d7e23c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x129e4c276)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf8dea25a)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x14224447889) (leaf 0x164ec2298)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb1d5c2b6)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11ae2e26e)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x15369f28e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xd1d9c244)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x131832)) (leaf 0x1a233c6588f)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x152874)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1422741081d)) (.fork (leaf 0x1422644b889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x105e04262)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xd2d9e33a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1386694d0)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xb355f2bc)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11c63126e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xea5cd252)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x148860)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3545a895)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x110619430)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x145e84506)) (leaf 0x1fe3bc758af)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xc3d802fe)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13c8c8)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12e8ac)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x14224446889) (leaf 0x1656c3584)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762744d81b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ae0e41a)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12581a)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13f677282)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xbc5712e0)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13a8c4)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xf1ddc256)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x15e6b5294)) (leaf 0x1f63ac6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3cc5b8b3)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x115623444)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe45c1380)) (leaf 0x3703e0600b91682a04c038)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x14ce9228a)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xcb58f240)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x13365f4bc)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0xda1742680d) (leaf 0xffdf83ee)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x16fed829e)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 14 7 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 7 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e2744d893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x108e0a264)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd65a5348)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x13b66f4dc)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11b806)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x10915f) (leaf 0x139842)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xee5d5254)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x19623445883) (leaf 0x159eac292)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d4568a5)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11361f26a)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xe25bd24e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x14968b288)) (leaf 0x1ea3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xc758730c)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12f65727a)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xfcdf23e2)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x1696cb594)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(prev h 52 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ba2744d88d) (leaf 0x2b5))) (.fork (.fork (leaf 0xb215422815) (leaf 0x10de14266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14267d4f8)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc05792f0)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x10a163) (leaf 0x13b846)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xf5de4258)) (leaf 0x2023045e8b1)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x161ebc576)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3ac728e3)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11862926c)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe75c7250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15069928c)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xcf597242)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13666527e)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0x102dfe3fa)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1518f2)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xde19c17827)) (.fork (leaf 0x1722844c889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x107607262)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xd4da2246)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d4d8)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb5563234)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11e635270)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12a8a4)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1576a7290)) (leaf 0x2023e47b8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x14227c4e89b)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11161b434)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xe0dba24c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1448d8)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12d653278)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xfbdf025c)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1686c929a)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 6 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x20238440861)) (.fork (leaf 0x1b62ec4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10ce12266)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xdbdb035e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14167b284)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11d80a)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x125e44274)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xf3de0258)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x14b8e6)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de3ac678cb)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe65c5250)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x14685c)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xcd593242)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1346614c0)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x101dfc260)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x172ede2a0)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 8 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xa213c2684b)) (.fork (leaf 0x13e2744d81b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x109e0c416)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xd85a9248)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x1418d2)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xb956b236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12263d272)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x12b8a6)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x14a864)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1722dc5a8b3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x114621440)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xe35bf37c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1458da)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x120890)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x10a169) (leaf 0x13165b27a)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0xfedf63ea)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x16c6d129c)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(bitC h 51 0 4 (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1422744a81d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x134838)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12689c)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x144e82286)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x11e88c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12964b276)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf85e925a)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x14c8e8)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb155b2b4)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11a62d26e)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x129822)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x152e9e28e)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd159b244)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1376674cc)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x103e003fe)) (leaf 0x1a233c658c7)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x1776e75cc)) (leaf 0xba16c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x7a0d416825)) (.fork (leaf 0x1b22644b889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x106605262)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x123896)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1408d0)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb4561234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1388c0)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xeb5cf252)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1566a5290)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be35c4f897)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x110e1a432)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x146685508)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xc4d82302)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c651278)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfb5ef25c)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x165ec4586)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xea1cc2a853)) (.fork (leaf 0x17627c4d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1338b6)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdb5af24a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142854)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xbd5732e4)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x125643274)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x12c828)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x15eeb6294)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3946a8c5)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1288a0)) (leaf 0x17a2ec5989b)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x14d69328a)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x121812)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x133e604be)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x130830)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x150870)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 49 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x20230440841)) (.fork (leaf 0x17627c4e89b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x124898)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x13be704de)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xb8569236)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12163b272)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xeedd63aa)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x15aeae292)) (leaf 0x1fe3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3945a8a5)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x113e2043e)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xe2dbe37a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x149e8c288)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xc8589310)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13065927a)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0xba1442684b) (leaf 0xfe5f525e)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x14e8ec)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 2 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2744d81d) (leaf 0x2b9))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x10e615266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdd5b3364)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x142e7e4fa)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xc157b2f4)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x128649276)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xf75e725a)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x1626bd578)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63cc758e3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13783e)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe7dc8250)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14785e)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x122894)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x136e664ca)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1035ff3fc)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x176ee65ca)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 20 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 50 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b22e44c889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x132834)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd5da4246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13ae6e4da)) (leaf 0x1de3b47586b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xb6565234)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11f637270)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xed5d3254)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x149862)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec4f89b)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x111e1c436)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x12781e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x148e8a288)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13d84a)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfc5f13e0)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x13625449883) (leaf 0x168eca592)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(prev h 52 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023c440871)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x10d613266)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xdc5b1360)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x141e7c4f6)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbf57723a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x126645274)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xf4de2258)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1616bb296)) (leaf 0x2023fc7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c6a8d3)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x117e2826c)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe6dc6250)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x14f69728c)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xce595242)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x134e624c2)) (leaf 0x1da394628a5))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1025fd3f8)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x173ee02a0)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 5 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762744d88b) (leaf 0x15687c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd95ab248)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x13e675282)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xba56d236)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12363f272)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xf0dda256)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x15deb4294)) (leaf 0x1f63cc758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3cc5a8b3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x114e22442)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe3dc037e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x14c69128a)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xca58d240)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x132e5e27c)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0xff5f73ec)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x14f8ee)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 5 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1422744681d) (leaf 0x63e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10fe18268)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdf5b724c)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x103175) (leaf 0x145683504)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xc357f23c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12a64d276)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xf95eb25a)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x16224447889) (leaf 0x164ec2582)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xb255d2b8)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11b62f26e)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xe95cb252)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x153ea028e)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xd1d9c336)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x137e684ce)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1318b2)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x1528f4)) (leaf 0xbe16c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(finish h)⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(bitC h 57 0 1 (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 20 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 30 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35926fcc209041e35a26fbcc2f187d36d66da8a9e9beb36d454e4df39b6a2a6a6f8cdb5153137be6da8a969b37366c4d94ded9b3626c26f5cd9b135d37a66cd89ac9bcf366c4d54d959b2a26926f2cd951345378e6ca89a09bc336544cf4ddf9b2a26726cccd99130d37766cc89849bb736644c14dd99b3226026ebcd9912fd37566d789769ba7365c48f4dd19b2e24726e7cd97123537366cb89189b97368c47e4d9d9b3a23b26e4cd9d11d5367e6cf88de9b27367c46e4da9919e36a46c988c09b8f36a445e4dc58f66067a6dec3ef07d236f26e1c5cb0f8d3706136825c9b7f13a441e84e69b7b1eec01f80a49b7713b425084ce9b73120c24287d69b6f35bc1f0863d07b536d65498d73152936ce37086e31acd36c60f38c6503dd363e3df84cf106e13326c4c8f511ee362e1f583ed0f8201c43e24d9992f635c44be4d959332266c6c8c4b30f8536364c488091315366e4d38d79135136b64b389651272200c49d4da7929e02cc4a84daf9b5e25844a789511b4236bc6d28d9712c2369c487891f126236bc6cb8da312c2369c4b18947129224e449d892d123a36b44864da1924620044924da792a2253c48287f7120d36be6d78da71b2e24846d289131b42240c6ce88f31b3636346c88d951b32362c6c48c3d1876220a6c4cd891121362e6c5889e9b3336644544d959b2a22da6c8cd91118d36366c688d69b37366c4724da79b2e36946d18d9d1b3e24d449b8923124a247c4878911120a241c47f88ed11be369c6c98d8f117e230445d88af19c222b26d3c8cf1192232c05e8da69b5f365c6d28da31296253449c893b1b5624c448f89111b5b23f447a87f511ed36ae49d893912461ff44924da99b5222ac6b688ac9b53363c4574da788c61ef26cbc9151aee245a6d2cda31b4224026d1cda31b4a365c6c98d8f11a2234c46588bf118222ec4578cdf115936966cf88e09b4736744774da19b42367c6cd88e29b4336744784d9f91b235d446d4d9d91ce35bc4744d9b9b1a365c46a4d8d9b2236344624d919b2a364445a4d959b3236544534d999b32366c61d8c391101366e6c4888e9b33362c44e4d979b1a364c4614d8d9b2236344594d919b2a36444524d959b2a365c61c8c3710fd365e6c4888c9b2b362c44d4d939b1a363c4584d8d9b2236344514d919b22364c61b8c3510f9364e6c4888a9b23362c44c4d8f9b1a22846c78d91186630c443c4d919b12221a6c7cd8b112936366c68d8f186a30cc43d4d8f9b1222226c6c8971b171edc4494d898f6622126c3c009106a002a6c2c0091066002a6c1c0091062002a6c0c009105e002a6bfc0091056002a6bec009102e002a6bdc0050fce001a6bcc0050fca001a6bbc0050fc6001a6bac0050fc2001a6b9c0010fbe000a6b8c0010fba000a6b7c0010fb6000a6b6c0010fb2000a6b5c7b90f6a1f4a6b4c7b70f661f426b3c7b50f721f3a6b2c7b30f6e1f326b1c7af001535863d6800a9abf1ea40054d5d8f1a002a6adc78b001535663a6800a9aaf1d2c0054d558e92002a6a9c5e7000d35462f280069a9f178c0034d4d8bc2001a6a5c5df000d35262ee80069a8f176c0034d458bb2001a6a1c5d7000d35062e080029a7f16fc0014d3d8b7a000a69dc5bb000534e62db800a9a6f16d40054d358b66002a699c5b1001534c626280069a5f130c0034d2d8982001a695c4bf000d34a625e80069a4f12ec0034d258972001a691c4b7000d348625a80069a3f12540014d1d8926000a68dc4910005346624780029a2f12340014d15881e001a689c40d000d344620580069a1f10240034d0d880e001a685c405000d342620180069a0f0f640014d0587ae000a681c3d5000534061e9800299ff0f440014cfd879e000a67dc3cd000d33e61e5800699ef0f240034cf5878e001a679c3c5000d33c61e1800699df0f040034ced877e001a675c3bd000d33a61dd800699cf0e5c0014ce5872a000a671c393000533861c8800299bf0e3c0014cdd800e0e340024cdb800e0e2c0024cd9800e0e240024cd7800e0e1c0024cd5800e0e140024cd3800e0e0c0024cd180060e040004ccf80060dfc0004ccd80060df40004ccb80060dec0004cc980060de40004cc780060ddc0004cc580120dd40054cc386e20022660c36f001132fe1b68008997b0dac0044cbb86d2002265cc367001132de1b18008996b0d3c0044cb3869a0022658c315001132be1898008995b0a7c0044cab853a0022654c29b0011329e14c8008994b0a5c0044ca3836a0012650c1b30009327e0d88004993b06bc0024c9b835a001264cc1ab0009325e0d48004992b064c0004c9383220002648c18f0001323e0c68000991b06240044c8b830e0022644c1070009321e0828004990b040c0024c8382020012640c0ff000931fe076800098fb03ac0004c7b8106001263cc081000931de03f800498eb01f40024c7380f60012638c079000931be03b800498db01d40024c6b80b60002634c0570009319e02a800498cb014c0024c6380a20012630c02d0001317e015800098bb00a40004c5b804e000262cc0250001315e0028023000d31560028021000d314e002801f000d3146002801d000d313e002801b000d31360028019000d312e00080170005312600080150005311e00080130005311600080110005310e000800f00053106000800d0005) (ReplayFast.packedGroup 6 0x3c7c4a089271b9a3c147878dc91b263c6c6e388b90fda22ea7adcd9d129e3d1c3dd893b127e3d6478f4da1927224fc6d08f1e9eb3248c04689249d372d2474d8b4a9d4316347504f5782421efa7aac1cd03a635927a9c097012a35927a8c7bb0b0e0fa47134f4f93ce13d44f44f4d8d321a743eb4f4b98ce35a278dcf1b119936766ce89589d973b2c6014f499d9630027a3cd9d12b53c3e78788f89e0b3c144844f45807631a40f44f438386071c3a287229e831f041f38f3f8f82154c2984f3d960a08445834eff9ade088477f4f3b9476155c51e4f398f82154425085349e6f2d243448b4a9e6b079c64d81e89e6713f40a08d6b1af635a2798ca790b5629da797c5410f853cb612d87fb04c93cae3dd80a50ff2028a794c5a90ae13c9e21485709e4b0c243e44f2383de1fac0f54f218e6a3bda6d4c5a30f853756130881d04b5369e3a28eb50e4536ae34286810fad365e3dd80ad0fd602a2715c7c307fe38aa6d2c30b021e0ba26d1c28705121ef46d7c3ff08c939d673a87ca9ba3091c34487c49ba70b043e44d999ada0e6271cc0f71c721efa6cac7c10a6a215c2984d9b893e14b26c6c63d0c76359a78ecf1d1b1a366c6ca8ddd132e36646e98dd11b5e368c6d28d9712ee25944bc89231b56369c492892312ce259447a88f7013210c43dd4da791fa24446d389251246259c4b28905120e02c422f87bc9b4f247c486891d1266251c6d3895c9ba337444968dd51b5a250a6e9cdd51b5a374c4a3895f1b5e25e26c6c9b5137d3c764e989d11e3a27046c689c29e3b37744c98de51bda367e4da89bc9bbb37746cf8d9d12be3c746e989489b3f25d46ce8959129e25444b98967100a25926cecf1d128a250c6d58f1f9b9e24a278ecdcf1ba224ba6e7cdcf1e3a3c7c6ce8d9f1e3636a278fcf0f11f53c76782890a9e3723241dc88ca9e332a146be8a869e2f2b046bd8ac29e2b2b3c0e38ad09e273c4c3de8b77051a2de2789cb770da62de2788cf110f8e2f5439c8bd69e231efc5ea82fb17ad3b2e3e38bff1d962ff26e5cc1f1b0a30826c4cc271b0e30a26e9cdd11266374c7828da5121d37466e88d891e1e372a6c4cf0512193c3e47a8f0f11ea36243dd806d11ed3c3e3e088f71b1238c43dd4f0d9566175455a4f0b8f821dac784c4a70a593c1e51d816f14793c164828e37120d3c0e4b28967091612246b54f0195fe2c445898b05160e2be44118af09dff019402e4efd9ad635dc6b44efb8742134277cced70e9e0caa779c6211de53bde395886b0e493bd629987c09d2b1eec13a826d1d2a389a779c6271ad53bc639a87289ddf09cc7744eed882a0e7c1cc4eeb8f8e172437d8d491aa2185a774c5ef0bea0972773cbb9059a2eea772c4e31dba33ec6b54ee38f8e1bdc43386f89dc319843e24edf8a561f0276ec4e11a42138a76dc21b042635a276cc5ad0962138276bcecb0f8d3b5619387ca9da71ef42148ed18b521192767c6d90db6359a766c4cb0f7d3b2e3be876d0f820ce43e54ec98f7a11a46848ec788ea35aa762ce0f0072029a761c59102f61efa760c2eb05de1f5275fc5870b0a162c3dd87bf007a029a75ec4590f753aee05480af0b1a3ae601e87be9d6f383c6b48039015d3ad62f685f31acd3ace04587bc9d630abc1568d649d5f0bb417887d49d5b1f1433388670cd134263de84691a1211926fccdf903d13aae33187c49d531bcc3e34e418cfe390433a4ea780d60292752c69b0d3e35aa751c3df08a538fe3288e3e9d43148c2b94e9f9cc615e274cc58d1d313a762c685729d371a5c3488d6a9d33105c2d48e5e9d2f156c3eb4e9587ca1f12749c9ed14053a4641d846e9d1f19fc42386789d1b031c3de4e8b8cd61f12744c67f109219f2743c49d092d36065f38d8117d13a1624e8d669c8334347204e838ebe21943b24e8184be209412d4e7f96462cd26bfcb831afe2e1273bcc091ced39f641383289cf7152c3e14e798c86193412d4e659cca304a73bce65182139d61958815064139ce235883908d9349e3df84cb1a4e1322738c6d5076e396a737c41307b539b619b83269cd713bc27987d69cd3187c41e861c9ccf1a4c3eb4e65981a360c6074e5b9cb61ef272cc7bd076e3962731c5250a46359a726c64b1c9939863ca87b09cbf15d4432857a9cbb1f0c3218e2b0f0a38b42a38d231ad5396e232884b08cd39663de85a9082e1192724ce490f75395e2c685a9082e1e942ba4e559a0a359a729c35d0e4d39462588d669c9f345c2644e4d8c92359a725cd111a5235aa724c45310961142723cd131ad5391626487be9c87174430a4e419aa635aa70dce1b0f8938fe3278d669c7b14743e54e3b9b060d4271cc4a90f8d38de20087c29c6b06f40db8d649c67173c30e4e3180de0fbc3e24e138392384a717c30706121382716c6751a8e19ea715c7c30f0a1502714c5010a0e3862713c4570f75389635e86c50fad388e3c487c29c331a0c70c4e218d661ac43eb4e1f84e6097470ec2290456359270dce0b0cce38663438d6a9c2f116c3dd4e159c0a3824709c1c11ac938461a285469c1f03240658d689c1b18cc31b8d669b7b0fa46de82730f75382e3e286631a96199a704c7bb1c0a09e46b2819903cd381e110821d1ac938163dd82791c07018c0524e0189621f0a6ffc1c31b8137f63dd827900de02926fdc227044a)) (q (ReplayFast.packedGroup 6 0x2d0c81f8b5320822d8c8228dc9209a2e5c7328ba31bca2ec46fb8bc11cee3c4c80a505f973a2eb2787cb9316de3c3a82ecb4d16b9416e5958b3ea0b32cac59d505796122c7282acae115e9378e5708afa9e333c646f14f179e323c5a829ca4114a940165208a5aa007400c515500d942a28aa6f7ca151461375e6eb8a02a00340044ef4deb938e277a6f8d00113b1403e4e389d8a0233c548088b0a9e2b3c548078af69e2b3c546f88deb1bde2aa278acf1515c537c68058df1201a29b2805d0092016295a804d0072012290a803d003200e28b2801d003200a285a801cdd7200628126ebcddf1bae27ba6efd0011bbe276a800cde720022722762cc51189e1eec0458ec49c6b310c6208d6d009238d401750518d9e0a3a77ec21b0c4a18bc1098efc9e6713ec09e8f32a09f16a42138570a02f1e9c2b24ecb852a0a4a6e5c29503413c461a581489b9f0d841a44ddd9bba373a782cddd12aa3c14788896c9bcf37746f38dcb12ad404e8098eca9b03360480b504da026405a825cbb7178d41265da8bc6a08f2edc5e25045976a2f12821cb99175141065cc8ba6a07f2d9c6c9503d968e2d6281dcb4516b140e65a38b56a06f2d145ab503596462cda819cb25166940c65808b14a05f2c0c58a502d96022c5a815cb03162d40a66ec8aec9b6b29846da502794c636d2812ca371499408e51c8a4ea043282c510501f941a288a78ecf1d13f5407678e89f89b9f25546f34ddd9bba373c4954ddd924e25026fbcc171bed376e60a8df69bcb305c60d4ded982a306a80dd01b13c5367e80d89e09e3b406c78e89e49bd337a44e5501ba036367c6f68de51bb637744ca501b9bd2273a80ccde9139937de60c8df69ccb302c7324ecb97f63b2a80bcbf91d953d265fb8f48a02b2fd47a44d8197a63602809cbd11b013c6e5e78f1a9e272f3478d4dc79796371a6c9cb751b2537265b98dc89aff2dc46bf8f1316f935fe6bf8b88a0232bcc807cf1515bd37665588dd89bc32abc6f04de3955a378a786caab1bc53c5e5538dea9e2b37bc78a8f17154a3c3455b4f179e2e2b1278acf1515a536d653a8db49beb29cc6fa4df394e237ca798ca6f1be53c665358df09bdf40346f78f1914d23cc453d4f199e322a22806ca53201728fc804ca29200f284c802ca01200727ac6ebc9d71bbf40044e24de792d63c12800cf112002379c6ef898d12d2375a800c9b5136d3c464a98dcb924e24f26e6c8bb1b99362645c8dcc9bef37dc6c48dcb184936266c48c2c9bef37dc7888dcb18453c466c48c2a9b0336045f28f1117b936066c08bee9e373c6c5f18f1117b53c6e6c08bec9b8f371c5f08f1117b1371e6c08bea9b27364c7898b809b2735fc5c64dc99b923c4c5bf4dc99afe2e2a787cf0f1e262dea787cd7f170d37666ec8f0f1e1a2afa787cf171599376678a8ada9bc337846ec8f0d1579376678b8aca9bc33c5456c4de39bc637847868aba9bc33c5c5644de39e2a2b5a6f5cdeb1bc63c3455c4de39e2e2b1a6f5cf1515a936d66da8deb1e622a0a6f5cf19152137d66fa8deb1e622a026f5cf19151d37ce6f98deb1e6229fa6f5cf19151937c66f88deb1e6229f26f5cf19151537a66f48deb1bb626446f14de9936a26ea782cf051bd237846ec898e9e0b26d44dc4dcd9b9a3c147878dc91b26371c78d4e39895638e43e04fff874600fc3dd4ffd96da09d45b54ffb9ade0f741ed4ff99ade018402e4ff78b523c9a74ac2731d293bee3df84f11df53fd63df87350952133a776cd6d1dd93a1e6b88e869fe71b0c36786cd1d66098a730c04700961d142704d879b0e3982751c7bb083a3a8a737cd6f1cdd39c673887bc9ca70d6c7294dbb9b761efa7f8c7cb0ed61b743ae4db7885614546db4e178f7611544208e169fdf1f0429a88430a6536161388d8505de0d5c1b24fed8f7e048c40381249fd71f2c19488290649393e72787be9fd335dc0424fe786521f2a7f2c3210f953f8e19587ca9fc30afc3e44fdf8a921f0a7eec5450f853f6e29887c09fb314bc3e04fd78a8e1f0a7eac5430f8535f66be85b89fa713443df4fd1847e1f127e7cd730b853f3637a87c69f97360c3c74fc99af617a27e3cd8506c93f1605487ba9f87114c3dd4fc19aee10427dfc6650f893ef66b981949f77058c3e04fb99ae203ba7dbc1610f813ed612087c49f67090c3e24fb19ade01727d7c0a30f753eb605687ba9f5702943dd4fa9814e1eea7d3c0ab0f753e966b6802e9f470b1c3e44fa1858a1f227cfc2c30f913e766bc81089f3704a43df4f9982461efa7cbcd7500b13e5608f87be9f2704943df4f91824e1efa7c7cd71092d3e366be818a9f17057c3e04f8982ca1f027c3c6f70f8d3e1637c87c69f0713343df4f81899e1efa7bfc4c90f7d3df637d87c69ef736143d54f798ebe1f2a7bbc7630f953dd66c387b09ee71d6c3e54f718a5a1f027b7c6f10f8d3db63b287ca9ed71d843e54f698eba1f2a7b3c0c50f793d9619187ca9ec711ac3de4f619ade0f6a7afc46f0f793d7623287bc9eb311b43de4f5b88ce1ef278fc4690f7936866c383729e8f0b2416787d49bb7376c7a3896f12e2259c4b28dad1b423d1c4b78dad12ca259c4b8847b12a2255449f8f1f1246108c4924da18f7603444a78955127e3c7c6cec923012624927a3cf471b3a25444a78da11b3a253c7ad8f471eb2) (ReplayFast.packedGroup 6 0x3c3687a8f0ca2db36248b6900914b5378687a8de0a05343d48144d9f9b12367a6f4cd891bd140068b68d892001406e6c4901a9e2b362487a916d1e29400e6c4916d2005401e6c4916d200d40468b68d8921ea404458e4df1a2da36246f8500b9b1245b480551b9a2da36248048a549baf36248b68dd69bbf36248b68dde9bcf36248b68de69bbb36248b68ddc9be745bc87a8dcd1ffa37ca810d01d2041407e80e901ea09b37348264d819b9a360278dcdcd1e353c4e6e68f12a08745bc8215041a2de41026e4cffd1b91364e7fe8b691b2546de8b78b94a36b45bc5cb51b3883a107c6b351b1883a107c6d951afa09e16a46b384250ae1469e39787330fad3bee3df8efb074213c48d351ad8ac2157c6b551ab8f82142c2a98d949f4f3e9c3f48fc4a35332746b44fd38f7e3f4c8d3c8551d9946965828efd160d468e3dd827300663eaa8d0ca3b02da28f28cfc20f007207b2718ce3100da1f028cec1bf038a35928cdc7cb0a3a1e147b951998f3e424a8cbc96708f625926cec923124a367420d87baa32b037406d8ec0a2d341a48b48d66a3272f0c5d58baea3231efc1cf85931efd463e5dc915f177546368b68d891bbe3d3c749518b82ee3eaa8c4c20b041a1f528c3c6c30d5d4616035806d1d55460e3dd8fa90fe23e9a8c0c3a5073a36628bfc7bb007a09e4753517d9cca405473b916aa2f70d742b8517986ba1e7c3e5517785ae1f228bac58d0b0a1eec78ec06b0f8145a63e3876922e7171c754501d9b1240748b989d522e245a478e51739b3e3c728b8d121138145be5c7909d172136264c487c71c72262a6e6c74517bd45b68b68dcd1ffe36228b6c7bf1b1201046e6516b983a37da8b4cde9203531be6378c6d1f89459e18282e8a2cb3d3c4e15163860a3f828b0c4af09f6139a6a2cd451a9e19f28afc70d0e1635aa8aec96701a225928adc26f04cd33f667e8ce11acd39067208f6ea197432c3e15159809245526a1c79d0dae1d9a6a5cd4b1a8619fa8abc7850f123f8a8aac0311f49454e6768cf71eb545466708cdf1eb9453e7b18ceb1eb9354e6a48d52a29b1f2c3c29100a29721047455149a28220fc8464ec98f7a35ac1d68ec8a28f1d141db909ea28b1ef423983f31ec5450e18382e89cdf0fe4737508d8f82154484651418f8215442528ef4a27f1d141db8614a27b3dc46948fdaa277069c7de513984f61aec3e25137806a3e9272dc7bd07fe396a89ac47f08fa1f5a899c4ed095e36fa792cf250c31361e3c18d86a26313b46b5512f8cea43c433f8d0d1ad544b627784e2a25735c46b351299476156451e4f058f82154c1f38dad8f823f644298fda9bbb37746d68f04a24f2b9457c512593ce14144f4512397721c345dd4c639f8a318c7d5512193ce04e44f44d159a2a1f0a88fc3b70d9a427c88ec68707ea19ea88dcb9f175d44666f68ddaa22f279c27e89e8a22b1b4436087d6a227284450c51118f8612bc2738d2d1cf5443e3e184af1fbe34b4273510d81961ef2885ca3b0aba28f2752cb491d4a2d2a691cfd71a463cba6c3c7411b0d442630c88690c35441e4f384fb13d144166b98d649a2b0fdc33d8d151fad440e7078fa8a2033dac43b8f78a1f7153c87d4d5f876e1ef269bcd371abe1f5a87fc96712ca037c0728d68a1fb3e3c6b350fb8aaa1f5a87ccb4116a53b9666b8cd319de3b9287bc2870f7943d65508dc3154543ce026907e99d333c46748f5aa1e3173c33f8d4f0c3d43be87490ed9c3219ea875c5cf0c3d43a642483f72191439e137825ca1cb3dfc6798f80a1c71cc439b87d6a1c32e8c86fcbb1178143761438f2c9ba337446b450dba09a3c4c73290151bda39dc6ed50d999de33e47ad50d78aa635aa86ac5531f81434e130882104b9434650c8a2ea19f433c43483af0e8a186a867c3af0e8a1862866c3e11ec1354e6a9867c9c8f1ef41ff867b1c5a391c7b150cb8aa60fdc7eb50c78f7a1b3486350c99c3235ac2e7867ea18f1ef41ff83b71eb934ae7548d2b1ef943163e184af0aa23f7a861c7bd08e60fd47b150c1866e3d9285fc4751c95343e7b88d0f1de942f631686290fad42ee2c2857aa173023c0488d649b87370c0ce87c4a16f0bcc01e81e6a16b023c0489074a16736646b350b18e823dd2857c1351df942b62c2857c9ab7356c3eb50ab8f7e3cd48398f98a1533c941828614a14f03a407387d4a14b0fcc2398470a14704446b250a18e7e13cc271509f8c2a18646a28ee4a13b1b943e582ab0f91426e079909981fa3ee284bc7bb011e41e284ac0f302163ee2849c7450e4542466858d111ec5423e3dd83e508e6389a6a6cf851a9a3aa2846c4a51fb1422e2c2857ca1131dac7b44d8b9b161eea843c7bf026e00ec7f650858e6a1cb2841c1c3012241b2753c7bb02ee3a9a840c1991f7941fe0188091021a3e9283ec58b0b0e1eec0478e04a0f716943e150798f7605dc0308faaa0ef060c2bb507585520a9c6b24f959f2a20347ab5073826a04dc6b450718f7e05dc0798f56a0df1f2c3b486d71ed141b601981171f4941ae2128f60a0d31b7436f8d66a0cf17447e750658d6e09ec3e250638b0a15e2830c42d0ae13c663dd8fad0fe63ea26f9d00d204a291c8298db514b237cc78b902914663c645739055206229246f18b0f20ae39fc52e8b1f165e37d46f08ae915fa2c445908b312072))) (q (q (ReplayFast.packedGroup 6 0x38727fdc3f11ff54bc677290cea5df1eec0649258a5db1d1c16e872aa5d70bec3e387350f7d4ba63cf9230a037299c94c8a64a087410c80d92e713b9406e80d89f4a5cf279c4f4881313a94b9683490fca5c70d6c970c21f21cd4b7e24084871ad5322e7db8c8b1f754b763cf9230a5b70ffc90f52d98dae1f1a96bc5d10766359a96ac3ff229d4b4e2d185709c071eec6b290b91c054b460d18fbca59f142c3e151c38f7e16148e1515982264562966c7bb04f200f479552cb884a109c6b352c987be3d82963c7d70aaa1dd47ed52c58cea21bc33b52c38d9e1b0c13252c18d52071c12e52bf93e23d3c95c52bd96622f0495dcb4117622d4c93f9202a573270c6f587bf13e227cc89089d5201d4a7e0dc929ea56f44f46b552b58b4a105c7b152b39e6e2d3a958c7450e59399e3468e66a55f1efc27684a31f014ab636392ab8d9e097a954c0411b314a9e0358fb6a54b17248a552a39d6a4852950c2710fa94a7e13682649bb319547544e5b8f7a1b3472d4f0d947605ac51e51b58ed246d26adc5a50ae13f2e3b98fcaa047408c5128a329ac7358c6ad4e5f9cbe15d41ae87caa36b1f2c7b488631ed93e4e21284271b6542be93285729b3b1ef44a78d9d1bb938e625387bf1c7212948578f929ffb3ff48da4d939b2646d2820cd9320813cc67988f0c9b3f367c4fa5043a03627da8dad1b5208543d68da8ba49aff35fc5a68b609bc3378487a8dd915dd4a766f08aeaa36f37845744d7f9afe46da6e4cb651b914a6e3c487c2a5334a640bd87c10b2e060c3dd52998f7e16543e0817f0b321eea93ececf24f949ee624927aa4bf21b492f523f999e48fa91cc86d247145a68b487c6a4d718d49354f0f8b523c3a8acc08922b145268a487c0a52f14541f0906aa137042c84d506d839241b294aced706794976023925ca013189476d862f2011483e5dc8bbb1dce483a84cc2a52131361e3658d869b8b370c6e24deb9b1237aa949c5f90bee359a948c76f1ed54a3e3c28f6aa51b32c43ea528b85460a946b252898a2e3da2943c7cb1d623d92942ceb11f794a0e3b487caa5030a843e4527f96c6372293ecd6709621434937527ba0ea44ea93cc5a3213d49de1da909ea4eb18d43c2867aa4e73ffc0f352718f7e0e7c8e1526f893e3e3a880d1010f9549b627884e49ef71de47bd526b8ede14448f752298f8248a47b8522ba4561f1a934c39b1b31499e1438266a4cb024c21187baa4c73b3c39252619ffa410292fc5a30bf231da92ec089021a4552920d23d24821f5292dcddf1bae3a4c89089d4a493492479b87c498e31ad43e24c6d98da31c47c452598f76019c6cb52578bd617c49265255969e494e8db8b5f1afd49462c6924298ef49342b84c7b98ea31ec7c44c7398e631dc7c4524f8f76389c41b8ebca26313c4898524d8a3614646b3524b9a5e35aa924cb4904962d2a8c9cc5518a6259c4b290ff01a61eec8cb87bca2d72e6c5cf8bb320964134732916b1cee40548c98f12a48f16943de52458eee3dea761cec3248715d44308572a4832c1410c8b06a47f3b3c2e38fcea47b2c1c10a8b04a2df2c144118b06a0bb41748b7523b8b4615e291cc5f70bf2359c28c8572a1d71b0c87552378f7a1b247ae52358d6a1aba919c7bf1f361fbc7c852318ae221342bc522f81a212243dd522d9fae21647ee4fa79f4e1eea915c4a70e6a3aa2914c85b1dbd32866508d68a44f1f0c5128f3b145e29128dfc7bb127646fa870d1b521c148963e384a31d51488e27684af09cd488639e87431b55487e3e1914f1a46391a90ec6410c8a359a90dc64507fa3d827a3c0cd019e3d1c7075219813e028479a8e0ea42f292c5128a2e9ce739cc3de5215876a484e1cf8d98a42344a48858d6aa41f0b4c3ea520d81e604aa8d6ca3b235a28f2905c1eb103207a2904cc6518ce3eba903c087011235927a2cf351e8a35a2902cb5317822d8c5d88dc9240746d45d152018b0a162c3df811123d947fe1f28d6aa3fb1f241838fe0a3f71f241838fa0a3f30b543e451f7885a10ac6b35099822a42628f4c42d23d147d62c28f70a3e71f1c71c8f6ea3e314748f7c7850ecd362e2d28f2e9f9b3f343e34e319c62362a8f6c7bf05e6479a8f5d15f1aea35a28f4c5850ae53f367e688551ef9479e01e8f569bf306ec6fc51e58072460a8f1c7c101e605dc7db51e184f242da8eed1dd1ad1477e2e98fe0a3bb085c13c803903d1475601c8d68a21b161c217910d23a9476e37f8fc89e173c2c3e051d98b4641828ebc7850f8544362108429221a1eea831c5a320c547563dd85850b161efc01b8fa8a3a739547c94f998b0a162c7cc4f0b8a2e3c2a72ace390f8d339e6738d3f1ca947465788b0f15ba41528e7c03d05ee079a8e6cfab18e63ea2896c5a12259472e4f389e9027a05046b44ec788e63b1a641cf5719063e6278fc7bd1e3e21147ac4c859f6e32147c44dd39b22374a8e4c3b71e3d471e06680cf0fa9471607880f91f71470e3df84a70e6a3dfa8e0c49d0f8d46fe6ee8de722ba253a8dec1e5103e07b28ddc3371fa140266bc8d6aa0330d742bc50db81161eec211857aa1ab43546b5514b8f8a452c7df4dcd9b9a2ecc825919321b53c3e20b857aa07f373486d50139b9a404a7fecffd207d45be8b78ffd1e1d371e6e68dc69aff3ff46bf4d899b12406278bd0f51e2d) (ReplayFast.packedGroup 6 0x171c9aa80f31ea638747f28fbd05761f2291fc7c10a161f0a997d32f199617b42e8923ea6ab499416e82e526aa4a642c6932f1ead4d5693282dd05c64044172936905be0b847e1935703ce09c49e3817126aa0e7c92687c29ce333ac67b84e2a65f1f0c28d8519249a3ad49544d1ba18e1f0a9e2c2e105be4da486082e320221f2c93282dd05ca1d1c9e282e305be0b7417282e122ce1f229e2d3c50b520edc98684e11b22346c7dc932f22721ad40f38c591c3a09949cd86cf1ce2342468053c78f96079c1278f651fca0cc465e8ca89a03340475a909ea65f4cbc7058ec6a1831f2c10f90c0a78b0b8c16f82dd05ca0b848a187c8a78735dc6b553c189ea04aa9cbce1726ae4e5a8a3c3b70d9a34248a35397a72e389a9dfc1f704bd447e1828307223d4ef61fc8eb4a77739547c853b9876e3b626e6c61b1076187a819c6251ad54dde1a08fe2a51b154c2a890fb0c4635aa954c3b52551446659e927f169e480c9298bb1173e2f045d78d81177a399478d9119202b405473b51bfa37e4a840f751bf996246fa654c1e703d632a4946535399624d4a8dfd2a10faa329c1325353a5421f54653825e99e340447e18cf126ae09b40f353559eae47b49aa536ba6d64d4a9a0d341237d4dd69ba937720654c269bb90f52612373292dd36b2682496a6dad37526ee36d28b5d37722d54ede9bb8dcca31b4dac9a0918ca07f4ddc81f5057a6ea415a8b6d34126d645b281ad375206939fe9ba8e7ea0034d048005003a6824dac8015007a6824dac8034df1a68237c2805d34126d6402a8dcd34126d646e26ebd34126d6375a6efd3411bbd37769a08ddc9be74ddc9ba8df29d274dac7495021a6d6408280ed36b203a282c5114e65a6ee399273bd3771ced4ed69ba8b1ea7674dac50453b1a6d6281a9d7d37516414eb63cf85230a4a3ad439653ab83de44e4808935503d5461e2f79186a7331c842be4f518b0e3d449cc8e169d233a447b153a99b2a1f1a9d3c03503ce07ac1278efd226e0ee488453a59c323a229d1c4b11cc14e8620b8ec708b94e7e3de828704b54e7676b8f70a73709743ff826499e3382c67850d78aa2435a9ccd357272f44e40f35395806a025c71a5393806a4c8a9c8c6cd227d4e3e7a9825aa30f1ad43d18421230d3b263d184210af9430e3de84170d9a430c764501184e642da78ad36b26ea4d0478a905726f240428bed3771b0245f29c6d36b26822844512916ca0f741ec2b84d1fa62e35dc8af4d199a32347c754538b948e284480651e7a5d61cd48f387be9e3b1da43b58f1d0f894e261db8d09213d4e1e0b487d4a70b0edc3a284e2a00b401480d53839caa4262944c7cb0ed64a229c0c81b03c9422e2d2850b21154dfe63c8c6719414df63de8747060a0c1c36483b70bde16a4990537b87f24d72990cd0926414de68b78af0a6ef301494d8c06a6eb2c649ba8b190c722c6a9bac7c504462c6a80fd36b1412407a740ca35242d43de932841721ee3a029b9c5570f854dc60b6816b1ad133c62938f511f8633c4725536f86ba15ca9b6cf711c963f6a9b5c9fd13fe4da628f87c2a6cf33241da93469bcf1b3c79652bd975e2d3c95e4d9da68236749b291bf1272379a9b2c27326994d8e6ea825d21a61b3c0e38e68a6c33d4c3de535fa4062ec29aec5eb0be2359a851c11321454d6e82a9359a0a63c5a9abcfff00821efa9aac0411f854d4e9a08f4f0f7e472c8c9925aa6a31eec03482791f4d4d3e143808b04bd4d36143808b04c54d2e9a087bd12a245746ef53499ace48747e753479d6a44229a2c22d04b54d0e9a08de7237d4d06491926512494cfe8db8afca67b09bc0458260a32f144c28a8d669bcf379c6ee919712a14cee718806b1f7d4ce6395886d0e514cde77e8e68a66b39547545333822a045c70e53318226044470e532f9d7a389c927804125323d5a950c26925414cb6633931e9db72c1476d8b06a35b2c447808b05160e4c2c5728625235a4cae80d8a4514b14ca65829009160d4af69298b9e9edb3db47b94df58f7e320c8e280351ac93cc60ff81fd03d54ade79f92b698eb3f4463a8fb2a037406c7984db5a036408c51a8db5149240a452e90311bea39fc8db903715fa4984588904516424af481f4f17a0363c5a993d01b1be9409e80d9026a64b406c6da4f15a0363c52808d01b202137ce80d8df2a2071eec64191029edb217c7b64f25860a3c92750c79f1d413ba610f826d1dd14c8e04b80471f494c86364909e9f8f0ccc7e3531f8f7600dc78c51ef8c8647ba819cae515fe3c048158b2120662cc481b8b4124c22d4c822927f21c240fa98ec3b709c149be36d926ea637292490b8f3b22254c6636d8f20a62f47e48bb8d68a4db0ebc936510f85ea3b8a888c7c32222212488753158be249da989c7c30b4649346b384b11cf54c464f3850913d14c3e2e786831d114c361db85a91db94c2e582862f160d4c265cd8b9ea3d745dc8f5524ba1ca492c7c050c7a18e16b43de5307866a3f1a982c50b0b46418c42890baa193447486453038b02163c3eb5301875e13c427151ffa3fe1f1297fc39f1acd4bf66bd8d6aa3d747e48f54c7398e6496297dc067015d4be63e49163060a32066408fa2a5ef0fec7ae51ffa3fe386a97ac51d25a54a963e286832549458e8b187c8a5cb3324666849d09624b92979cc4b188a)) (q (ReplayFast.packedGroup 6 0xe8476653859dae3f9a9e4c9d5279148fe91f8635247e1f0c28e87c70ed21b5c3cf87850ecd32ce141826904bd48fe91f87c70f9632cc9c287c305c60b9420f8417083a1ef47679161082e1ef420e82e305ca3ad46b88e1d0b4612c47309136a2c34e8c6b88e1d0b4612c47309136a74f0fa46cdc77b1b353aae75585c7236536166b88d84a1ab4c3c8748e1921a94e163e18cb3270a1f1c20f841d1d9e4e9c17082e30f8e48fc65987c30f9245842d1938505be39d415d8fbd24620b8417184210f960b7c73a8e230e8e168c888825b0d9e107420f8ecf0f923d443908ca50e42105c3de85a305c60b9489b83b91cc242a425885d1236532969d18d710962359479784e1028a38dc1fb83af1eca43047d88e191ad63b5c2e48ca4a74f1f049d58d859d6a4e8a652ce311dc14e8e20f93a32365458616f82dd05c60b9417091430f914e8e7068f569ea344e435a825ca75712c49374cb3a70a1f2c3e382dd05c61d1c659821f045a4eac3e487c7247e1f2c9c28cb30f86168c863822d27523d4411682e305ca050c9188e1d0e421c746b68f5727453d469cb8f510b1a0c1c182822d045208ac91f87c705be0b7417182e50e8e458416f82e51ae232946c251619c3a00d489b8fed1cc245842588eb5006a44dc9d383b901ea37d49e084e29ea3168c2bd53ab8f824eac1f4877b0b0e4a948088f5126da33ac67c91090e4215ca652ceb520cd4e8e89b93a31acd36166b893551ace36441da8e2ea7530ff49644cb3a70a32cc3e085870f86168c2bd4cb38f9248fc1708cb30f964e143e185a3272e205416f8e7527521f1c1a08d85194932ce91f938527521f1c16f82e305c23d947f28ed719661f0c76482df05c23d947f28cb3247e4e149d487cb0f8e0cd46524ec98f8245241f485871e7e3dc424f85a31d924e6412d825d227208dc65b9295067e373c36787c30b4632f43a38e23068e0c1c6799279076a3832652c7c9197a1f0c71182e305c2461c12d86cf04ba32942d1939722720b741728747060e0bf488887d519e63af436d8e0109ce138409f83b51c1a3a1c9dd8f8e9d7b18dc7068eb5076a485495484e3027e3fb2679c3070f860b843a390ef1a2a0ebc7388e2f09c6427c2588cf31dde3ad41ef8ebca7530b8c1708205230e096a9d5d23f0f8e0b7417182e10f820fa43bd858727564ea47b881f71d2e33c489c825ea72f4a642bd4e978b0e1f1c3bd83e905c60b7435a8cf0a79337c49e4532f9c320f9475650bf876a49f29cfc41708424e7a9e6cd03083e144c76791971d6a3d5a9c2d3850f8e1f0c8ebc41f0a32383465453c5876a36629c2d3850f82142c3e152698c6243ba9c2d3850f961f1c16f82e50e8e49a43e1822d26d221846548d6d076a13849e28e1c9953146428d8eb5249a3b3c7ab4d07a2721ad412f5269a70a49a468382e105be4da47f28cbd0f963d94198833505ba0b8c17287470f8614644308eb51c1a0ed490a92a91952138a934d385247e0b8416f936921821f1c16f82e126d23d9476b82e30e8e1f0c28c851b230e4a9475a825d2272419c28d85191d6a218492683b524d2475a654cfed027e32a2833c5c70db2419a8ebcedd23fd3d5e2e39066a70b0b7416f82e305ca0b848a187c8a47f1f1c91f93851eae1b5c3b4864d0f3e475c3b34f57a47e49947ab93cd0f7a42fc9c287cb012e3874116821f045248fc93287c705be0b741728747028603cc9aa8d910f924cbc6d48feb0f864444918857b1c5e139c76b87990f224a642c68583075e4a948ff8f911ad6386442086b9088213fc1fb8e971f813d5e3e085870af6168c3e15119a06e44649309044a17f0b7c16e82e305ca0b848a187c8a79b48fc93293cb270a48fc3e382dd05c60b943e5821f045a4f343e0877b254a161c3e0877b07d249949d48f71217e39542538f57272d4f369c287cb045a08a491f9265279a16a479487210e221c743e48305223e4f3c8a3511f8b52499416f82e50e8e0c14997911f1fd60edc366930d27223b5c7758ec70ce611c29e7c1431ea54f3616f82dd05c60b9417091430f914e169c2923f0f8249942c3857b0b461f0a7abc09d1ead4e1691f82e105ca0b8c16f92650f924e143e185a325b94f2e3cf8f28a70b1f2c73a93850576050c7de87c31ea6431a9e4ce9322ca496a8c3c631230d3d5e04d8f56a2332bc45738f0115f24ebc8e88b31223139be1ef8e6e9a034a948ff5269874e49a29e3cd491b994d5e27d84fd1ad548fe91f851d0f8548fe17282df24ca4da43e582e1247e3b5c7f387c70ef61f047b282290f924cbe15e87c3218e4d547a9523f85c20b9417182df24ca1f2c91f822d0f924da43e193850a161f029b8ca3b26e228f291fd23f07d21f0499787c8a49f4a4c36386aea65f4da493287c705be0b7417182e505c24e14127932f03cd4e167f28d1b057a0aec04a80971f7a4d546b24c59875249a69348d66a2332d049da8b53165a4462705ceb5228d4f166c8935581e63ee291fd23f05c649943e382dd26aa0b8c3e5926505ba0b849e280f31c1644e435a81e718b238749cd8d1a9c170b8416f936921820b8c808926505ba0b943a38e0b270a0b8416f82e305ba0b948a187c8a70b16a498693851d8e493c75e935703ce3fb4138813f278d4d563de935522724cbc0f35355812e0b8416f936921820b8c3e587c71d56) (ReplayFast.packedGroup 6 0x79a6fac72710e61c8a854d11724213d46767872aa5b34bac96c872aa20f24e43dd89c30f7e3a4c92d91071e0546d63e586d723693cce79989e8a383071c90a4e4f961a4ed2871c1f303c942860e392eb242948269048d689b0f403c7494d1b828605146b2512d94b246dc80d93749cdf146c73752e98a3a4ba27ddcfbb100e3e22837ce9314354a869508d349cef3a4c8064f49a716291474991a12395371e6e38f491ced4d6e9ad9056a01741549949056a71b469c3954f2595ce2be299bd00d26b14afe59e901f961a4ed45964e2fa6e231966bd92109d3f279c4f491cb1aee4d5a9c5ca1b27154d069b487c31ba7168c918538b944a489c517938aa2332cf492a53ad94b2406a6d8ce93143628ba864c05f1f613c8e06c87d4a60f05e49834d3583de1fbc0f64f4da08a480c86fd0df207d344e3dd83e51d5a344c7a68d351c4d4df62d19132a27f48fc3dd82e3227e40443df50b79772347c5dd513fa27e168c3e1513fa47e1eec89f87c10f8e0b741718273216e079c7ff91c2a27f1f1c17082dd247e1eec89f87470f920c1c980937d0d8617bc3d182e31e460b7c17287352192421436c86db23ee09cc3578c8b1b6242dc0f386b10d663ffc01993ad22324c0470c87c3238a43bc98787810f0e3a2494d8d6b1cd617546bb8dd309cd446670e8fe5253643bc3e1537da6fa168c3e1537d85c20b8c16e923f0f7644fc9be92151ffe40443e4830705be0b943a3930122321c4c9a082730116097c3678e9f1e4648546328fff20221f1c0a191c5275a38643e190ef261e3a2494d8d6b0baa180c6bb8dd31c5d4d063e091c30f8d44663a387c9060e4c0491f87bb05c60b7490a8fff2022446486487c6a23344645f98add247e4d046c49043203e4ecc3e4830713aa277495f93b1143e408c7a782e30f7640444e0900f1d26286c740902720520b8416e913f26fa022c74f92e3164e09cc12f86cf1e4648546328fff16b645741828af112760b7c17287c7028647148e18735142237bc9d68efd234a4cdc79290310b9e0edc5d58e7f1ad625446bb90071ad2291c6518a5f271a2ee4993901b0f8628948db910b1736402a88cc7c123861f1a6e9cd691946374a805d00b1e2e44629d6c4ed09463e0a89fc7cb0f3e1d1c89f871f0e264eb483787c6a27f1d1c3e587c721931e7c36b9084a6fb48fc3dd82e305ba1f249be83070f7a0c143a382e1219244fc2f6912d1a3544fe3de86cd076e16a489f909f0ba244b468450c9a47e1eec16e82e31e461ef43e483050f961e7c90a8fff20220c1c2d483b71c5e1d1c980930d2192361c3bf90a10e3e1c4c9d6906f0f8d44b693292cb1ae23a7a9bec7bd08524df2850c7bd0d9a16a41db90a1225a44fc884909f0ba218a4684930321c6393c965506d808e02248364e45a596359c1d98d98a4bb497470e4d018b5615c27d2c0331f4932960be827f260d322e9b485709d3f48540198e1ea3af4b2c9ce4f719ace4a5e1fd9296a73b16a4794885d0ae9382e3de8e0b076e1b3497b53cd86623f9a8d8d05520ad33f67bf8cfd245149ce286850f1acd485613981e6a47f48fc3df858d242a49cc9b487c107d21f1c784c7c10ef63c22939c2e124e646c43e5841f242a1f041f4923f0f7e163416f93cd045a18cc7068f65232e126c9ce53cda4e648fc3df858d242a4f343e3537394764dcc51e53cd8f820fa43bd84a7279a3dc290ad273247e1efc20f841d242a38343e187c71c02475c767849d1f1d485691f87bf24e6163490a93690f8648ec390871d1d3e1f1a90ad2151dae0b84171927324ca46c421084170f7a48fc3df82e50b1a0b7c8608fe7197a388c3e482fd0f8e4abc77d87c321de322c6525215a4e648fc3df858d242a4da43e1923b0e421c7474f87c6a42b0b8493991b1083a48fc3df841f0b1a0b7c86087c70e6a3b3c9578efb242a340439084331c8a4e8a74fd3a309623a1a722c49d1c89485691f87bf0e8e49cc20f841d1d9e1cd4396858d1df64abc68084331c8a127475a51b18f8e49cc3a3923f0f7e1e7c8d8841d0b1a107c39a90850bda485475a8e9f1d0e47047a8511996723cdc88c4f5189a6363a750c7bd0d9a0ffc7b15273a47e1efc939858d0f3e15cc2928ea10e8e3ad49518db3210a1f1a90ac7470e3e1c4c9d650bd960a42f458352c3874211d470b53138a423f0e2588f8ea55f1efc39a92aea1931b348644d198d9e1b1c7965273a47e1efc2c6923f0f7e49cc3e083e90f8645843e34c8b8d9e341a951ccc7254549ce93993690af6168c3e14e959d8e385a939c7c90f860b8416f918721821f2c91f87bf05c6431c3e38735255e3bec939822d0c6618dc7b28ed71d2a195464586db0962346274ad39b2272386477085c91ad609cc1fb8e951f8634441cf9312a4e748fc3df82e105ba0b7c3e38efb0e6a4abc70c87c3218e0c0c17e918721821f2c17182e5194a44e49398f7f1caa12749618ed72296171c9d49214a5873f9c71182bd21de3ee49614d199a323a1a645c637254638329d4c51b275132963df87cb0e6a4abc77d8e191d5a38c41f483e51ad64c3c95286cf0d7e1b2c76b87710eee3f9c7b28341057a08a46528fb919163d42652ce6b1fe93d467a992a104bd485675a92151acd4b0e89c86cf0d9a4b0c68387bd012e3872730c7a30ae545863e0877b094e48a2766c7bf09e2)))) (q (q (q (ReplayFast.packedGroup 6 0x4282a18c7c30f7e50c449d89c30e8e50a401e943320964b643e48f37198e32a41fe906b252e25443de915d24b64d0c6f5934b2762286c6f49043143e36dc1398b3916b6433493283e11e761dec5788bf315ba2f2480e8df52142071c8e08ee9213a473c12f8cb305f22c9c5d58cc31736438c846912d0d9e2ce479d89c31bd2410c80e80c901a2032c86a9399261629446da512d9f523afc0ba8f4114a2483c8198db4a0d7270c6f49043203a284450e90230f7e1f040bb8bf304e624ec9a18deb007a2b743a38bc91bea3bac74b81c71dd22d6c7d491cd1f5634d45938b39175638c46338b9b20d64e643de8951269645749d8925b14324e2c51a9217225950d67de82bb1ce944b69938a51205244b2a19d42904e61efc0dc81fd1a6950c63df9429007a1d1c82593a90f854f361a093cc9be71f042898d9aa4bf1b6c28c8499095a3e3a853cdc91b2532b63de83b70b5a396aa14c7c30f761d1ca1452a1837233aca1791892541373e57c93b31c9e2d046e74d01a4a64c2299bc7c1141e3cec99b52d985c24b626a0c7bb046e08f419791c71f4d45ae5a18b529973279c09f89e8a84f11342bd52ed942228948dc542b8a16374a858c78721614b6696c87bf28561eec01e874706ba4bb43e3942b0f7645743df87c925b2509c5788a5104e60d544e1893b268637ac01e8add1e6e1d1c5e48cb906ba37a4821901d1bea3bac85081c70be62d6c84e86d7239e34d47678b3917e62e6c94b89512696496c9d88a1b143e28d490b9023205232dc8db8afd2056438c5078def235a4ebc81b92610f86283c5d58b3915e229441ae8f3b148a4eb45728af922d641549ac87bf0f7645744e1893b24b6289480652ed8f7a4a5c3e3904b9bea42842f98ecea2d72e6c9da941716822d4c93f9203176245ac8259253209a2d3c7328b3d1bee2cbc80a90571e262c1c9858bc1043642da871c7bb011605dc8c18fab238e053ca17542784e600f43a3835d0372509c8718d3525d64bb40fd87270f8e350436d91d70f7a022c9b286ab0bf24a4c8cb8db71c6e340296cc7c30e8e0d74678942b0f764b6474b851b0a323ad296cc7470f7e0d743e087c919e2071c4e18de92086284450e942b0f7605dc3e3893b268637ac01e8add1e6e2f2465c917f164e0d544148273242a294469a91cd239e460c96c92ed18ce32b45d58b9b17e642746a086db27324e1c853942f26d228946ad87bd12a24d2c8ae925b276228646f7925f15e23bac7f98eb516b60ff46f98b07201217ec343867ca4bf497c9b250a7a38e429c3de85a507fe4b2c6ad8f5f19ca4932a17c34106623faaa15d42b0f8550b670c8eaca3ff336466991fea8571d1c1ae94290f8d4ea620e93a8a853168c67892310be632a2a13c1b903ee093469a5387947628f47839386a84b270c3df93592372442c799cf3313cd508e95e8bbca84312c427051eb977247ac5dd4d438f0a350a9abc9e726ae27a287ad0f522d5507e143941d9c3a3752a0dc275206a341aa0cc3ab09c54efe9df8d34a06b07dc69a513b845244ea6f0cd6b1c323f02725ce4b1dc5316620f8cc718b141ee932936920f54b96668852125c9409e8138de0a64b4c946f05029a04e40a26f2d325205139967328de49bdb39946f653afa75e40d2a0bd3af16654ece9d78b309b3f367c9d95043a0864eca993ca5f264d4ec64f993b09be740846f9539fa4ca4e7a639cc730f813aee94c8ebaa5874b0c3dd4f578c663d5a951ccc9254543de21090f6a6cf331c9b352b5a56a1ef293dcc4524f550569b48146a8274a642cd5411a13a0ac2675c2f919d54eae28693aaa5db4bac9764f97806e032c09b80431f2d503e9c9940da33a387aa05c21f267934066808f66a1ff07cc0fb8f2ca7a3259c4b293d121fd502610f826f21a5501e04592470af5362e3e183ff1b1550165a98b3916814e4e0e293929b37366c3e054038b4a453a78bc3fd2199432603990c8a37346e478b5365837209cc9b2940190524d3a9c9c10d27254ffe6d586b90cd94ff652893aca7f7142c2be53f98b46142c2b853f7948a40129f1c21f27c5406e59c8b3c9c171ef42d48e0a9f6f39547db4dc1843e37028b6d16d20354f5628593d4a7eb411486f53f39d2637ba9f8c21f253d493e35a8419249d4fbe96f9182a5734ae49d8536fa032213c9b753b5961e4ed29f6cebf0af14fae0ba87d4a7d3168c91853e788564a4a9f2c27303e14f8e1368262a63b16b498e4cb1996207929f0d2eb0e514f7e4b380d512c94f762fc85f724f94f6e2858d5aa7b30ee483f4d5ba596356a9ebc0cb026e3e5a791c96501ae3c8a9eac5870af54b269648d66a58f4b1c3e053d39e76289a829d0531e2d4f466bd92dea1431cac8508df49dd71e8c8a3c5ef1be93c9e2d28f26a79f43d45d8511f9d6a37d28e8cb050c522c1a9b5c62504263a7e78b8e9f20a739dc82951079272270c8838e931af64daa819cb05160e4c2c819516fa76a45bc8e84cf19bea1f1a74bd3bb0116491a9ddd2650ae13af69328570a63b12c498e53c79aa24f1a679ceb524f1373e5a98b2d24fe2cf46c99295a4aa4c22764c7bb007a09cc7649214996f2974993539997724c5c5dd4ec9a12e4672675c35504e24c1a9b6c5a3249a48c290ac03d2429497e2fb86ab24bd3286096814d1f3531a66348ca0a78327c49d850e3a1c6) (ReplayFast.packedGroup 6 0x4b6456e87c90f7e275480793b1143228d490b9029206a427415490e8a06b2b744e18de92086407483c8a0f143a408c662893b268637ac4ea900f2762286451a921720524b64a1494330f7e168c3e0850b0f4609cc59c936501161e7c5f98b5b1e6e1d1c5e48a25244e3aac0e392f1206a087c5288cbca1d3168c3e0850b0ef61e8c9b2827301161e7c5f98799007a3cdc3a38a252222489c75581c7038a467483392f10e5238746b78e1905f61cbc130927d03ca1b3c1da9367261e43a4877909f0c52435c3c083e71e7e34dc7e04cbd964e283c5cd8e9e9d57283c59c936501162d6c5e492e1164e2e6c5288e9ea0f33314a19808b0f7e00f41398cb128521e7c3d187c925b205dc67590792836460c7958eab019a055c0ad815d197a20b415c82b5055241d48ce8ec91a6a097c95080b91c7645549bf81191f3932f67f38cbd21c53aae56e89c31bd2410c80e8cc512764d0c6f589d5201e4ec450f90231422286451a9217205250cc04587bf0f8245fc59394290f3e2e6c96c87a316724d945f98b5b1e6e2f2452890de99630bdc65852a19a6a097c6619352998b50cca1487470f924b643df8cc50f861e8c3c887990a16476ca0d92a0998b4b64a1487a328661efc3a387c90f82506c95087c29a8b3774807541ba8360aa484d541ba72605dc0458273007a497470e941aa5434ea43d193650f3e168c77292a11ae20aa475a90c120ce46cc6b383b51dba42cc70c844f1d594a869d481770f4609cc9b2808b007a4a849d485a31dca1e8c2b7851919523ad46658d6d076a4d9c70e8edd09c242cc130853d0a72111c21f86cf1a8a3782950cc5b28360972756c4471d59506e130919d1e7b01847fc80b5015d316e9b285a31dca09cc045822b1c3a46746b6921504be3b3c97586cf0e523ad42588f8f09c2126430193a4a06b09847f286cf2222388c87752df8f7a0ffc36683b70b5a3d6c98792dea76f2c449d95433a8661f0a71acb3920b150cea14879f0f221e64a1993690f761f2496c87bf1c6a476ca1a9393195938d63dd8cad138637a4821901d12724d0c6f589d5201e4ec450f90230b461eec9d494290f3e2fcc3d1943326d21d1c3e48bc925b21efc71a82a705520c7c7a98b9b1baa2ce436782871dca4c3c9db8b5b028a40d48ce8dc1164d4ede3e0877b07d2161c95b4e359e6e2f2471a85a327521d1c0dc942122764edc62d9394a76f4edc79e4e35a76e48caa1ac14520ea05140a1919d1aca3874a1a51dba7521f043bd83e90b0e476a919cbf316b62b743e08a11028a050c50c8a51233a2ce451a92171bca48cc8d38b26a4672e6c9a351a7843e4ffe136939a9e7b346c3e054338f8650cc65687baa86750cca1487c925b23cf43e1909d0f761d1c5e493ff054e0aa47a982b517722e6c5d5882d0f461e7c5f98b391cda2c9c5288b5b0f7e33ac4e18939268637ac3dd8add1e6e37a4821901d144a40d48908301061e4e4c9e08e1d143e37548118a330506379498d9387196e46dc9ba93ad148a28bc9db9112a7ff1f043bd83e90f321e449d485870a1637cc75a92291b2a1ca42a785550e5e1bbc9ff91a69e7b1f0c3dd94290f321e449d48f3d285250cc3e48bc925b22e6c512879f21822c9c59c8bf30f462d6c4e18939268637ac3dd8add1e6e37a4821901d0f7e29449db8a11143a408c5198de521be403c4ea912121364e4c098812f2782387450c931b1fca3d945178cb7056e46dc5dc8bab26ea4eb45228a3b02a205549194f3d8f821dec1f485870a16476a81aca2514a2270c49c93431bd61eec56e8f371bd2410c80e87bf13aa4edc8078a11143a408c5198de521bd39b610f8e6ca3b745046f98fdb1d6a153c8338d6718b24adc70c85cf0b9219b435c92c7251a476a86fd3b126364d1a9dbc5a327524eac9ea8eb520ce46ca9a3ca2514323a7c5178f4899e7168c1db86cd263a42946794ee5875e3b9427084b1268d3c065788f0115f24ecc5a08b5324fe480c9db8b9f24a62d3c59e8b2d1c9e2c14583930b043642dc8238bab21bd3a7e5788add196e46dc57e902b1cfe40dc93093ad15ca3c0457c93b316822d4c93f9203276e2e7c9298b4f167a2cb472793b5160a2c1c98590550c4a084c9088e9e9e934e2c7a48a451d2635ec85454338f8650cc65687baa7e306e49f8826d206950ce4e18de92086407449c93431bd61f2418889d5201e4ec450f90230f7650a496c87bf050e50cc79e82a705523d4c6ea8e1d006a38d43e187470b464ea4a108c5a9e7b1f0c3cf8bf3050e4fc45938b5b1e7a0bfc18687bb15ba3cdc5e485a314a23794a0d926527aa1f045088ceb2542286459c8b9b198a32e451a9217270e3a4c65b938b236e4eb48178ae51cfe3c0481b93b324c22d045a9927f24064edc5cf9253169e2cf45968e4f1bc64d64512900ca837294414393f116b606e4659941b04be2ce41388eab0f8228445f98b271e7a0bfc1868add1e6e2f249509387173632e47498a1b146a485c65b91b7205e39fc81b926127164eb45728f0127662d045a9927f24064edc5cf9253169e2cf45968e4f1bc64d64512900c98b71d1c6b68c5b1d9e4f8479854219d6a181ca104eab8b461dec1f493ab1d564f52a19c7a32851373e57e8b11275e40dc6e7525d8116497412e50a19c46487aa18c03d04e63eaaa14d4290e8e1efc01e94310dae)) (q (ReplayFast.packedGroup 6 0x1f0c9d890d11e9131965248c651c1538ee1ff867aa67b4cf43e5913f0f8d4cf699e92a10f8614748a64de187ca37829ffce0727fd3dd636287870b5e3dd289dc1cb22754a863b487c6a46f2ee49ba5337944a4cdc3e14d5f9abe48da883c7bd12a2441a705ca49263646847054fb9a42235d49b84df7a3b241a2732ce651bed33ce6ee934312a233cc49d533da27e1f1a65ec67b10d219e2874c58708424b7a89ed13d0f8141e63e185a30a16431262dc7bd076e431c76c92caa7a70fe47ae4f239e46259a802d00527a645b2870d2651e03022c8634c6b969e3722894d1291e054c863de85a90d924c82933c08b24cd38e694e8afca27b0fa42c3913c9f8f06047e350c58f8612bc2a890c4a3b7212473d542588563b3a7ddcfbb0f81441e51287c314221f044ea89c312724d0c80787bb220e4034a12513fa27e476a846c50b21ae3fba914c3e90b0e48a28a0d141211a4a647188f2a9dfb2c1c77e92991e8245048194efd99063cac77e8e312119428694c92de9943320c6b4501183864042a0fc50b21ae14da6edced70ed23d926f6cded1bb54e567a99395283d4b7e28585a30af54dae56e8e4f276a2c14583936b20a9382e8e593c0a6f71ef49bd9236a3df1e843b491ee9a032d4c5a7927f1a0139c67388d6aa18b39ec42490c4a8374e4ca1a941aa77f489c9d653a589ee13e43eb512b8f7a0ffc36691511c8949be1f383f71f813e6e5f98dcf164e50ce860882d1cd950a64168f64998b06e49335425a6b244a48d0942512ce259478180d51af64dc28edc7c323b64da466294290f3e50cc3a387c925b21efc7cd8091286a1f043de9297011e49942d283ff0d9a453c7ae83b31d9e49bc0e3919d20ce44aa937d21525d61ca43018eb524de12b49d24f9b998a4b64a1487c90f7a476c3cf8f9b038a50d43e092971ead3e6e66287bd1f361efca198747198a4b6413994290f464efc70591db0f3e00f43e48177286a4b7c8d1810d194241fa7cdc7c1252e3d5a8edd1db0f854e9e3e085130b0e4e9a705c7bd263a431c2128e0aa3b733143de91db0f824a5c7abc7bd218e4eac21392cb1d6a3b3c7ab51db998a1ef43e491db0d9a16941ff94290f3e50cc96c87bf1f36499404890b51eba426c1d98e1d195242847f24f9ba85250cc66291db0f464b647cd52df8f7a1b342d283ff082e396c95a83b3088632a42bd4f9b8f7e05dc139803d026604c40978cad1f36425c079919d20fe387a8edccc50f7a50cc13987bf23b633143df9433007a09cc65692df24ca431a96fc7bd0e8e460c98692dea3b71f0494b93ab1c1606e40fe8d349c171ef47058eb520ce4b2a755c6d91ead4efe0dc93be998b1f0c662936925b250a43d1943304e64d9404587bf007a1e7c3c887990e8e1f247559393286a1f048ed877b1c72427418f90751dde098463587290d9e50c47d382fb261e4a6406481e51e82450480490cf1ad538e656e92d90f9250a43cf8cc50f7e3aac9c994350f823cec51289c31bd2410c5078a1d1466292489093690f321e44a1987a326ca476c49d93431bd64f0450c9227264e46dc80e902520522bc457e902b145e09cc59c808b17e62d6c79b8bc91c72087c5938e7f14a240dc9d68ae5173649847804e39825e04c49b28af115fa1f041879369167200f46588bf316b62b7479b8bc904ba098452886cf275a46b45d5930f15ca4ebc57c90371c72373c7278b27282e35045a08fe316a60adc93f8bb91b26411481f8b9b21c138e63e08b05160e4c2c0ec8e3921ae3e647f74eab944a3314a19808b28521e443cf87990f4609cc56e87470f924b644e18de9208640743df89d50b4627747559369011609cc8ed93a9028a050c62d90789d5724ec9a1900f2762287c8118a33263640a4755909d05520c7c12e81c5286a283c50c90e89d572b745128a33263640a49b48747222209cc59c9365011600f46588bf316b63cdc5e49233206a283c50c92271d56071c9788a51197a087c99e86cf198643bc6a09156a06b05dc0a78f2aa0f3467412e4cc58f86270c662893b268637ac96c94290f4650cc1398b3901161efc01e8cb10f3e2fcc5ad8add1e6e1f245e48de92086407483c87c1141e2874811903522420c3c9c993c1143228d490b90291f7220b415a82a917562e6c5dc8e1d1daa35045938a51196e46dc9ba922727593cfe0688ebe9f73270c83c8a0f198a24ec9a18deb0f7e40d489093c114321f2440587c125b250a43d1943304e600f4658879f17e63cdc5e48a25244e3ee40e390671e7d3a7e5d58add138637a4821901d141e2874811893b268637ac3df91212782286451a921720522e6c9ba4f3f941e270c49d93431bd61efc89093c114321f049138add1bd2410c80e8a1d204628d490b9029061e142c3d1827316724d940458b5b0f3e168c9d58f3f26961b341ff83b7259611c40688ebf0af53cfe2d18add264e46dc5788afd205628943e08f3b0a16283c5f98f371d2640348028ae51e7e087c5938b9b14a23a7a79fcbf31e6e3f947b28e23219643148198dcf164e35061998d409f732b744e18de92086407450e902312764d0c6f587bf22424f0450c8a35242e40a41398b3926ca022c5ad803d242a4b8412f925d164e042c5cd8fb9023a3ea405d934b14a23a7a81ac9c31bd2410c80e9079141e28748118cc512764d0c6f594332852) (ReplayFast.packedGroup 6 0x3d2449c93431bd64f043e18a251bd2410c50f8a3326364f8491f8bc9198608b43e38f911e6e18d43188b5b16721eec31986370f9246fc5288cb7236e0c3c180901d204640a46759265082e4e8c6ea87bd05064e4c9c3943517364dd49d68a45145e4eac88952a9826204bc7f692a91c1a49347e18e55272d3e6e51287c3148a28bc93e9112a6eb50cc5938bab15e22bf48158bf315ca4dd47cd8bb91776448c632d177234946fe3df86db1d9e46cc098812f25523fb2783ca3b147a3c1c0b491bea7cb3354252941e9f231f1c7a487bb198648fc3a3906b0f864e9c43786330c6e38349bd83110f914dee3e0850b0b0e0fa43bd8fdb0a9e3d0489e93a71d6a31646fa8d6b0f321e442e485cf26f6187c7e486bf258f1bfc9635397826204bc2d193971f213d269f08cc3045a1efc7a493e50c62330a7a4c7c727c2330c116923f0e8e41ac3e187bf1dd61f247a48c650c6609cc679808b283637543e0850b242a25442d280bb1d7e15ec20b92cb1f4e38c46f952158f861d1c91f87c70f7e330c7758f490c66485401e827303ca33cc9f0906b0f923194a0d822d01162b740df81c514a21f0479d8a25138637a48218a0f143a28cc5248cb7236e40748128de515e22bf4815877b0a1636dc8ae8f3716722fcc1878b5b179244846ee8deb278228645179227235a4eb49d78ae5206e2be463393370b461f0a99bd1cf1276496c99b9055276a505c5a08b5324fe364c9849253169e2cf4597905702623bf2679c7bf19861f1c90a81bf1e921f0c3de85a507fe1b346798e9f1ae23d5c90a919d0f7a09cc01e81771d9201848e092b49eaf1f0431b8f56a38311ec05753f1882e4f5274fc6370c6648dc7064c678f7e35c49d38c67253205d40c08df3241e196c5938e9e98cf09cc3df803d239a3ea47018c67164e4e6474f50df8db648dc7674cf38f7a1b3493290b91eba35c41d98e0ca46f1ef42d2912aa19b34146708ece9e93071c90a4d9d807a09cc7d44cc3a7c244fc3e3523fa47e1efa9f0c7cb0c6a46d63e5879f0f8646d43e3534b8f7624ec9a54c658eae1d543914f5196224eba680cb3d1a0133c69ac8f3b25d94cf697690031e764d62835d06b0f913b9635386a50ae141ae3e1874720d63b941ae933d0a32146c1ad8eb519e145ee9ee8df4a67b41ac772835d0f86168c3a3933d0f7e0d6c6e9917b0f76341467881c70be648549758f510f8d3b9699e906b045a1f0c3a389c31bd227544ee8a25208640743df8ee526d2147428585190a361f045088bab143a28cc8118c6527c20c1466181b9286636745cd8b27201e3d2499390271e6e38346b68add236e43345ad830517922fcc1438dd5012a294483a93ad246e39d29f0c7bf0f86270c6f489d513ba3b9428587c1144a410c5088a1d1466319480e902320d614749b4933d0e8e18c45ad8b9b1e6e2b7481493e10f7e1f0c4e18de913aa277428587c1144a410c5088a1d1466319480e902315ba40a45ad87c70a3614749b4803d2022412c5e4856f14a22ce4679900f21bd4f8649c9343201e48fc5e48a511672437a661d2930f4633c2772d33d20d608b43e18747138637a44ea89dd144a410c80e87bf15ba3b9466193e127e206e45938d9d201e4ec450f8a33204631948148f370c6a43345f98b5b060a2f243e185a323820a1c7a48dd5264e025c04a91b714a241d49d68e7517362eac91b5111a21646847995237856e2ce491b53e18c624cf2661cee5267a41ac11687c30b461d1c3e08cc30c624cf2661d1c121993b9699e906b045a1d1c3e187bf0c6a18c48668ee519d6330c3df933d0c6248fc5e4906b1dca1f1c3e187470c6618dc5ad863517e6433479b8add045a270c6f489d513ba2894821901d27c2284450e8a3320463194814911117362ce479e89392686403c9d8934715ba1efc3e189c31bd227544ee8a252086284450e8a3318ca24e49a1900f203a408c81481c5286a294486f5347a34e2c9c5289346a2232b744e18de92086407499e874720d608b431986370c621f0c86687bf1dca1f1c9f08a11143a408c4ea89dd144a28cc6329029247e2f2467585a322222d6c31a8bf31e6e2bc473a82bd06860d0415b8b3917562ee45cd9233045a18d473a8341068618c467586370c66168c01e817721c209cc777939b1962471c0578061233a35c470691b3076a509c859523392724d0c80793b11e9248cc9939433236e2c9c57e902b1cfe40dc93090451f39330e3dd803d21c209cc79e8cb11baa460c73a8cc30682471a79ec2a9054e3d4c6ea803d02ee09cc9cd81c5233a50d479e4f9da07e2f045d8920324fe2d4c5a093b31622469492080f502ce04ec7ce53e18f86168c2c3927d21b617cc1da8dd50d9e4f8493c4ee5a67a1d1c835822d0f7e48fc3e387c30b4618cc31b8ee50f8218c493e85f326ce0ed46fa87990f224dec3dd90e11baa1b3c9f0909ea6f71f043bd83e90b0e4adc6ca928d8c424a3291fd23f20221eea76cc5a30f7a10a41db8ed926f64c826dac5a3253242844288578a7cb06e401e90ff27c947069b282870f7647046ea512d84e64e6a8e7d1b327a947062c390daa19b18cc62d4db784d60a0c130506ba67a18d43e54f3199a63a9286fcbf30f861f045089433164e437a9f0c6150ce2432a632d31b18ca445c9e050e39432489a705c5d127213d2650887c1144a))) (q (q (ReplayFast.packedGroup 6 0x489c3e5851d0f8e1da48804d398baa3e7a913c1cf244d32be85c827304cd489e91387c11b8632bc84e87c70ef648aa657c35b195d3dc67068f70995f489c3e085851b861f1c39a877b094e3dbc6538caf21ca386469c8d5d0a161f0a69cc7c7244e1f042c28d3907d24b3c7844d399b861f1c39a92270f82129c3bd8ea90f764d943de86db0db21c74965908b0f8535763188f811ab21f043bd8d0f1dea492c6ae8d391a921f0c74486c51c4a38843c98f7a992f15f42138ece9e93045c7a45227839e0d6c9139187192e489c3e487c719164ccc39a858d045a324ca0a87bd0542459c65381df04be3d4c0a193830f8632a62d18ca921b5325ea0a82870f79489e64587c7282a489c1ad830b0f7a013c64b87c90f761ef49b282a10e6a329c6e7c2a10f7641b4999825704a238740a191c5213239546e55227a82a0a1c3de515f85424f3284dc1432135322e1ad8c8aa3e7167c2bc4dcb8f76383c8c18fff00723dfc6b480671d75327e05a8eba9917322c15087c89fbb0e8470b8cf71fa5322e0e78c8b282a1ef48c3804f06164e6c14381df03b6096c10382e9012e02546478f489917322c3dd4fd59faa3f7443087c2998705147fc4e6f86860d047604c8ba82a1ef40e7827324cd43760e790dca82b1f0c3e49415045a322c3dd8e6f0b4a0d6c3e38735039e105c2c692c31986370c150912b194e4e0c76786cd07fe371464f53839ada0e7c70e93831efd371634390a50c1a3a2264fc7c71aa63f347718ed709463fac6b5929b1c59354e6a98d6b0946492a8fec7a325261abaa0ad41505421f22895d3690af55056661835b1cea1f1c39a8c8b0f76105c2c692c31b864a6c3e185a507fe3e44a0a8ddb225638648a586330d9a0ffc96285a50f76105c2c68dc30af615d4926839f1c2e3b1c6a4871d1f9944ae89587c69f234da42bd4c8b8d9a0c2c3e482a119160d6c0e78f9126660ba41168229043e1f1c39a87c307fe16946618dc3247e4d9465382eb1c3a050c07e9099238a50bc72a8ce923fa388c962867b0baa38647cf8d25193e0b646e28dcb05b547f63e38fe723fa47ec76b85d523e63a24343915e99d333a48a98f82a42f49346ad4f918f920a8464581cf06b61f0c1ff8cc31cea3cb471186cf050e4b1413990d324ca183464d512b894634947b74d31a29e42448af4c8b99160a843e44c8b8f461f1c1ad81cf0f921cd43e185a50852322c91f82730d8e0ffc9ba86311986370c1858f270aea146428d858d25261abc698933304a6095c70e9143192e47140f091831952419c707912a9a630d6c0e78e7524ce388c8a7867b1c323c44692cd251a623f52a0dce231d1d4dd61dc804f1eb93e6e94c858d1f5550d68ca8faea82b08e41178f649e231f1c32f8e1909463dba653c2f31b4932961778ca49e4737ac7a793c0993716946d74c97992e326c103538f850e4e3a657c7c719b23374251924b1edd44fe8a592251c313d2608a8d6499871e7c31a87c70ed21b5c8f887c2a47f01348414dd38dae47c29f0c5170b0a4c2a69fc35d0f3e1f2a985c573109e15e2835c587084215ca914d2290f814b6696c906b0c6a1f2a816caf1206240b45828b0726162bf431291b7242246d65229326a0d741ac1ad91b525b234fc3e185f3249a0d743df93e11ba61eea9f0c747007a1f1c31b904aa36b46d4835835d0e8e0b846fa87c6a36b4b6431a87caa5b341ac96c91b4a0d741ac9f083110f914f8683593e1247e330c7a4913f0c622d6c31b86330c6a08b40e38f37195e2f243df9121144a1f0c4e18de9208640742f987c91d6a2b741878d7105f21f1c5cd8f23038e09cc7778f2d273634d404790b9216a329c7de905105760a447f28e751e225052791c7bb12724e9c9a18deb2782287c5199023263640a4791939b272629441349435196e4e1c8db8f9b275a2ce49ba4f238f8632b43dd537b9a2e3aa289fd13f0f8d3d268358f4906221f227a4c747247e330c9758729213a3cdc6578bc927c21efc8359121144a1f0c4e18de9208640747a4822d0c6a18c4319863716b61f1c5cd86db1d9e437c3e48d6d061e4dec73a8341167229447918747247e330c97587290f8e1f249f08f490c6a41ac9bd87bf0c621f0c31986372836437a791c7bb127246cc62c934305f250d46f58f232782287c7c88a33204628bc90b8cb7204e2b748db9375275a29149c5921124b6173c9c88950a6f71d1c97587290f920c3c31b8ecf0f8618cc86f863116b618d45f9886f045a2bc484e8f37195e2f243df9121144a270c6f49043203a1f04507937b1e761dec50e87bb12764094519808b268629246db8deb278228649139327204e2b743f782f904e646dc59c939b15fa07648158b0514a24eb45728dcf164e195c6a093770f76022c8e387d502ea3eb47d48f191c6209dc7704f49a7c244fc3e34f91943228442d193d4998741ac66183110f91330e59c8cc30c622d6c31a8bf30c6e18cc79b8f910f8e1efc835912113863d2449c93431bd64f043e18a251bd2410c50f8a332636407481187bb27c208b491f8bc915e246fc0e385f315ba1f24675902906020c3c7838f9b264e46dc57e902b14a24eb457292a9286a4e4c01a87bd03ce16941368e5b164e17f45838dcea5532e6c9ba51bf998618cc31b8f910f8e1efc8358f490f861eec8df92a915ba1efc83591211386) (ReplayFast.packedGroup 6 0x426472a830b06b604541748d550d8e10a46b891fd249e47143e3873504e6467c80885a507fe4dd48c08ed70cbe3f747f55181a302372e143808b1b96487e0d28209040d46261ad923f2276346c8af86c7085235546528273217238746b28caf198a39d40308cc305020a1471187c31c6e46242d28f63243e05cc0738519249e3f129d3d2270f92355491f913b1a360c2c1ad87c70e6a09cc8cf90111eb64d949d38d71022a42641748e5518e61da436b9169084e4602639d22720224d943e4923f2276346c9d3830b06b604541748d550f8e1cd4139919f1eb6457c6398ce5244e4044139919f06161f1c1ad87350f92355489d93a7022a0ba491f8d1b22be31cc9b28ed70ee21ddc7f587c31c460d0c88786d90e3e437a887c7c307fe16943e490991caa03f408a830b221e506c69292990b1a16048a786d10d821f5c3818d591f3e3e0c8958fff00ce50d2672d1810e3e1f1c36c90df0f8546063e490991caa03f46b887c728363aa42c785810b8e359c88787c30b4a0ffc8c08ce319ca3e0c64d8f5f1a5e35643608d6319ee386468f8d391d1d460688791811a3e3e7c7d085d51c463a3c342908498e71f2491f92272276346c9d390991caa03f408a8d7104e60d6c3e3830b24ca105c213884f2596434c76785c7221e506c75492990b0a159c76b8c730f864c5c1ff8c6c9aab44ec1ad8273045a18c49a6825d1e5a4e9c3e192650d9e35c464d83b11c194e9e1ad90b9274d42163e183ff0b4a42148878d551a4a44548a7d14f1c8d4e0e8ac8d649fbb388c33d53a38a3615c27e6d0b904b93a162ea8e88a0cf0f8478453958b0a129c7c04ea387ce507a6d2c59f1b55492e89884ea9dc7448c997918ea2c31f1c3e09161094e1dec1f38ee31a9a492a7fcc0c11ff143765dd90b70dd643927adcf5b0f3e1f2a7adc7a30f3e3d6c3de8287039e34fc86e82ad055e1f1c7a9938f268a4ccc70e87351ada4c8c7ff8da50f7616346838ea3272a1c848338e851efd437686e8fcd1eb64d943de4fcd8f923d6c3de8fcd0f76073c69f871d0e420c2c99982e91eb61ef4143926504be1f1c0f193231c3a35c49d14fcd9f9a1f1c3dd81cf1a7e1c447ee8841194e1f0c11480970b1a08b48b08d1b270632a27eec7bb0b1a073c69f87990e3a1e4439087111fba329c3e182291ea635c43dd858d043e08b49d485a321b64da484c93831fd23fd46b38d2f1ab2171c7e785cd1a2635aa7e6c7bb039e34fc7ad87bd050e097c68387c70f7616340e78d3f04521c74390830b26660ba410f822d0e223f7465381e3264638748338d711f9a346c84c93831fd23fd46b38d2f07be50b26d2d3650f79437686e87c89fbb1eec7ee82f31b4943767ad87bd1a7e43743dd858d039e0a1c12d9265244e44ec9c7871d0e2235c407e87c30b464f542bd87c126d2146c84a8f6521321f1c76b8e551d523dfc2e392fe9eb71e7c7ad82a10f914e9e0e7923f1c3d3d6e3e38f5b0f76073c69f8ca7274e1c7491581cf0f8e1cd43dd858d082e4b0c65387c30b4a3e44860913f228a38747f486cd07fe16943e384170b1a37146a9513f8f76105c2c687c30b4a3e4486087c72586376c89f92a50b8e3a541cf924d0af548ae3e08fcd0ef648aa9c2c7c3249a362a915c5c7245545160e7933327520ffc2d287c70e6a105c2c68ca70d9a35b43e391450946127470c8d670cf6171c7119385227d45163e38f7f1dc63ffc6a9932322893a563dd84170b1a349c74a4f5b9eb61f042c29365039e34fc65387c70e6a129c38e8f7f0f821f1c3bd8ee31d5235342e3924b07ea343c1f3856d0ade465c76f8cdf1a223d7a7adcf5b266648fc70e82291a360c2c69f81cf0e3a1c443e382e904e64d9465393a7244e385c3e183ff0b4a0c2c69f923f039e4ccc3e382290f321c741748d1b1c3a09cc913856b0ad2467c8fd86c10b0a4a6418587c9213203f49e68e55221e4b3c6364e17a33e506a7f4cee31caa42643e4541b8f92426407e8e551fea443c8728d2f1a3e38647cf8fa10baa506a636c7c91f3e3e84895831706863844636919500ce31ec0b68fe8a3f71f0c1ff85a50f8e453c90f87c91c46426407e8e5523f6347c887512ba38a06946b44f5ba6ca3d6c3e15091882e24ea7c2c7c109423e046968fee9f9b1f041f485851e1249c48cb53a7839e34fc3e387350c6618dc9d38fcd0f854e9e3e084a7194e4e9c3e38d3f039e1cd4653822d26ca09cc796825d0d9e499438e87c70f82129c3bd85851f0a3aa46a6865524963c2476f856d21214e9e3dd93a7232346446b35189a3123b040f74fcd8e3a0ffc2d281cf1a7e329c1168e751c4618cc3e387351f9a4d94143939b0f764d1413a858d082e436c895924d1bb60e7c70b8d271c92118474a86551c424b127e6c5a5039e34fc653822d1cea388c31b86330f8e1cd47ad87bb0b1a105c8958ddb1f9a172432a86531c4e423c76384a31c493f363dd84170b1a0ffc3e38fcd1d52489424e8d67073e385c7e98e9508ee11e46ac8d490e0a4b146b087910fad38866a48fcc9c4b492c7c24f5b87fe34fc73a8e23039e09cc796825d0d9e4994962860d19353a563dd858d1d293d667ac884f1eb54a3e3e5851d251d4b3e38487032605357606e80e31ad14a463e5851725214afe92992bf169d440685c8262990f321c7c552278f86489c3e586350f0a)) (q (ReplayFast.packedGroup 6 0x161475c8faaa45750b49ac4dcf9762411c6e7513b8bd644ea97fc7bd0d9a326a63bc5a318ed34be69787bea12b346c1568e749a173f7c6858f2ea85b3cec3e1526fa1ae38649378d6a9ec71ef41ff86c70b4a10a47b153c3a24a4f0c8e54f278f463c9a871c7c1141e438a689cd670ba24d227bbc6d71eed4d463dd80c926a13f3e2e792c49feb3a6c6ba8dd09fd338642e7863123f9445688a87ca9c8f0bcc7234ca9a5361e1473e4e478376459a785c7cb0c7e3c2a88ad0691eef1dac7bb4c6d84de4e0a98bc73b0e8243ea9bdc1c31bb1347668e937aa10b35c49654e8f8f820f8c8d54d3985e600f479a4f698f46424a6a6c7c7094e1cd46a6514b9f7e452c7188faa9fcb0e746ccc3a91b3140fe6b191a4a3032cb45a1903d24c241148c0903ea26f022c8c14ed5a4a638d671a8b509b0b0d6c0e78d849d5717b475554298f9650a476a5361988a310c1dc83b726c244da9c5c5a30af5361610f8d84a7071eec70793831ad1496e0879142a7934d0c9e4518da31a496c3df5141a2161f0a6f0ccdb19a633646f04e938f7a10643638e729b3f367c4f390431bd2270c4e0881113d13ede1198fb6a1bf1b6486f5005a00a3a4a788c65d1e2145268a491409baf375c9c551c59bae47127c2cf850f7d3b8e77187c4a7cb33749f25035a06a1eea8f7c51d23dd423684687c0a8431814a104d438c86350aa03d265280d31666658c589f6305147d8515fa2be1f2a6cecd9d0f75326e64d87bc9f8f09f47e34f178c6e3c5a736ce6d0f9550cea1987caa85f50bc3e551ff99b647fa73ec7cb1cfa3f927bbc7cb1eee21c47b4522da45a1f0a741ce830f95476e3e191db1fbd3d667ac87bca1e70744879515983a6456275ecd3f1d794ea631b93a8a52f18dc94b4dd19ba22d22791cf232571347e1ad81c3234d33de6288c4d2395358e62b8c53239548de91b8d669a5f00f48384f5f807e3eaa77cced70ed63c748f152898dae4a227cacf950f7d3d969b48ed70ea63d92711ce231df135666ac87c4a2c345843e554359af23a6a6c3c4a31b1d4f269e48d869fff44c46df4fb79b8608c47db8ea8a5bb1f2c68d90c09bf31efc179803d04f237e40dd8c8323c206648514e638b52398c96e4dd1969649246e84ed18f7a0ec42138ed0a25731ec75b4f83817202ba6acc1991fa1506e179920aa21f15d442e857099cb09bc9a6528fa51e1f2a8b4c735007a1efa7d9d265084245fa634cf5d01a211c263acc7518d23eca639c7bf0b1a3bea6a7c7cb0f42190c947d28f10ea466a7bcc5170ed63de2942d2851ac9351e6a38d4f0c2d3f765a1903d24c241148268e65202a3c4c8c0cbc11762480c93f8fe1a0362d52833d0670f81361e4ea87bf13823d3c6c34c8199023f828cfc2fd0606471a6e5c68f0d2a1f5a9bace230f0a3f92894d33d22524d62927c19725a13ea63dd803901963ea28e2d38b275947f63618e88a31346848e5513b8d86390a91fcb5124a54a9e3e08177254d39a68048e68a74f1eec09a90731c1e4e0e0348fa69eab3d549c1518b884249948c587baa43f4a642c28587259a1efa91cc7bb04f2473298dca190f8628d498d4e459d6a3912855c7bf0f7600f48e690aaa7174d0c6c489dd27824e2a6e7cbc122fb3c4c8be4d8584de499a913c7350e4940168039004a373289c8dc52298f7a25448ae8df0a2fb36048be90151a7e37b271fc7cb1c7e1e747b44fb1988237ec0328fb09c771b1c71d51cba3963d3c3df51618a3a3dca991c7bb00d605dc966516d92761eec3de895122ba4bb2922c6b324893a4e9a18d8913ba4f048078e9327162844512916ca7a33c349e84dd9a1460bcc1744f5b9a4643b26aac1cf1aa94fee21493fa9e171f2c3b490691ed143266b28d1b240e4322653c4a1283d35563e387350f8e35543e08ca70f96145c2c28f0b0ef6129c7ad86d71bb23da2653cca705421f22653cd550f82329c991850b0f854c8e3e38d550f8216147ad8f0907c24c8c8f48ecea64735543e085850f8e3c241f487bb26464d943de4ca78f8e1cd46aa87c10b0a0d6c65391610f854c8e6aa87c126463d6c9f053fb8b4a4fea845c42921154c8e99187c71aaa1f043bd84a724521f0a991c7bb264635543e09297244d325e363914ea44f489c80887c71aaa3d6c39a87c30f8216143e391610b4a142c64b53238f960d6c6aa87c11eb608b4318827321a649949ce50dd97761b9c86e4d558f8e35543e587691eb618d494787c2a8631eec0bb9430a73f39fc81b4d558f8635543dd87c706b64e7c2c68f5b264621842b95323a73e16347ad8574a73f0c2c932841708421ef49cf8287266608ac114825f26460a843e45323882e1ef420f841d05d23b3c0f193231b0a3592652c353194935563e18d550f7a4d943618dcf0f9235543de93650f8e48e435a921ea4734d943188f5b0d5e487c2c693a92471373e6aa87bd26ca1f1c3e48421243d36860c28da0a43f0a849b2804f06160d6c139828724ce1cd4653921f1b9d4e8e2d293a29aab355415087c89aab35547ad87c3199e333428d8d5a9aab489c3e387c91aaa4e9c91f87690f8614746a1523fa74e1b1c21492270f92355491f913b1a360c2c3e3873520223d6c8c491fd1ae2045484c91c51d9e493c72a87c304e616941ff93751b960ec464d51fd8f861f2491f92272276346c7ad93a72312) (ReplayFast.packedGroup 6 0x39dc9fb4d53a532354aa3cc7bd1f5602bc20b847b1d2151de2859062a25f1b0c8974e959a7e0d6c74a5475a7e6519c9d65473a4a63fd45a75471a78245c46ee4fbf8f8a1dec7df546f809e1382a36c58d0af547d673a8fe30f823b5c25391f4a72b4e543df546b8d9a4b12a34d00f1ced4a3694690d6a8cf289473b4f2f8f86168c7975465838e09cc2f7939a9bbb37749e093b125ce3512a31d45b13ba4ec47e189c31a8951866f5906f1e9e270aa2fd45b1b12444e4a8944f127540868109112a003516c80053b396264ecaa0bcb13282d4ebe58993aea0572c44a0b529da53a40aa74cd29d15fd46de8db902a9e1746dc57f5327948e4c9a9d6ca472759367e6cf8a1ca00b367c50f501d9b3e4072821d0431439344e8218a1e9bdf410c80e518da31a37ba806d18d201937ae8c68a1aa6874d0c6f54d89a68636226eecddd1bd54d269a48d669c1306e47048262a6c307149b0535da6ba344a84ad0950f95375e6eb9004a4cf06e4933535582224d526d4c0fd1b51389e3208e269d73161c75c4fe999ba3fa2667cccf1e153de67bc87ca98b3332462c5289a5121f2a7fdc6371ff53a4674887bc9edb3db43e54fc187ee3f0278bc50f1e2d3426684930ca5732b74a265091a1222542944c79f2511444e8119112a8ab17449e95113a2264c92a26c7c3289a29446f2544da89a270c6f4904328aa4ae46ee8951268624ec2d6901d204628749f88a10a89b51348218d891bba4d0c4a8893b1d32105c2d4858d0af61f0c28c851b28bb319c21f8efc9ddb17cc776545b9bba3622a2cc79f0dae3c82776c3b31dd95136528944d1bc9496e150925a9d33410c6f48d89138637749a18951129e24ec74c85a9082e16343e585750f464d92a2bc7c3144a3cec724508b8f46422aa2ad01d143e408aa29c7bd12a2457480054519c1e02ba6d1cda304bd513e2d293f0a89b28943e1901d204a408c79d8a1114394a4e949872ca8971d1c18384e099e34a649855007a00e33c2a24caf115f245ba7d8cc471f614ba62d192e8a7c706e49f1544784e6070c12f512f99de44ba8dcc7c100d60cdc8f1c7c10286478a678ccf1237151160e18e1ea66f1f04953817701ea35a47079336a88743cc6b24f8b9f1605ac7ef52b3a0b64acaa01c7bd2596500a9f0c79f27c151066e190109d071f2c31a87851d0532863df819b05e63282a1fc03f007a3dfaa1ec3ff0d8e19d2a1dc57910a215ea71acb2920b638d2677ccef0c293f061f385530d0e3f0289bd1370f7533de4f389e919ee13f485b516fa2de393aa1cc64d0f9531c62f78647043e31c435753a18b0e0fa49d05437a32e419a82ac35b05420cb29dace4f276a4de482a526784e6499a74fce9f0f894c8667b93111c5d4d9e3e28e9f1a3538ae3e185ad096238aa93ccf270f793e763e5864b251d509e6678cc7199a47dc63b4cb18f7a1b1c66f52338f760184a18534797562d0481e8b5524c249fc984920324a64fd45a791231d353cf63b594289e4f493479351c183860d6c1744d99873636629aac2af26a949462109250a4db148c9e55301a6022164936522f92ce25948c9922f26513b2693285709eaf15643e152918f9618d49484dcfa406373a74fc2791ab13c8e791858d13853c8e7919343127210dc2218c670f853bf67228eb51c15415e0659337806e02ba633c3b70b5a46fa7d6c3b71f5946b613981b9269d485636b8ef6a5f7032497d4cf3807a0bcc13981c31e694e5e90380ae9ccf399c7e04fc393aa3d3c7bd5113a63632da6d2c7c323b6169c6d24e5b85fa0c0c3ea53c9a792403299ac659266942b68cb90ac9b5336446d484e0a86b50d46e84dcb9b962d2284dc2a921354aa61378fcca05f0cdc3e38eab0f8940ae815902f26f22bf28e4d1c90f7949ee93d87c89e0f12c49c2509f94922894519500fa686403a852c3b70b5a429484f51bf87fe3eb63668470a6ef161c1f4877b27c950561aa83590fa9390e94b8eb51c8550769c9941c9a8f173c6a386151d1208b47774c8b8f464d029fec41f083a49f28e7c5a32756473a835c7a320d5451694d9144a1c7438c9fe52358c6248d2871cd1b21c53dee4ee93c0a7a71ef496593d31acd35868ce82731f9935265288cb69fa7467485c8dc09efb3df43e3514ba13a097417387450e513ef60e08fbc9d173a2c13a914a9c1307e40f4511fa7f24eac3a28425223d42ae3df90ab02160434704531f82ea038498f4e438d9a390c7b852258b5215ea763c7cb0f3e4582847c5a50af5498e9ee92629c4f1b0c2e886749c433b3c77853498b9a17149a451478e8a451a724ca3314914b3e38087070fad4f369ef8e2ea3f73b3c9134e178d8643ba66fc7bd0b5a36ba9e1d31127853b7e9948e4e9d2b1cd43954d539caa3e529c0d16925d64e026e2cfe721dd45166c88d8aa27f1e7c3e54cef99de187a64bc7bd0b4a0ffc64b4dd38f3e374a69acd6b21ae0fdc2a64d238f8616941ff8d22a7034e047c3529f837209b4703819921024a7c0fa8d349f231efc39a839f1efd3e1e975916903cd35663e2806b066e35627b4c5ef1ed13df67be88571f0d3dde7bb87ca9b97372c5a54fe7a5361e147f34e478542391a833c7c10b0a419a961cb391e6e2cf45a98b4f24fe494c738cd9321e93d1e7a382cb05a2471a986d30d1ce1357e3de85a90852357a75cc7bb2532))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c90a50358f7640d43e294bd0f7a022c49d8d8928a62544a388d1328160a2c1378b39043e51946db939b16b61f2473894b7272606fca2b90e31a922e6c7e38b290f764ae494e8e7f0f7a2eac3e483b915ba52745a0903d24c20ebc3dd803d01161f14137931f27ea2d245a5943504923b149eb821727d54fd65e48b5324fe480c9fa94bf17e53f1e17c8fc6a06b0edca5e87c9296e2f243dd8273007a4ae43e1926b17e63cec7558f370ef62d6c5d58e7126d224ec6c487bd12a2514c045903522924d94a388b39141e3cfc5788a511a26427c50c9033206235249df8e391ea240dc833935915ce5124a4f8b4116a649fc6c9930924a62d3c59e8b2d164e4d448f593f51736480a9d9cb3927662cb45a090a71a01419e50787bb0f7a45744a88a250f8624ec80689c320ce42fa7a6d27f17e63d32a5ec7c3297a1b6c36c91f70f464fe2a5ed4bd0f914f963d185890e664912a60cf3f1ad536b63bd8b051b5a075c8a44e71876e39c26d6d1a518a636b2712c7bb007a09cc0dc919d15e2425c99f8a0f1ea239dc81b93f715ca2be4727902b16822d4c93f8d932612494c5a78b3d165e38948d84dad960a4ca40ec83e70aa636b2738ce7129821f0a738c7bf0b0a129c39a8f80a983530475590bf298249ac1d787c90f7a4e4c6b790750f7609cc1fe94c10c6e3c5c1f0803d0a16022c3bd8e710ad64f9470c8cbd19523f9c7df90f50b924ada738c7bb0f7a53040458e710c6e0f843dd803d0a161dec2c284a720ce329ca0f932302ee378a738c9c317e64d2ca6087bb1ce21ef479b8b3915ba4d945788a5112763624a29895128e2344c8ae850b20c63a0465b933f257246dc3e494b728f63d4481b863707c23cec3bd8a25277e28bc572941d25864c3c86b52c38f761ef49b28af115f24d2c3e494b7179244842858b3916b6527c7278b4125862cb45978b2723624c8ca598fd89bc738642e48e8aa8f72c1c30085fd1be950763e494b717922ce49b28af101162d6c36785ff283a502c583909b164e283c5cd947a9ce30ebc7384d439b5647f2738ce710f7e161425387351f0139c63e187c9296e0edc3de93930f76022c139850b007a53043bd863124d63bac30491fd1c32452484d90f51c3a50a2831cdeb20c6270aa61c6131dd54b5696a87bca9830ebca608b290f764ae456e893b1b120edca29895128e2344c3de87c52646283c98d8a51196e46dc73f8a19007a09e45cd94c3127636243dd83b728a62544a388d130f7a1f149918a0f2636294465b8a1915ba1e8c5cd8b290f764ae48db8e7f14a21f149918a0f22ba24ec3e193bf1ce23cec2858d4315ca52749ac8de3276a2cb45a1903d0a161eec3e29323007a1f2413c821f296e499c0458f3d28522f24578914906663a6c73e909d1ed139f63e28fe120822fcc5d587c9165239f459c8343167a4acc5a791b11b9248f4a5d54c396b6347c8d3940b043e022c0e38b3905060a2c3e48f3d17922eac59487c50f864efc2859149293a3a6c5a0903916a6498493f9203297e2fcca1493f506664c7aa60c7bf0b0a1cd42538f80a97f1b5c8cc54bda96e3da2a5dd203263e4fd2a5cc7c5043e1eec13c909b00d635643dd90b9286152de18394b5854252027b1c0df1ec53fd628594069ce328943e1900d260a270a6bec57f0b3e153c6be526b8f3e1b5c93552b3967a2eac82c92b31ce22ee45dd912322ee3fd2a59ca250a163cec9ac8e77141e168c26e852923b5389652893589a1f1efc2c284a71a1e3532a40c10f29014c7e3dd90b7263e483a653ccd519ba329a6a6c7c70f7e1cd42538d4d1c4943de0dc90f6a9634e4c70e54afa76a2cb2a56c79f1eed52ae87d91da9f0313647c054a9883e107476753ff989631248ce93fea94f393ca0b54a5a17250229f1c28727c542060df9080a9471dcc85e535ba34a4d6a6a1c76b1a8536861a1828b1b4152860cd81e4a93f4edc8158b271c9e469c57c81b915e1527657293b2a9374ea46b35499a0de4fca6a9cde327694ece74c93b2a3032ca48c04dad8f821dec6ca8dad1aa63f62904c6c318e140fe806935915ba46c481f8f14a39316a48e44d398f7600f41798d39241207a2a4bc6350ecd429e59c8f37167a2d4c5a790a6a6b750b49ad549592a25222a39d473173d45f692687c2a5db25449765205968248148be4dcf968240e45a9926124fe373aa49ca1128e94ace82d92b316aa37248208dce9ce32d545a78d7f1b9239c2a48c429273946ee03591baa91f515c508931a9e172b94785546f877251baa46c7cb1a3650caa45ce310892365aa44d00f1cee4d6457891b1245e3c52a43cae71bc538d68e5906e9f9b070c1398fcca5674acc71a4fcd86b63f32643c7bd0d8e10a496ac5a525a932266448c869e7b3b5c79e5089a1121f2a968cd651c0e4b42684c7bd076e34248e45485838644b2a41ca51196d421e3df810f05e6421aa40c2f323814b9e7a89379275d4ec69a18fc31385518e4ea9462a7874f0c73b53b3a76e4ecc9bcd37915f134ae6958e189f1b054c7c65343a6864f049d892e7201d51fe3678ff31052097aa3ec3ff28d543d60ac815d1f553f765cd8b41207a49843e38bab167a3f847ee927f17722eec89190f522ee51ca79fc7c10a163d0479f8fc0a8f740dc9308bab276e2d049a38b53167a49fc59692031c9e4fd457c8cf715ca) (ReplayFast.packedGroup 6 0xd74790803d0f86142c3e2826f0116168ca158ef71e86406497592992155466688f87bc9a6b3524a568b5b1a6a1f1410f87c31fea439c0df81c51dde270c6f48b3914a24fc46899457196e46649f353918f7a0ffc2d293ab1da24e441db9454a7cf4ae456e87c50f9235245e48bf3291a283c5cd8a1927ce40f29f8c9c31bba4d0c2d193f112a140f659491b71cfe2bc45728af91652472c81e8e61297a393a889cd452226403a9f8d3f112753fd604592651fea4bfc2c390349a6b352439a8585295a1f1410f87c30a16501c77787450e51398659491cb175640f47278c4f1b9f50d485b8dcea673352499c94ad1cc20d7469a908b0db21b6c9b291d70f79422e6a494ad1cc20d74845877b1a6a1efc8e18735094e16149138ce326ca1ef49b791970b8e3aa2730cd490f86398484587c31a6a45443df85850e6a129c872877b0f86336c6a651518f7e16142859407238652b436c86db04e64d940dc87bd04be0ffc2d28f710d9e4542845cd4926721f14a56908b06ba33140459265273a1ef2662c7c51a9252b4845835d1a6a1efc2c28cc50a26452c10f826f03724d328a5c7bd1e421b648eb4cc5a6de4f8c3de508b8f8652b410f826f1a6a1efc2c2850b280e50248458cc50f7934d63df8d35213a1cd42c284a721ca452c3bd8d4d19b61f0a8a5cd49295a1f1410f87c90f7e34d484e8f2122f21e8c85a873504de3ba48a54d358f7e161469a87c30a1648ea8fac6cf0d86502a69ac7c30a161efc39a8585094e43948bc87910f3234d43bd8eab23ea4a5c36683ff1aa20fa493891910a6e507c76794b51f1d35462d283ff0d9a4a5c3df85850e6a129c872877b19b63aac2859407238600fc88a8d5125963ad4634908d04e6460a8facd350ef61f0c3df87350b0a129c87291c30f7a47d48ed83e9089e4ddc97e941ea3b71efc2c28735094e439469a87c30ef6336c3cc879122f2142c9ca91150e8a168c26a84f32262476ca5585cf251a1afc30b54b58a763f3a6a8c6cd0db6497c6b585c90b9e1bf46a894b510d6185a846c50b211a3fbc2e7928d0c3947d66a487a322f21efc2c2850b280e516439a84a721ca52b497091f528164a6c3678f85218205140a1919c9f0b1efc7c28f090cb643ba69ac7a30f321e448bc87bf0b0a1f0c28594070f921cd425390e5295a1f14137821f1dd2098436791f5253634d41ff85a51c22435c94685cf1b9a19dc34593169a6b35243d191790f8a09bc3df85850f86142ca0394ad043e09843678ee925c21e643c887c928b21cd425390e523861ef469a8435088e07149ff8e8f1b2a3ce49ea8d6b251a137c7194d35a95a1f0c3e291f525361e8c8bc826f0f7e16142859407043e09843678735272a129c872911520f21d142d184d51a8e34d28facd490f4645e413787bf0b0a142ca0394ad043e09843678ee90f321e44a2c8735094e43948e18e751fc647d476b84471a1e3bd488a8715251a1862a5ac6cd0c3935266a4835b295935263e18d49296a4a443e494b70f863524a5a92911efe1ef494b93fb2742109c3df84a70b0a1dec39a90e519b63b3c6a652918f961e149484f7f8f9252dc3df84a70b0a1f241838da1011652d43bd8d490f8609cc0e18735272a50fc8728f7f19b651fc3e18585094e1dec66d81c304e61f24150808b0a1618c436192451fd235ac86b908d283e35e49bb8d210a06369465291371b7a3a2406780cd1e8e48642ea8e6f1f4551fea42947f0c724c3c89854b59a921f0ca5a87bd1f3a52d43e487c5296e4fea7cecf9d0766109c97f53fb8f7a1f0c6a487bf0386161428593fb215e4b8aa5ac7c504de35243e1808b296a070c9cd92e104464a3aa5ac7c31a921f246a78307296a1efc6ff85a30f8537fe2c2850b0af135263e4835f0f8635243de86cd1bfe35249a34dff8f8a4e843de92970ef615ac2138dff0ef61ef42d283ff296e1c443df93950e3a129c8a98cdb1a9937fe74187caa7431f143bd87bd0b4a0ffc36692ff25aa3a4488a843b087e11149bb93a125fb386497e53478f861ef43d1835f03864d1c9328425084e37fc9708f78a68f4bfc88a8587295a070c285940725c53de611187cb0f0a41a47bc503d96522cb481e8b3d19a64d1a81ecb41207a49845948bab165a46047f08b3d23d649fc924929499b7336c7514d4981161f243d1835f0f865214a2386cf295a347ca5b822d0e221f143df871d0ef64c3c2c284a721ca3a8c6a654ab8f86142ca5550ad8772438a9f3ca51277d4ce63d187bf0e6a4e5426d84d7267237d436c86db0bf24f9c8564e618f7e142c7304d83a482360c85e50e38f7a10a464d51bf875a11d48df4e718be637d2a32c1db040d4de690780db23d54f0e9e19358a0ef142c2d29076a5fb17247705311a24a4c4497e54918f465242815d02b26f2505a9edccc919964f6a636cc5518a631343dd808b18d950964b3848b12c9373e94e91cb1cfe373a8f4c7451be939862c287a31cc247a4a128f20a7ff4ffca4653d38b4a4f4a8b7cae715f245ba8f9c57f23e53d5e51e8f57147551c662b8c551db552f66698cd520653e0666d8cdd2065313e6268c4f1db540d681a94aca3972b74a4e4e83a0d23a0a88ad03529593e763e585171f3a4452a56c7cb0a2e52b297ed2fd23954d9e3e281431bf64d9a81ad0350f7e161425387351f0140d61db9034a42b)) (q (ReplayFast.packedGroup 6 0x322c3a28eeb0f8a1eec3e093f727fe34fc8f485f30bda4db43e151a7995a1f0a9ffc7cb27fe469a645c7bb191632b43e14c8b8f924fdc3e587bb0f8a347c64587c527ee1f2c3e0835b28654fde3dd92e90f853eb620b85a91f59375e6eb93cd27ed4dae5788add27622864517932b15ca2be44ea8e4f26d648bc6f84fad87ea11cc7d652e78a3a4fa28c7ca1119ee463c73b914126b1418e39a872c9e2b2b7478a5389a7121ef2852ceb52149447e5d59048a0173c0c8065213876a484a6e0c1c31b8148fe92a923f2492402c82c4e3594221f049ac93cd200d44465128a2f0f864cac8889474a76336249d84ff18f96193c7f84f6d8f961e1431a8f6a9c9b1f2c3c28e4d1ed94efe8e593b7277e51c471a5453a02a3992871cbc921c547568c1925923a936e66dc8d6aa2e345c49a14d4397923c4a9edc27321a545ce3e386d922e5508e78d9076a86b42dca1a9422a52f2e6c88d5077a58241da6a4cb39239643e493f8d93165a3522a61d39901c6483a875d28d21d535265cd911596722eac59e908524fe4d7c8249473222935fe82c8d7ea8e72eac3e48bc117862ee45dd9123175e0b5ca39535ba6b61f1a858c5a7216145c68b88f7aa907333c73251159fea445283bcccf1bd94ce659e94bd203d40066ee917120013d3681b90f924c23d32871cff5178244566f68f13199d411e56e91b69aff2d3c6bf505fa0be2efa901d203208d42165a18b54a0772d0481d502596822d526f7cdef2049407680e9024a04737bc811504d97e241326c0cbf11b0140565f890149feb2fcc82652c197e63602667cbf320293d867188f6099b7334c66d5209884248228f9c50b23e536861ac8da0a39347243de51bba3761f12909c41f2425420610e9080a31b37ac8c6535582864d527f4ccd71fd1332e6658cce98b317cc62c5179a2f24b026f5d3431bd546fe2d28417237d4f060308eb6a7ff07149ff5001a0024f029f2c58526155006a00934ca6b74d6c9f28eab239e1f0a9f2c7c327ca3fd436390850116096488a90e2a10b1f0c9f2908526723fd421490770b4a0ffca4186c71a923674a618c689feb1f0c28590851d2e3524a568ff51052520c0dc827304c61f0c9f2935b252e42149ed8ecf267200f477b81f925d607a27fad483222a3fd29f2cd4926b61f0c8429483295a1ef49b293e50c62142c77591f30c161d0439d8d42a10b520c8bc87a3222a3fd69ad8eab0f8646b43de81b904e64ce487994ad0b4a3fd46d190851c3d520ea4187c328a6352488f5453944a1f0c79d893b1b124ce489094532782344c72487bd011645744a88d4926b649ac5f9850b29062bc479b8bab179209cc95c91470b462d6c9f68a5120c62b7406580d1019232dc9df8b39236e4cfc57293991f824b9c57c8b9b265240dc9308e4f208a40ac90254838f8645e488a935b1d564ce47fa94830b4a0ffc36693ab259642846348d9c9dd339fc81c548384e635243d194ad0f7a45e459c893b1b124ce489094532782344ca2b8def2046520c81390791dd22c9c7fa8b5b0f3e2fcc9ad8f370ef61f245e48a5115ba46dc73f90371e7e426c919940a9e7f2bc479b8a0f1e7e286481993bf15ca2be472793b2a817467492e4ee9a2f244547fa94ad1dd21d1488487bd0f46502c145821f1b6e09bc49d8d891bde4ce489094532782344c811879f26b61f24512907928ae520c8138f170ad64e9c6a4933926b645e488a8ff520f23c5c2b594ad0f4647d43a28d471dd24424a05828b043e09bc28587990f221dec10994a1213a00f49918f3f03363bcc6b581e50c5633e467d82f721f635f46a08fef1b561f5c8ab8fcaa9431d1439492eb22d252829d3d3a71f2e36b4180909d1a823f8c1a08fc70faa471c7124f97a6724d6c8bc91151fea1ef483c8f170ad624ec6c4912128a64f0468994571bde408ca568a252906409c8fa8ee90e8a18542ea8d47221231b4137850b0f321e443bd93a71b5a42749918f3f20123bcc6b58f970c5633e467d938321f635f46408fef1b561f5c94d8fca9c4b05d46ce4fcb8dd63f2a6d6cd490e8a45e47fa87a30f7a2ce4a5692e11dd209bc99c912112763624a2993c122ba25442858f3b16b61e7c5f987990f224d6c79b877b17921ca47788add25d61cbc8b489c3264636b479f91b7269637ac7798a2f21f638947f7810b23a53c5e8bc94ad23ea1d146a38ee922124eac1378eab0ef63c5c859803f19ea3a9ca60535ba6b635243d19146a6b74d6c87087c2a6b74d6c6e786db0db21f0c28591af295a1f14a5c93e30f7952e6a5c87c29dbf3b7c59654b9a6b6352488f935b28563524a5693391b9e29444a8945b25722b749ad86d717e62d6c3e49121179224eca5c9453141e4f04821931b143232dc9df8b391fb94d6e3e187c504de52b410f917904c21b3c8738dcf0e364d6c36d86d90dae1f2499c91211e76142c9c88b39037e07149ff8a5128be473c5078a251276410c7248cb727ce4f049f894530b0a4b2c91253e7a2f2373c36b935b16b64f9a6e7cd49295a4ce46e787bd1a6a4d6c3e2821f04de00f49ce8ef724ca4bac7044dcf9a6a52b43e2808b27c54d6ea5687c5043e09bc8bc90d31fea1f0a8bbd17726b53f7659491b71cfe2bc45728af91652472c5cd8bab1fba2cb47278c4f297a373a69acd49295a34d41ae87c323323524a5693391a6a) (ReplayFast.packedGroup 6 0x275480793a928421d149738fdb1be633ac5ad8d892686344c508931b14a232dc8108a191e6e2ce45938bab0f922f2456e91b71cfe40dc6838095012e41d49528bc9164e2eac5cd9111293a3d345dd86e90dda1ca2952d2a5045a4e6c73a8b9b04d20d0c1a09261144a4444572949d1e9a44547738b2d1972354a952c7c31be64ff452887bb0f8a461c3e38eab27524b9c7ed87452842335c1438d0724ca025c0dc85a316b62ce495291ff22724e6c70e8d711ace31641da93c509c23b7421e844b1ad615ec1fb85391bc1341e3dd87c515ba2f2466b81b9138624e44ea900f16b64d0c5088a190f7e4b9c68393451736444459c87c51e6e2c9c49c93431b12344c5089021263632dc8db8e7f206e49843e38bab15ca52747a6911517722eec67b8b2d0e163b8c6a951ff8f8a3cdc593893913864d0c6c48d131422408498d8cb70f761f1c56e91b71cfe40dc5e489d5201e28645d592a523fe4d5ca498ae5293a43e493f8d931916495459e8b2d1aa63b8c5cd8f4c9dc71f1c49c87bb22463b8c78191bf25d93f6e31a86d70ed21e7c8f853fd8f76161c3e187c525be1f1c75593fc9be71f143e08df30ef61f1a6f9c7c10f761f0c3e28df30c6642c42c3850b10de0fa47ed87c70a9e366c70691b318b2490c95b87910b92173c9468ee11f921ae49634df38f861eec3e387c527521f042c3850b07d237cc89e8eab0ef646ac95291b31d6a36646b34d499672527481c8bab1a924fcc7a650b18f3242c2964ce0d23664b226ddc7bf0f8a1cd43bd8dbaa5cf1f2c3cf92e6a5271cbc94952e7a5ce1f0a949c73d25254b9e3e592e70f7543de87b87ba9b771f141f48dbb1d9a386a98ecadd2939337e1d88cdea84317b42f985a324fa508466b517797722eec8919176a00340049d84d999b3235aa83bc6cf2711421e8438d68a1131f2c36b8635211142c636590b0a27b1dec89e4ff18f961e847f84f13a49249526a4cae515f2393c6a487c6a6934eac767934899174f3c8248c8b1fea3c4c83b8d3f29054486a49912128e9322e94b8bc29ee712c47434f6b8f963dac7b9518fa3d6334c8c74f6b90ea3daa9f9cc4f297a42da6f5cdeb145d36aea0c8e189c7f1f2c288876b275638fa6d3d4bd1d3548b63e183f70aa648b282ac32f06824152884c70f2211414e9268f289dab416c76a501ba03642129e9d3d30f7932e650887c10faa4e1c65c9052a963426ca5852098f464822936c79f24da369c9e54e299c5236aa988d24f1ac938ae71587c2a8eb28444e0934314321efc8c68ddf0f824cac8d08a1128ea4cac8a09310a7bf1634921500b942225446ee8a19145e1ef43e0893920164cac9d68d7b26e24f7c806500b9bba286449c87bb145e4cac9d68f572015369e2928da698cb410c81151a7a6d2362a715c5211c5551a64ea9468a65f4cbc6b54cd78f8e335c3e591a70f761f0c9d48c650f7e4fcc69f835b23d24c6475a53f392723624508904327624c6c81187c118ca1efc7a789d51382403c50c93f31916409c82387c30f8e1eec63987c9195a469c9d48f3719ae461c98e93ff12a22c9c59c8e7f206e289473b8add1bae1f0459c93ff164e25445ad8f37239643e493f8d9314a22bc45728af9175624e45089489200e2cbc82d9255279e41248854c658f76469c3e18cad27524c744a88c6514a24f32632ca510f8e1eec8d3918716b63cdc66b87c3195a1f2c632835b1672347c5938a2527524c744a891b5239643e493f8bab17364d7c49c8d891422410c9d8931b2046409c8238e7f206e364c88f916f2252254457889d515ba2b9457c936b165a2cf492a9473173e508c5d7943520be2ef462793df20ba37c482c918f236145be8d38f3719ae1eec3e18cad0f8e1f2c632835b230e2ce468f8b27144a4ea498e8951236a472c87c89391b12284482193b12636408c81390471cfe40dc5ad927f1b262eac57889d51386441c8b78b2d167a49549e7904915ba442e5d58b9b24aa2e7ca398baf2846417c5de905d19ee442a632c7c30f8e469c3dd8eab18ca34fc993d1e90be64db29e6ca1112724ec450c8a25145e1f044ea93cd0f7546d65088939276228645178d8920864c6c3e087bb236a4c9ca1293c898cb1f043e187c919ae1eec8d39187195a4ffc59393a9263a25445788a1112724ec450c89d518ca48bc50893b11b12410c98d8a51196d48be8e58add267e4edc9178df114a24442632d1a70f861eec9d48cd7230e1f2465687c117562ce45cd93ff164e4c744a88b5b17923cdc5088939276228646c490432636408c4ea8c6515ba40a45288cb72222411c6f88e7f23264f7c9cc8f4c98cb469c3e387c30f76335c3e48cad0f8224e46c48a1120864ec4632531d8e8a105c366931d214931968c38b9b27fe2c9c5ad8bc91e6e2bc498d8a51204232dc6328af915ba2b92632cbab1672411c73f90371e9a35245dc8bbb22463194727502ba76e3d329fbcaf1196e4cfc8e593b726563d5c8d24c8ba8ce4c9a741c7691d0551a63df89c11e9e51a271ad16f1659335e3dd92e90f8544a63a29300a5631cd495853cda79a44429b5c9510f7a28443e08e4f26d6313ca5e8e2ea79b37c49959425a84a4f32885d48920b1401e578916f1c9e48bc80354899272403c5128a111cee1f0c57887bb29123d5c8859033236244a466b8e34a34f1f243dd91a70f8e))) (q (q (ReplayFast.packedGroup 6 0x1e8c9fc9265260a168c285943b2532509c8ec906b228e49f46b991e11d561f128f0c7bf007a4784a0d8e05265a48e498a4e418e8a0edc721516b9dd245ac930927f1cbb41149af8ff51d0239966678ded9bda34fc732507d86b6499a678c08b17722eec16b8e0f1b3a06040ba920ea77734fc12e530b8f7e00f42d4827926164eec678907d239a4cb498ad0a3194148b63de8429192d382e3a287bd1c16316a862d0c50d8648b498a52c9a59236729c4c7bd0b524e22669c6cf0d86511a823cb27196e409c823939f239643e493f8d931cee4d645cd8cd29b77113c6dd4d159a2a397266dc4a70b0a336a6a5cd6b0b9e352c7204da7a1f2369c80d5135a26a36e2a54d4a72952406c90150eba1d6435a98ad31521e150dea1b8d66a4c71e8c216842b24c549a63619268a83313c4a0c4cd3964e32dc8e58e35210a334c56e8b270f8a521c9a49165210948ae5788bab245645ac93f935f20923fd46f68ccf1d02350c8bb905a9e8b427477887c69b5716b49118daaa0071ef44a8915d2005384e7098f44a2cb3364752533989ea139a951c61125454096593949d224e2c9c3e290f9204a4ce47524deb92a2518c4ea92291bd645946d85467a93a4d2687c927f26be41247fa8ded199e3a046a18cf72236495473b9348a45748aca435349a6b24d2288fcaf11c72447a9e1d4711f02313c9e152bf83320912798cb271c6a2cf47985321a6564c84a4c5171a2e240128d2d1a5257d5266a4c94672759313ea388c4f26e1438e93f93cf21c5406e87c901b1e6e4af2888d27f22213cc65938f30a223364c888511f95e240dc56e9126a0272bc47929012a90728948684cdf99be1ef2901d26124fe480a727d1b11c9d3d46a538f512906498459490451e6e447aa43d487295d40e679b9038a4074d7c901904c9e633cc466c923e9c6b2bc471a504da09a3a04a294f31964e1f1492a8f31247f2bc491f5349a90e52bc59e4edf9dbe4212789d33f224e529c7a88f1324c22ca48228f3726913b5693f8ed526be446c5de8dc69e27407ca54901b1e2537ce6f987c2a4431a1434092212719371e8248d431b8d404e56e93b4a1c7364c8715483a94e407ca54901b29054af6594901ea0b7416c95e4dc79b8e404c7324d878f7e44c46c38d6a995b3b3c7b94df38f7637cc65653fd977a3c6aa54cb39275d49ce3d192509ee749347b94f13a4c2411478950e3a092438a94bce99276e43e493f8d931e4a407c59e9255279e41247fa92971bd9520e930927f290544469e790491fea399494bcccf252e350a88fd0f91fea49fc88f8e64a8c32844a309474a9074d7c90194171d02520a9a4d0f91e273fd493f8ded223f4d7c7408ccea10b2cf4842927f26be447c7fa8ded199e3a046a191eb1e26446a8b8cd8922e24ec26c0cbc31b014b065e192c09a872f0c6a14f1b97863c6aa0bcbc125813a065e08d42a0772e845d74e9995ce3a626e3cbc91b8d3fd65e48ff4a09b2f2482650139792404a7a8cf5120754ebe9d7903aa06f4ebc81b5039a75e40e2837d06f1d014ed69da94169c9f393c5974f5f9ebe1eea9eed3dd26915186a309110a24351848904e839d061f2a94fcc4518964a7a7bac7971ee936861878da0a8c34004a30512f996e40848234df38f8637cc97487ba9eeb1d0c7ba4df39be61f1a878c6c321e21f0c8978d6b0ba249cc9164df38f861d143dd8df30b0e2944a5493fd25ce1f2449c8d8928563ceca2790e9239e142c2d192df21621e444a88b5b1a3e4ffc75585d10bda1b6486d90f7043e09b45e48a0f16524d8c77887291baa2bc48218c6515ba355c4e193f10d9e379498d8cef196e4a348238d951cfe10c44b38b9b231a4cac6a48b4916963a6c6e5868f0d2a4e946be4df3a7fa4b9c10f8df299af428c7234df38f924b9ca5487c127fa0cdca1493ff0f464d043dd54a9a5ce1f1c3e1835d0f760d6c99353dfa7be52a479053458c624d12951c60f09c14cbe99787c4a7fb4ff43e34f739ee6359a9fec7c51d564ff43dd87c327524a8c6f94eed8b1a105c776924d211d4a8e2c685a3254615ec20f91b31d9e3dca951c56f254649329fec7c70f8a1f0c6f98eab0f764f7c20f936ca64f47a42f693269be71f0c3e292e70f761f1c7558df306ba0d6c9934df38f924b9c6f987bf0f761f148c387c327fa1f1c7ed8cd7272652c45cd94b71792426c5ad89391b12270c9a18d1314224c6c5288cb720423cdc5938add236e39fc7d687ff012a3d4c8ce9075273639d494d8a2520160c44027946524f5402e5788d49201650848df4fad964e24e44e193431b12344c5089021263632dc3dd87c30f8a1f1c97387bf0f9252dc56e91b71cfe52c45cd8bc916b6286479b8b39175637541438af11a924cfc5128a2f201646fc9958fad1f0246848f5902aa843173ca3e5465834e51928dfc9392686284450c87bb145e402c99591bf2421335e97387c50f864ff43e38fdb0f76461c5ad89391b12270c9a18d1314224c6c5288cb720423aac9d48a191e6e2ce43df8df3164e2eac3e489d519ae1d142d1900f03720a1ca108e47060a4cc40888dd527364e3c5cd927b034e44440ed929d15ba081c73f8ae5293a011405f946f206e43e488384b124c249fc6a98d6726be2cb462c9049167a50d4a399422a8431f0c3df93fd0f8e335c3dd87c5230e0a1c0dc89c31272) (ReplayFast.packedGroup 6 0x4fe63de821f0f8a431c2138e409eeb47847ba87cb0c9a4a243e34f75a3c23dd43e2822d26b61f0c2d1934d0e8a41e49fc8d3f0e221c7439092f12022022c6e18cd3261e35ac1f38d2aa7f31f0c2d1850b269a0bcc01e91e128ee4fe4a15857924ca4a64139933119e6440a7bad35b0f86168c285934d007a1d148f082231a3e1f1c3d185ef24123dd48ec8db5284e50ec978907927ba4eac8f990c501163c646fe8ecf0b1243ac6b5884901a24a4c73353fda7fa3992695c7c50f8e1dec6958fbea69b4d6c3a291e10f7e16149a693e1076e1f2c10f87c50f86142c9c593b9084e390a9a6d34d22e61f2c28b879f21121f1a8b9d34d23c208b43df87c717361cd4253877b22e64c145ad8829043e2ce49e5879f1a9a36ec3df858526b64abc9a684a70e6a43947528b2715ba4ae452889d5138237a47a78f7b200a25446a2906f196e46dc9cf92610f7a4574578893b238a449ca4e900304e6470c01f877b0f7e336c6708bab1dbe032489b5003944e2b74528935b13aa27046f487bf1e9e3dec80289511a8a41bc65b8585255e1ef48ae91c5164e52749a684a70e6a439475292b9236e4e7c930900324554f2e3df94770f8536ee8e187bf0b0a36ea6a6c7bf0b0a1f1c3bd871d1a9a336c3e15305a60a1f0a9a6d1e10f8a088c9a692890f8d4d363e2821f23c137e696587bca3c31f0c28591e11bf209cc0dc934d0f7a4f2c9f291d6a7971f2c3cf93cb209e3e4c7158e4ca3af47846fc87c3037209cc9a691d71a7e434c93290c6a3af47846fc87c3037209cc9a687bd0f8e4eac8eb53e58f8647846fc81b904e64d343de93e50f7e00f4179835b03d2434c13290ff24ca023c04886cf19be3ac49bd8d73253e1f143e393ab1ee137e63e1850b0f464764a138df90f9636cc71f87c69bf31f0c98287bf007a142c6da85a30f4647cc8ec9427287616246fc8e0b29221f1c3d1850b0b463b249d5877b22f63b3c93e8d8d0e86171c9108e8aa92352443de87c30b461e8c887850b2876478413c921f0f8e08ec9c092629c174784a48907d0f7937e6a4887bd0f461f146fc91470f8d37e63e1930523c2168c285943b1b6a487c03480631bf147863e1935b23c2071c70587c71dd6022c8f081c304e62d6c83581c717561f243e192b915ba4d6c4ea8a5123d234fc3cf8db71baa2ce4367828b20f23cdc75591cf127645c4a2b8cb7236e52645788add14a24d6c4ea87c320d63bac8f081c3038e47a469f8eab239e24ec8b89457196e4ae48db93b10b461d149789079011637541458b390f3e36dc3cc877b037e07145ad8bab0f92142c79d8a25291a283c868932b19c231b48fc8f130f862c145838f8123a24ca4316926f21963d043c08d369e272e6c7895499964e4e7ca4c803d23f2407487a9431029e50a280ecb2714a227543e191cf127645c4a2b8cb7276247a43cf8d3f27561d145788f3b144a407456e8a0f1e0a43444e1932b2226449c812904721c6358c8d254998f864d6c75591cf0b461d149788f3720f22ce48f48d3f0ef6142c4ea87bf2386526485d8f450e6a129c7788cdb007e433487a91571a9547e65dc8bbb23f233c2782c77b0b46142c7829277286d33869d585a30a161efc8e190bb19c250da775c7451dd6070c8f04eeb9dd61f1a835d35b23c2071c3e18e0b0f8e41ac04591e1037e07140e18b5b0f8a2ca49ad8745038e2eac3e48af10f86168c79d8a2525722b744ea8a5123d234fc3cf8db71baa523459c828b141e41e49788d9f1d36515c65b91b7273e52646d38add257229449ad89d51b3e515c65b91b7273e2bc499f91e90f3e34fc3e193ab22ba1d142d1850b1e76289485d8ef10db246cc965893b18da25446f593b11be24f249df932b26b243e489394af252e2cf4a38925519e2438a6d3c9c327e2444c868932b224e52746d3927f1b262e6c9a4549994a2283c6cf9457196e47a43cc87910f3e34fc3e193ab0e8a2bc42d1850b1e7628943df89c11e9e161485d8735094e3bc46f491131ef6526473b93950db24d642778cfd29464a5a835d35b0e8a47843e1850b20d61e8c76c93f91c0a1f143e193050f7e00f42d1850b28764a649328f1904f207040e4881f221a1f1a702ceeb0f8d44363e193050f7e00f493291cd221a1f2428587c51c0a3854851928b1ae2480463e8f992206320c65091f718fe46f463a8ff120aa328c64c8333233e3e7a8f0c7c723c209cc9ad87450f86168c9d58ccb1eba478466587c326b64eac1398b5b17561f2457885a30a163cec51292b915ba2754528915d225a022c69f8b3904c64fe4a3b942b23e615e48f48ff320f242c47bb8cbb0f7e270c9f8893b2532162475f8eb919ce0d5401e9005239a02ec06680d11c62530ca2b89511bd6360c65b902d26564cfc89394a7275e406c79b926b21aa43e4888911724aa4cf4727501b92762bc43e28b292646406c80f8a0f1736410481f8ed49ebb1ef41db91d71a7e097413292650d9e3d749de9388a3af47a42f691d69c9f393c59e4ccb8f864d6c9d582730e8a168c665948506b652b2665c7bd19961f0c13987bd27ca1efc8088dc3007a513c9ad87450b46142ca0d8199261634fc38e87110e4209741328f7d24ca1b3c9e38d0899971f146658d3f0e420974132926520ed332e2858e9723ae09741ad8ccaa7cb142c2c293e5280e4eea8f0c7c70f86)) (q (ReplayFast.packedGroup 6 0x45541dc8745227547de3e185a323ee1f0c2d18e0125a61f0c2d18d0b1fbe3334664943b28821f1c3bb87711be6478404584211a654b4e3d18570a3ef47dc3d185709d6351043e387770ee237cc76b91610f9647843e0835b0116425471b81132662330c8518eb1250e35cc3d18e231eca1f0c2d192d323b248c4a1d842b23ee38047ef8d0b1a673b3c69987c121fa3dcc24c94130b3a405c2b1814b286151063d18df32882070c1798273007a07a43e48df31dca45843e591e10f8246140bb803d011609cc97d90951c8e17bc361923528624cec686866f1cd1391e1ad907d2662391a8c2c03d04e61a848c2918aa2c342548b087a10f8e1f0c28e91ef07fa37da8b0c7a11be6022c84a87c504de45848f0821f0f82446c0bb806b066e370c3e190571f6a14741fe91d9193a4d7483487c6a6bb1f0c28e87a123b2168c3e0935d1f164fa49c151619dca42543e187a10a3a1e148b083fd23b236ca772c6431dca4da46f987cb06b647843e086310f8a50cc3e44ee58f86168c7725095a12a1f0c6a787c6a12b1e8c84a8d5f26621f0c1ad92d326d24dd43e18d5f212a4b4c28c85a30aea4cc40888df323c21f040bb835b038639cc3e18d5f20e6425496993690b4615d48309331101e04440898df323c21f040bb835b0386022c7458df3011647843e0835b038631246618061193d3a2e7588f6521821f14a2086311d161a1c6928e1904e600f483e81e925f6402492b90ce9ce71ef47398cb10d8e0ec490e9053192e50f46b98d791a7a428c85c86af198601848328c6f1a7134962d184af1a4a3f546968d2909ce1c3c7b74c9f811609cc64f8caea12b41846af933102261f0c6f991e10f820d6c932842d08424254797924d1ae648cc8514f2f884249946af87c31be647843e08f2f096247dc6b992332145425694d909526e941863e387c30b4637cc8f087c10f4214743c292f524623b9474b9061085641a43b38f1d2861357e3e387c31be647843e081771abe022c8f88273007a4beca138df323c21f040bb808b04e600f497d82f30b460d6c0e1821f00d646e4966915b1f66415c057946d0f9202e405a8c8319420a848e68cc325a2383aa13c7c51be609cc2d191e10f821e8ca138eab230e41849198ecf1ee634ba8f8cdf31abe47c48f087c106b64da43e4915f28661f141508df3011647843e082f304e600f465291c1233e461c8c151f19be61f0c3e391e10f8237cc321851d0f42168c139803d0dae47c478e918b0ae14736089809122a93456a4691e10f814c1e17893069f5702bc23d8faa990f022c82b5375a5024dd2839d0730f9652dc3e450738f8614743c290730f7a321c36385a51a2941ce17981c31be609cc01e81e919e61f0c28e87a126b61f040bb810f01164bec8399087025603d48e684211d39421e9ad87c102ee043c84380f523d9421e9ad87c119e6421a745c03d1d1549d61ff8e1924e937ee3e28dfb1d3d32d624084731b393e263e2833b1f1232d47da51bb993a46ea79ac2731aca46740198f349ca3168c1fe8e5109c14eb69d6932b27a24032798cf31282d34563e1864307fe345294bcb27196e2bc48238c4f252d318e7da8c6318f646a2783c7c319a23c1a876c5d128f933a667490eca5570ffc71d92ab0cf532fe4168cbf2822414476582b29d271ef43e183ff1d263b447284e938f7a1f0c1ff8ed1270939ee3e184af1cf634b42744e73886e110c7398e931bcd35d66ba91331c2d3e9613980331f4a02dc06191372412097a7cfd31b225d45168a28f9ea6274a6491d4f8b8f0a12c47c59312a6b74d6c6f94f8b9caa3e2a8c4d043263639248c48f7aa7a33d5c9e85247a48e51e26d8d34321a236c45088f95201d37be6f790231e76284482151cd9b3a47347a54fed81164bea709d2311d2e45fa7e2c06701923f12697c7bf02ee00f41798d2f1906384c7f64f95a6b627528b4d2eb22d23cd4790918303d21efc7ca80f51e95446e3e2826f2375505e9af941722364ff28f0d1e125721f2c32692890f8d4ae68f0821f25721f0c3e387c526b646b63a28eab18b54ae68f08829257246b43d192f10f92478441492b9045208ac66b87bf23c220a495c930523594bc68a387c6a5734ae49ad92f123c21f0c3de874527724fe295cd1e10f96193494487c6a5e3478497887cb0c9a4a243e352f1a3c21f245d592f11a7e1e8c3cf87910f322d6c10f8b390f8a1f0c95c91cf0f8d4ae63e28b2722ba2b7449d92b915e229449ad89d522e2515c65b933f0f86168c2858f3b20f228943e28f37164e43e481293b726562c1458394bd1f0240cc6f5862d24de432c3c09134a5731f1c79b8add257229449ad89d5127645c4a2b8cb7236e4e7c93f8d930f86142c5128b9b1eea50b472e51cf9d56473aa16cadd257246dc9cf926126b624ec9d8808b04e63dd49a6803d13aa29445dc8bbb05ae0b54a168e0f1d7e44dc7d38a0f1c624344784932b1386403ca3352f18f864784978821f0f8a3cdc5938b39011609cc5ad8bab22ba3dd49a6935b0e8a2bc495c8add13aa294428585a328ee50ac9f689c327e224ec06880c9222640147e093291e6640c4837939f196e4cfc9db90f924aa087c3e28fdb0f8d49568889255167a407c89391c512a24ee48278e40a5e33dd48a387c69eeb3dd49ad87c30e8a47843de93b927f21f2c32692890f8d) (ReplayFast.packedGroup 6 0x44be3de895122ba022c6598ddd04be4c6c897828b196e4e7c78e87c717363aac93093c5236624ec8f29475201a472c87c927f26be41248b68ec105d6418c9c3806726b24e64798516d8f7e1cd43e0912922da3d829bac7cb26ea50a4a42825d205e1ef493283ff0b4a4bfc96a8fcf1a213d8685b8f30a78b022c1ad8eb3045a4c3c3e487bf194a070c9e293a907fa146c7b08ffb20c63b04894937d1ad54f1675587bf011608b43e482a106b63acc65281c304e63ad49e28d6d20da359c894937d205e37129e2ce1d1ace4f149999099228639541758f91198d4f167f2937d0b461d141da93c521de1384271853f098e4e2a760c2a106b64ccc8a1506385d6418c7604f918b1a3e4278ec7bf199233346688cad0f8d3b5e28d8f611d76423a9e0c273082e109489b803f006638746b88efca127109c21287bf205e1f1c965924d1d9e12c47434d11876649346888d231ad5334e93290c69d671b347598cd29e4f407c88c4d118f861ef41f98d111fad525e6f9949723c21f02a4bd4970f3e3c9c3ac85230a4a3ad48494f279be6478479350c99aca43249e0546b8baa51aa793d4971be609cc3e38f271dae1da478e87c525e651643df91e3217245fc97487c29e4f3c9c3cf87c70dae1d9c3c287c29e4f3c9c6f98273045a18d43e292f322360cdc035819b1f6a37043df803d237242e40578c791ab207148ce87c326ce3bfc99b8e37248d35666f986350f8a01ac6ac822d04e60cdc7da8f270ea21d5c88d8dc10f7e00f497991b9217202bc63c8cab0336097418e8fbb1f123edc6428c8d282a4bac8ee4dc18f8e525ca2c4f279be63c9ca4b94590f8d3c9e3df817723c21f026acc7c7292e1e748a3511996723cdc88c512b990a44aaa28d20728a1475613991d4a5b71ef496d87c2a37746ec7da4c978f7a10a464b5497a92e1f1a715ce2b25953cb636786c31e59525ea4b87c506b635647938d591be6525c3e2821f06b65212793cf2724ca3702793d0c70f8535663e187a1212a4832a4bc6d70f8614743b487850f3e525a99cc08f1f614aa66218c4503aa4aa2631cc8518c5421e84387bea41b14742d185709d2347846f94d119a223a4297bd2cb25ee359a623cdf31882311c0479444a6ab4d549068d9126714bce9798d589b0f1f2c3e29367218142b63e4935b0f821f2c1ad91610f7e1b0c3e187c7215a1cd46c38f2718e21f1c9428d150bde18c48b087bf09461f0c7ab86b50b1a49446c78d270f261e6c2818e291d593d5e89187cb14a245844e08de926b6284482187c118e20d6c1508e75144a3d5c7248cb70f7e337466c932b1aaa2ce456e944d236e3cdc88f8b9b164e472c87c90411756411457891270c62128c8928d7919aa1f0c1a1834125361b0c6529095238235fc318827322c21efc5828b0724823b6c31681dd02e6019c8ca80af1f5e022c9288d8f0f7a1e4c3cd8e291c7535fe80f8b3d18d6505c3d190b11afe1abc92191b10d621acc2c09359259e39dc7888db0a3834d6c3e087cb0c6235e466a8c7106b60a8473a87c325361b0c8b087bf03860c1c139909523821e8c85886af24863b0c35886b30b024b3c7888e3b0cf61ef471b808b23ca4bbc6618d69249e3d22942c7cb26b61f041ad82a11cea4a6c13987c51ab250cc68d936920da4a12793c7cb06b631c40e187c726b61f041508e750f860d0c1a0929b22c21efc13990950c6249a4916808b20da3c9c3e5935b0f8231c41ad82a11cea1f0c94d926922c21efc84a8d73193e495c7f2924c993f1f0c3d185a30ae13c9e7938c471ade330c0308e37193e389c92190e50d52127495f4f278c621efc1508f491aca1e8c9288eab22860bac7934d878f8a4d9ca1950ada10641b485652bf9fca359a942cd230f7934569ad87c10f9618c4638835b054239d43e1929b04e6070c84a833700d650cc9b481450286325c8368d15250a4afa6d8ce3b269533663df912519b233544e08db11b0e24ea942c2350d124a142ea91fc992f1f0c3de8d23192d31c63e487c30f960d6c99982550542450c17585ef26b61f043d186c3212a31c46ed822904ae094432392791a3638748af8d711e4e36843de921ba74648da93ccd6d20da49e2793d35b0f821e8c76186c30bde1abc6528d71198e359c9268f2724361ef48e3948a998f331c91b91c7230600fc9e24ddb8f96087c3e28eab0f8d456e29e853f1c4d418e8e38d9782e6365a766c337043e455c3e151e5819647928b6c7bf1e9e27544e0935922da38bc21b8ecca12b1ab484a91610f7e1aac3a290630f8d4256215842d1d9e1f1a6bfc7c5164e3cdc6bf5161a2c21ef484a83ff0f85458684a8e37038637cc04591610f960d6c8f087c102ee456c3e191610f96376c6f991e10f820d6c12893070452094c75894411dae425471b81c320e60ffc3e48e8d077236a46b691590e8a44ec7284da99be6070c84a8e3722c21f2c8f087c128823b5c7588ddb04a608a41ad8251260e0ffc3e48e8d077238749aa87451b51456e3e2826f043e456c19b806b1f623e0c9b392869f07044c0188f8322a93a363e582a106b6022c8e68e8d1ece346c06680cf1fd650bc72d8cc11d5e0ba26edd1610f96376c15087c89bb737cc8b087cb23c21f0484a8e370116330c3e3944106b6376c7118f6523ee45843e58df323c21f040a18eb10116070c6b98d1b1eaa)))) (q (q (q (ReplayFast.packedGroup 6 0x50cc9a687c0a5bf318c69f93410f7e1f143e494330f82161496f517d98c61e8c3e2821f1be634fc93290e722fa446c0a18c911fa545f666787c098c7333c3e093410f7e318c8f493190bda17cc8be91ae98c71ef463187c50f8637cc045806b24da4da498991a326cd318e9a087bf0f8a1ef43e194771be6022c19b806b043e09bc9368c631d864c4c68185191d6a47a2936d3410f7e4f7c3e152079be6022c3e093410f7e381c6f980911a7e1f2485a8d869c0f1ef49328f2126324e8c75a90dea08349fc82052bba5763fd29a0cdf30f8a4d0470387c719a6481c045926524da1ef2903c7c71be6333c3e0817700d609e401e917f015e44fc8f481c70be617b49038e0f1cc61ef2703cccf0f82381c9a080f51be605dc3e391e724294d069a08df3199e1f148dc87c11bf60cdc0bb806b1fa6321469f8df3199e1f148dc87c11bf60cdc0bb806b04f200f43d194a5043e4cbc85c8e6d21823ed46ea9451015e32ac65f4fd39a7e333c3e08df3028a1e8c7e95341999e1f043e283371be605dc0359341190a37cc66787c11bf61f1419b806b04f23eac9cb8e0f043e46ea9a0cccf0f824d048bf932320f61ef27d5c7c70f7a37cc66791b90f8205dc0358279007a087c85c914723d245fc7d581c7082e472436791009c0f381c97a81c723d21f1a97acdf3199e1f1497a91b90f8237ec19b8e0702ee01ac13c803d043e42e47da917f015e4d0464292a726fe046c90552f5999e1f043e292f524ca45fc97487c2a5eb381c97a87c2a40f37cc13c819b1f0e4852703d13f1be6333c3e291b90f8237ec7038d3f1be6333c3e081770f8a44fc9038c6118be1e8c9704e079a7e1e8c10f8e0718823582903c7c50f8201ac19b93671909381e3e28e07199e1f040bb806b04f200f46fd932f240e359485c8e030f7a4ce47d58e370f861b3495a5041a0823a02997c7c500d60cdc10f826f237531ce639932ea02b4f3c82c905d207532f6342878119794e5e01e87c102ee1f146fd806b04f246e49cb503ba07640545cd905f1e3541b61ad8df326b61f04836948526ca37649ba4fd1a1a24c82631cc631fa137ee6228c4b1bf5405680a92c11b013f5e94d8fd6a40f481c86454a9a952525c7a84d479a8e37ca9a6d34d1be5412e8258df2a3ab47543dd5379a6f237ca783ccc91e0d47968f287ba9f8b3f143dd5345a68a39e43e55121a24237c29bad3751be54ce699c8df2a39b07548e653ef9b0a37ca88dd11b1be542d685a8df29bdf37bc3e150c38f7a1b3486193ef1eb14d3e305860d09c14be610f87c525f237cc1ad8eb324d14be66f9827303861f24150835b26ca431c932944704ba080497c934e9fd33fa42d186810d0a1a1c70c8fff26023f9439f93032876456c92652f986364be2888d0f9224e3c9c8884fa3a63237d475592cb27463ad28a2d1451f4551869328df30116431aa0bcf27282d37c63e089d51be25182740d35f1feb41147fa8e81202b40546f6509ba6b6426c3e04dd982863872a1cc22d28714d4e9a983ff045a37643df914d1aaa447471692c50cf644c43058daaa69f37643df914d1aaa09cc0e19095269e46b43e3519b8d9e1a8c12f53539c7a070c8a693531bb21efc6aa85a304e644fc8cd871924461ef49a790950ae1488e91186cd283249d28a6c7c5043e088c71e8f83229a3b1ca1787c69bb3376484e92a10c72376464a8ef90456335c3e44ef9a13a3f3476352a18f8a087c1118fcd1d8d37666ec81c304e645849a787bd07fe1f1c950821f0446381c77c8dd2a5431f1495090a31ade311c3668ed11d05428e0e182f32146459c3e452a18c7208a49508dd29bb3458413981c3188231148e680911bb2080c12f4ccfa3c237ca80ad015292e333a9bad49726e949a6a4b92689c5738ac3e55275a4ea1f2a6c3d4971b0d42b6a4b90aca82f525ca0b520da41a1f2a94bd497252d3e0e3c287caa2d7525c8b55047a92e411a9a4d4972691438ea4b90e2a223525c88852c1a92e4b027fad4971fe94216a4b9084a4db49b43e553ffa92e4ffa90ad2150f955236a4b948ca5d34ba43e55459a8b21f2a6e9cdd30f9550a6a4b94289df33be43e552dda92e4b72731ce630f954d4e31a87ca9cdb525c7365433a92e50ca950d2a10f954306a4b90c0a5eb4bd43e552e5a5ca1f2a73ad4971ce93faea4b8fea9f9b1e143e553618c921f2a669c6d70f9550be43a87caa6eb1f2c1ad81c304e647843e0937522c20bcc01e81e90f920a84a5b9433285e1f143e185a319a652dc2d182a106b645846238177007a0bcc65281c304e6310c622809102264d847e6937b04be1f1c3a284e3235a0c0c9a9813f1f063e948cf8f8d0255334e6698177266238743a2935520e1334ea428cd304b94dd63e187cb06b63acc3df91e10f821f24a1987c526ea49a68589095215a18c43d185ef22524df435785a324d21acc35885710f0239ac29f8dbea6eb28948f087c10f960d6c3e494330f8a3cdc59382a1285e2eac7598b39142227046f49043194a2b740e1827314a22d6c9ba912f045a1efc1ad81c304e60ffc2d290930116097c05d93c11dae3f9c6688d711dda387401991369fcf4f04045835b1d6609cc1db84711dfa00fc21f9182a12716941ff822d0f920a841ad8eb3218e109c8498fe728fa1744965924d270a345c6918f5b19d20eb486c87132211) (ReplayFast.packedGroup 6 0x41b43de5087a6b61f046f9932f18aa35548434e919be63a443e0932f0f8649a68b087bf1be61b0c93451b9a372333c3e051b99be650a48a3821f237231046218c451ac2347c3e151b9a3721f0c68fd4291a3e1f1c69f91e90be617b46678df30b46493475e8e130f7e2e6c6c451b9a8521f2468f91b90e8a451c10f8df304de52349cd87c31ae6316a68fc7c728521f240df81c5291a34fc0e391e8a85337cc8f087c10f920d6c19b821f28521f0c9b485a31a3e42543d185709a3f070c6f98d1f25c6499486351b9843e37cc8dc90ad06b60a849548d8724b64b728dcd35b1be601ac10f8273228e46e48a38c63066e087c6f982730f864ffc3e387c31be634fc85a808b1c0d42d63e38b9b26b636229ffd42927fe09740a187bd216a42e473a9459210146e63df91b902ee00f46b28c450122468c9c9907f220249643de83b90d9e11eca188f1f0f8535966f9821f04e652dc0bb803d228e3594624808f1f6248cc88092591c6e1b3c05a8e589acb52dc8a38c630f8e37cc01e817726b601ac19b821f04e6359498890750f8635cc0cc9081048a3e1c2ea8ff30d123a1431b86590cae4b6491b85f31d6a3b3c9268d1d1d0d48de91b849d0db63aa291bd237225a3cac69f93dea5b352dc63187c71d5618dc32b86591be609cc7c3821f00d60cdc12287c3228e00f40bb92d928fa21ac2f98eb520963b3c68e8d3f266a3b349ff91a70f7951f68a392a718c637cc139947d1be609cc045912d22563adc18c80fb19123e82a3ec7bd246e16941ff947d0a3251e475e9156a4b7496c15681c118963114139835b215a38749cd8fbd1cea1ef42ea929b28fa1f0a6c4ca5114221f0c69f93df12763624821917f13824d0c98d8cb7204237cc139821f228e098c3678bab1e421b6484e9319144a2d6c9538c6300d60cdc59c8d5b1e6e457467291e515e23e7c9cc8add1c7237cc13985a501764b2c75d8e5e9c7325449a594751c724f0c7854e859aca41d43e18e852101356e3de85a52596356c7f58daea9032ce487c525ba4b6355492d830b055a52043df525b8382496c1ad90ad0f8e1cd41568c931cea4a6c0e08f2d191e312c6229445290a4dd493287bd0f921f0c9b4907b060e51f496a85a507fe3f5c8a2871d0b9e3a846988e4aa4b71efc179835b24b61f2294cd29927154b5e0a1814528193fae9b4851b0a323fac96b8feca8b317547f65147a28e1f1a988d07526214a9e95387bf0f8e51643e48d131a7e1f1c95387bf189a37cc139835906aa1f0ca3b87c1204e4dcc85b8f5f1be6019c13992a70f7e1f1c6bb8c5518a6313493293791aba3aec86e8f209ebf1f1c95387bf1be63c847af86d91d2e49342f98fe4a04f1f1c95393df0f7d4dce9b98a25254e27046f487bf1a2634fc3e194771422410c7248def14a232dc81387c11be609cc5cd87c72326318c790931927be1b645d5893b26864344995929d201a25444a792cb01163b0c7e2500da01a4d6474c8df3254e1efc69f94770f822d6c84282591d863d8a74cce9920261f1c6898d3f254e1efc79086d926321f0c9d18df304e6022c9b293251ebd4e8e3de921725964e8c2f990dea0272bc48098f252026492459c90f89e4b3c9493f90391ffa3a027afc7c7254e1efc79086d927be4c646f994770f82019c7618fc51ebe1ef49d18e44a6f3483c9bc8d96a64b4c943e34d13a54e1efc3e3873518c637cc66787c100ce344c4a8894f04e603243e1808b1d763aac7769137007e50fc24e92cb1c8a146c8474d13999e344c52894829a274a9c4e08de91bba344c508931b14a232daa41cbab2906318c6f987c3199e1f04a3587c7254e1efc3d19251085a10ac35591faa4a31e8c3e192a70f7e49443e18ccf0f821e8c6f98ec329063d8ca1993691d2d51ae9ff821f28661ef40a2814307fe358415390811d9a51aaa41d2a70f7e37cca41934916b61e8c66787c1210a1f0c761927328c23d8a9a4d3732692289c5938add204542165ad87a30f8e4c9695387bf085a10ac35591faa9074dcc99592a7138237746678a112905408e5cd8b3924924a9c4e08de91bba344c8119325253a4e7c93087c70f7e35dc6268c631be6527487c908524fe4d7c7fa8bb91776448c85b870b2066407c8938af11d56168c8a38745075e492c13981b926ca12c46fc8da2a6e74dcc8d087c0a6932e6c5938b3924924a9c4e08de91bba344c8119325253a4e7c93087c70f7e464c6268add199e527450890f9269249fc6ef935f12763fd42c68efb216d3e8e7908fa326321c5c965921a9fdb4a6ca3e5431a4ca105ca1852a7a54e1ef46678fed0f8138e671c94a8a54f1f0c66787c11fda37cc0bb806704e600f42d283ff28c251e27f6cdf3007a05dc1398feca66b1f046318df3266a4a9aa02cf3728093c9e79390e2a2d7449c80f91cb22d5368ea308da2a54f0cdc9534f0ba36e3c2c89393b5206e4d0292cc06b04f202ba7b1d2ef1ec64962848d4b70f7d3f5e2d283ff1fad3c8e9a18f23127552a689394a8a28f1e8c8a352f7a5ee1ef2807d00f21223512631cc630f8d3f464e087bf2686403c7e85341a4c24aea631cc63268251643df4c638f86318c3d187c5043e37cc69f93410f7e168c96f936922fa15ec85d87c12236481c8ba821f04de439c7cd8c9118ba346a96fc7c518c61e8c6f98d3f26824b7c93294090f92)) (q (ReplayFast.packedGroup 6 0x411a9efd3df1e424c647388df512761b6475a8c77249a071c1398eef15ba4db46828cff24d248ec12f8b39267e4e6465e85810d9e3cdc858939f217a4c3c888921122520ebc5cd92f722d5444679b8b3914a2087c5128b2721a24edc9959110a3cb4dd45d58f4f14a23c8c6678a1112a2516c821948f1f3e28946f78df30f7a45743e387c323722c9c3e0914716b64a9c63189c123ca1b6436d871b16723cdc909939f12764d2ca3a9297231e2e6c95d51e593824dd45d58f4f0e8a29447918ccf14222544a2d9043291e32dc7cf8a251bde37cc3de808b22ba1f1c39a87c323722c9c3e08af1228e2d6c9538c630e5209cc2f685f315ba2ce46568f37273e4ea449d934b23ca51d49cc9127263a411c87c8c4f1e4d49769ba87c90e8a1ef43e38735228e37cc84d925d26ea1f2484d8df30f7a022c3e391470db21b6c6b68d671ade503a92ec729038e09cc92e4d6da6ea318c3e187c70db21b6c38d8ccf0f82484c6b69375228e37cc919940ca427484ca4d4f238f8e1f0c9ba91471be63c8c80093750f8e3c8c3e18ccf0f82318c6f985a526864dd43e38f230f86318c7558eeca68724ec9a193b113821d141db817726b634fca148eab0d9a0ffc97b8ef10db64b2c6348d9ca0031ef44a8915d0116518c6ee9001138224ec3a293270f9234fc139939321364974a0681c71ade484c71052f7a6ea318c3e38eab0f92426c3e191471be6071c13985f324ba4bdc6668cac9a8f1f0c3668d469e471f0c6f989c31bba4d0c4a8893b082e3c8c78785190a365172a14c7c31e0237ca9b6cccf0f824db413991e4a6b73c8498c8df50db217cc90b4fa398c63aac7d187bca2d751d48b552bba6ea318c79b8b3923722c9c6678a11228e2d6c5288f9f26364e7c65b926123964aea9bac7c326ea4d6ca148d19253621248f08e750f8149a63c8858f0af139d63e482a106b639d4a3094391be649a43a292a31b22458c1009446a547168c951934f1b7e13841db87bd0c0e33b433a8e8924ce19d46f987c91f9a3a246c287c5261e1a1c8988e470f7d499e9338fcd0f021e1c10f87c50d0238649d2879123d21f1a933d2671a7e47a43e352678f7a499c6f951e1a3c237ca68ccd19199e1f0268cc7c926ea073c1ad942926b61f0c2d18df31a321ef40458287268a41f472393650f7e35d497c8df326ca4254139808b210e383c6b480671d761e8c2ba4d199a321f0c9ba835b1be6348c9b486cd26a5348e9ad8d190f864dd4a148df31a46362c13994612872073c1ad8df328024aac8b090951fee1efc354879b1fd1362e6c58d911a461f0c68c946128723c1c1ff9375039e0c141ad82a1285237cc95682731be54ab695592ad1c324b14a0191df06364d4a68ccf070f860ffc9ba81cf06b650a42d18df31a32325c3e1937506b60a846f9851b1eca499ca1487c307fe4dd40e78df306b634649628f0726b6168c7688e931c1a34ec692914f245a499413990d2992f325c9ba8df306b6499a64bced11c1a325c96d926527b550a6a1487c4a6b74dd40e787c306b637cc9ad87c127de4dd46aa90910f914fbe3e2821f27de1ef41ff8d191da6137494091a728661f22940c35b25023b32769c5a31be63b4c6d192e0a6eb4dd46f990ad20da52dc3df91b90f8a1f0c3de90c7084e10943e38eab195952de9ba94b70f914dd66f987c31e021f2415091b90f8a333c3e085a306b6070c9ba936902860514759916102ee1d1470f94471ada31148e6937b07721f1c8d68eab289602e472884b125913ace9ba936906b637cc75981c304e61f0c78091b90f8a168c3df937d23121634a36943b08720974a1c930f18e61f1a8c4d1b90f8a3cdc59c8a5113aa421c5128ccf14221f044e08de9231232dc593937526d21efc7e19321239643e46cf8f9f273e3d3c0a1835b1be63acc0e182730f863c045d5893b28d24a6484a8b5b1c3e0974a23927f006650e46c99183261e3ee473d935922ba479406480bb1c6a4e644a89119208a3c5294ccccf1422289449d946923721f1479b8b3914a2275484387c1138237a48c48cb7164e4dd49b487bf1f864c848e590f91b3e3e7c9cf8f4f0286070c6f982730f863c045d5835b218e4a648f292ef26e24e649ac8e35167a31ac6c9904515ba4f3c8dc92690f894f3e5ad8e1f288e446401993cf2076460c82e80bb292a4162780d2651e013c5678a9014a643284451290d113821f043e185a314a24c847e8900f28da24ea843d0870f8d368e93287fb1b45421e8438e911be646e43e28c5526ca46b43e14c55a10e3a446bd835b199e4dd43e08e7b175646e459387c518aa31449cc8e911be60d6c04594470516521411481c319662ce49ba8ccf0f82289484389d51422367c652814315e2311c5ad8c5118ae3744a388d7b14a22b746798f35289a1efc4e082eb206237a45cd9387273e3f0c724926121a2411499593f72902505a73dc7c30b464da46f982730f7a431c1ff83b724ca39ec96b80332185505e893927f282d392651287c313aa523c72490a91ef5421e0e187c7210e4d6c3e087c9054237cc9978e9106b639d494d8c411e5a1f0c6bd85a521da09cc12e939b24ca4b546888c9a988341b43de5087a6b61f0484387c31be64cbc7558c410b4a0ffc36694611af63764748906c9bb309cc9ba8dd91ada420c01983b927a6497c8614c419d22) (ReplayFast.packedGroup 5 0x37a48218f9f291e289486887c723722c9c3e09375228e2d6c9538c631e6e2ce49cf8bab22ba4cac8a08f0d23d62b749fb90f9173641028aed37517563c8c6678a1127be270c6f4904318c63cdc8ae8d3f18ce2ce44a8939313aa35148e58b9b25754e4e9ba8bab0f92457469f8df318ce1ef48a382730116333c50893df138637a482187c10f7e05dc79192a72726426c5cd940d25760184643939898cf1f0c1ff86cd0b4a457469f937518c61f1c7558df3199e1f049ef87bf02ee451c139803d18ce499420b92cb212e36746b8925f233a503412e825f287202ec98791ad27b2430a633c7c3218e37cc3e185a522ba34fc66787c127be1efc0bb808b18ce4dd46f991470f92022c9ef87bf199e1f049c9909b25ae3874a068ff91ba9319e3a283b718ce351c65a930ca2bb1f0c8ae83ff0b4a31a49ba8c630f8e3aac6f98ccf0f824f7c3df8177228e1d141db8f0123d24c9c73881c704e6367490b803d04be351c92f80bb218531a6634915d97561f1c3e1937517364c9c6f982730f7a022c8ae8951199e28449ef89c31bd2410c3e087bf02ee3c8c9ba92a714a224ec9a58fa922424e6495d4c6990524dd463187c71d5637cc66787c127be1efc0bb87c3228e4a9c6349265082e109c21292cb1d9e35c477b8273246636748ce826322d202ec8d64c698f864dd463187c71d5631a42f9924d1e5131a69ba91e90f8d4f7e9ef93750f8e1f0c6318df30d9a16941ff83b71d563ba46348f011dda333c3e08273230600fc65686371dad32b66568cc91df93ba621384251959472e8dc8b271e46333c5088a5120863e7ca478cb723963ba45128def0f8e1f049ba914716b64a9c67b918f252d4f7e5288f23199e28444a8945b2086523c65b8f9f1be61ef404593750f8e1cd43e191b9164e2bc48a38b5b254e318c3a285a317564f7c69f8e951ca64c6473886d915ba3ad463b924d26da4cfc59c8d0519fe49a491d93991e6e42c49cf8cbd0b0242f49db90f924fe364c7fa8b9b26bd4f7e9ba8bab0f86168c3a28a511e46333c508895128b6410ca478cb71f3e37cc3de808b22ba1f1c8dc8b2715e2451c5ad92a718c64f7c9ba8bab1e9e1d147918ccf14222544a2d9043291e28946f78df30f7a022c8ae87c70e6a1f0c8dc914716b6318c52891e524ba27549be91291d4a45e43e1937523ca49748948c6326fa3a944ea8df3199e1f040bb8bab1e9e3c8c508895128b6410ca478a251bde1ef4045915d0f8e46e48a38b5b14a21b6436d871b1672484c49d92291be2411c78692111c5e35ec06591d4a2f31ca40e382730bda17cc8bc8b39233632b4a1c93a9261e24ec90892291be2))) (q (q (ReplayFast.packedGroup 3 0x4ad4221924298c724ec9ba8c631be63c8c8a38f3716722b74a268a51199e28449b2894f28b6410c98d8cb7236e4e7c5d587c90f821ef45ad92a71f461efc4e181771b3a2e6c9308a2521a24eb4a4e940524fe4d7c7fa939901c2483a7d1d3751be6451c79193651f45518e6f98f2303724dd48a393650f7a0ffc139882904c61b3c69f8ccf0f82253ca318ddd1382270c76890f32136395c63b9233220946b66f99375228e3c8c6319365235a4dd46318df31e46451c755827321a64d943de87c30f92510c3df8ee9218d46b68d687c2a88708a41158f231be6426ca214c779dd231da791cf23199e284452893df1386) (ReplayFast.packedGroup 2 0x4ac28dcd1b91c5544fe8dc913ea41b46e49064f83a3723e0a7b5d1b91ed53db68dc8f6ca5d346e497452e5a3724b929b0d1b926c138f68dc8e3c99a746e46695283a50646e68dc87c328c21f1c59391ad1a7e3c8c0dc8df304e64dd48a3882904c61b3c3e4828106aa0d649b287bd0f860ffca318c63082e)) (q (ReplayFast.packedGroup 1 0x333c3df87c11f064c8c3de4f838f863e0c71e8f6b26c216948dc8570a5071f0c71e87c725063db2972c7c3227e38f47c187c71ed64b949068ce719a6) (ReplayFast.packedGroup 0 0x3e192e9227e1f1c94187c525ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84000809000080084000000000000000010084020000440000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84000809000080084000000000000000010084020000440000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000809000080084000000000000000010084020000440000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [54, 58, 77, 86, 91, 100, 170, 175, 187, 204, 207, 215, 230, 235] 0x84000809000080084000000000000000010084020000440000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
