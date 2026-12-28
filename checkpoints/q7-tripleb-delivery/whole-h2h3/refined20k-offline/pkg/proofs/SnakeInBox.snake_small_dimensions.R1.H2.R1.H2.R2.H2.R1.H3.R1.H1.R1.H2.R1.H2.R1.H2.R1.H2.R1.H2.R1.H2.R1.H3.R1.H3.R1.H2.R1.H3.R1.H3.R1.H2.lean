import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ee39c71867)) (.fork (leaf 0x15e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f23c)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x79072)) (.fork (leaf 0x1822844e821) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12e82c)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023846f8a1)) (.fork (leaf 0x19226444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb255d2b8)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c4b81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe9dcc252)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239454869)) (.fork (leaf 0x16a2744a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd1d9c336)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1318b2)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114621440))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a224446889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xca58d240)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xff5f73ec)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca38c52865)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba56d236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x149862))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf15db256)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141852))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xde19c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x154878))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x10a60d264)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43a869) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17a2ec4e89b)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12789e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce31c53867)) (.fork (leaf 0x11218f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc6d8623e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf225c)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d6394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb6565234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xeddd4254)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd5da4246)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622b41882d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x152874))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x10760740c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3746689d)) (.fork (leaf 0x18622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba36c6a8d3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1141f5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe6dc638a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625449883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xce595242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e1a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1025fd3f8)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d239c718c7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x126645274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbf57723a)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf55e3258)) (leaf 0x10f1cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1722644b889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b1360)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2b44682d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1762744d88b) (leaf 0x143856))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe05b924c)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de39c638a7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x640a813024043084)) (.fork (leaf 0x1101a1) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfb5ef3dc)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce394718c3)) (.fork (leaf 0x19623445883) (leaf 0x138840))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb4561234)) (leaf 0x360300588ae1582a048030))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2844f81f) (leaf 0x14785e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a824)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x123896)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x106605262)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 1 2 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x115623444))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2744a81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe5dc4250)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121812)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2b452825) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x130830)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da39452865)) (.fork (leaf 0x15a2744680d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbd5732e4)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12c8a8)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133836)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17e2dc578a7)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10f19b) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe35bf24e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc8589310)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d639c71863)) (.fork (leaf 0x15a2744688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12b826)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x124898)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x153876))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc758e3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe7dc838e)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122894)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1035ff3fc)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x11218d) (leaf 0x128649276))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xc157b2f4)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x6604c)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf7de825a)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b22644a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023f44087d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x10de14426)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 15 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc33837) (leaf 0x110619268))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2c45788f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xdfdb824c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce38c63867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc3d802fe)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfadee25c)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11e23445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb355f2bc)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x112a23)) (.fork (leaf 0x1be2844f88f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeadce252)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x105e04262)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc5d8b3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128820)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xffdf83ee)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xbc5712e0)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf25dd256)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12581a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xba16c2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ae0e264)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13583a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da394568a5)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe2dbe24e)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12223c46889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12f82e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d639c718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11b806)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xee5d53a8)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de3ac6586b)) (.fork (leaf 0x10e195) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd65a5348)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x15229c52889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac738e3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xe75c738c)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d239c64869)) (.fork (leaf 0x16625c49883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xcf597242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1131a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x102dfe3fa)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x10e18d) (leaf 0x13b846))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc05792f0)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12d8aa)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10d613424)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe0dba24c)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de39c53867)) (.fork (leaf 0x10d18f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11f88e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfbdf03de)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19623c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e26c4b88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xecdd2254)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd4da2246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x106e0640a)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3ac668cb)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x17a2744681d) (leaf 0x1458da))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe65c5388)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23a473869)) (.fork (leaf 0x13625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcd593242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xba1540e815)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x101dfc260)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x125643484))) (.fork (.fork (leaf 0xde14427847) (leaf 0x11d80a)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x4e01c)) (.fork (leaf 0x14227c4e821) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf45e1258)) (leaf 0x394368670cc1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdbdb035e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2b45288d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10c611266)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee39c5b8a7)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422744d88d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe3dc024e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x120890)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x19222424809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xfedf63ea)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2344580d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb956b236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd85a9248)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x109e0c264)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x10d1df)) (.fork (leaf 0x19224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb155b2b4)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1298a2)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd159b244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150870))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x103e003fe)) (leaf 0x3a43c86d0d41a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c53867)) (.fork (leaf 0x13e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11e88c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x6a054)) (.fork (leaf 0x1c22844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf8dea25a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12689c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x10e615428)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 7 (by decide))⟩,(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x114a27)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdf5b736c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce38c638a7)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12e8ac)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x202384688a1)) (.fork (leaf 0x1922a444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb2d5e2ba)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e2844f88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea5cd252)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2744a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd259d338)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x105603262)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x107147) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13a26c4681d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe45c1380)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c728c9)) (.fork (leaf 0x16228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xcad8e240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xffdf825e)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239462865)) (.fork (leaf 0x19a2744888d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbbd702de)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023e470881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf1ddc256)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd9dac248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xa213c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10a60d418)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2d4568a5)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe25bd24e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11318f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x14620c11803)) (.fork (leaf 0x1c62cc51883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13a2444688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xee5d5254)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd5da4346)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1622bc1882f)) (.fork (leaf 0x1101a7) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x132834)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14624c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac728e3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c691520))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe75c7250)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a473869)) (.fork (leaf 0x13625c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xced96242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1111a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x102dfe260)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c718a7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbfd782ee)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5a034)) (.fork (leaf 0x14227c4c821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf5de4258)) (leaf 0x1181cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10d613266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe05b9370)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de39c63867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfbdf025c)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce394718a3)) (.fork (leaf 0x13623c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4d62234)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1be2844f81f) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12a8a4)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63b47586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd45a1246)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2bc53827) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x106e06262)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c841) (leaf 0x13683c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ba2744a81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe65c5250)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x12e25449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xde13c1780f)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1308b0)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744680d) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbdd742e6)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x87)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf3de0258)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10d197) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb024a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b44682d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1338b6)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c578a7)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x144858))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe35bf37c)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a224447889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x120810)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfedf625e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb8d6a236)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x12b8a6)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd7da8248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xba15426845)) (.fork (leaf 0x1d22a453889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x10960b414)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x15224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xda19422825) (leaf 0x129822)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a2644a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd0d9a244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x103e00260)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c638a7)) (.fork (leaf 0x11718d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11e80c)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x6704e)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf85e925a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722844c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12681c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x10e615266)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdfdb836e)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc4581300)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2402803004003004)) (.fork (leaf 0x10e1a1) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfb5ef25c)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d639c728e3)) (.fork (leaf 0x13623445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11a804)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4781f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xeb5cf252)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16a2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x123816)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x105e04406)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba354668c5)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1288a0)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcbd9031e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1005f93f0)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da39462865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbcd722e2)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x85)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12c828)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12589a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e41a)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3945a8a5)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e634c59873)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x146685286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe37a)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc7d8830e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12f8ae)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb7d68236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xeedd63aa)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x124818)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe7dc8250)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c54869)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x122814)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xba16c0e81b)) (.fork (leaf 0x1171a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1035ff260)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10f18d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc0d7a2f2)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf75e725a)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722644a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdd5b324a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15787e))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10de14266)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 15 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43b869) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca15424845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3d479873)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe0dba372)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ee39c53867)) (.fork (leaf 0x11018f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11620c05803)) (.fork (leaf 0x1c629451883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d6394718c3)) (.fork (leaf 0x19626c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xed5d3254)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a2744a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xd55a3246)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x108a0f) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10e1f5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x13a2540e815)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1025fd260)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11d88a)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf4de2258)) (leaf 0x10d1cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdc5b124a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x20238440861)) (.fork (leaf 0x15a2944682d) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12266)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43685d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe3dc037e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc9d8c240)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f725e)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb9d6c236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4781f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf0dda256)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xea1942a845)) (.fork (leaf 0x1722a452889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x109e0c416)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1141df)) (.fork (leaf 0x15226444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb1d5c2b6)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe95cb252)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c244)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x131832)) (leaf 0x1111d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15e2444788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc2d7e23c)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x73066)) (.fork (leaf 0x14227448821) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf95eb25a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdedb624c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x134838)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b5a1d0c81f0741060e0c18970876b04040878180875b1d1c4bf43ab8bea25ba1d0c829106625f415082d283b72ffc0ed8c00865f0cbc4be428792f60a1c4f08282850f0a1c4bd408d811a139c4ba439392de1b941c0438392da207c2858530870325bc23388ef0be90dfe11c823302e9020e04184d112f90dee1a1834b00d20dcc0bf436d82660d821b3c975024e07521b1c1ab0b3616521abc7ed14561faa0bec17d12e10d5642d885d02ed0d4629a896c869b0c8419dc40507c90ce6204894312e90c3e3fa830e866b0bb4169833385520aac0ba432f85ea1f4c187c7f903010c3629c896c861725d4202808b03950bfe4b8861d1436185a17dc92912360fb217cc7ad0f6205da17ac97d0f9e059c3e942f1851a0a4c0bf42e79bfe383a110c22118c50b8e1108c6085bf088462f42cf84423172165c22118b5070e0e18b72858f070c5b842c583862dba161c1c316d90b060e18b6a826f04dc5b242bd826e2d8a15dc13716c10ace09b8b5e856304dc5ae413982722d1a153c13916890a9609c8b42853f04e45a0429b82722cfa14cc00b166d09ee1028ae084f3081456f4277840a2b7213ac20515b509ce0f58abe83fb07f4557426983fa2ab20ffc1ff1541082e0ff8a9e83cb2a4410581e51505099e1058a7e84cb259c39c425792ce16ba129c96b09d1092e4b384d2846325ac245422f92d61222116c96b090908ae4b3846e823b259408e422992e20ef41e1897f044f16fc30d42258c4216842fd422398ea1d1c63b422198ae000462c4217969216a45a5421582f225c2100c8fb12e2016c4bd402984b200a413041f592de17ec4fe85f883e72adc55c81e7899e25ca09ccb3b03562cf209bcb5916b604d609a85cb0b9a25d409c897e826b25c409a813712ea173c4bf41d9969227145a541c396ce06c45b441bf8a1a25da068cb27164a2bec4df8afc816f0344588400b80162c8458881bd0016080c1028b21016e2b445708af3001608140f58b21016e2c8c5848b0b15f62bf45778adf042a2b3a0decae5137a2b9a05bcb11158e26cc564400b842e02dc1028ae304062b541008ac503fa2ad40e181bf03b2079c0f981bd001638347058a448017002c52941bd837a29820f9c1f314d5079e0f38a7883b3076454441bf837e2a620e1c1f5154d02de102820303d607f40ff8af715f22b945738ae115a22b4c5638ac1155e2a8411081e503862a045418a7d14e202dc53742219522034c5454217840a080c0f58b0d161e2bec57e820f15e62b845698215957e2adc4d78ab8841f2bf457d8ae513722b9a105c20b14da0634537420b838629c2102cad7035e2b62101c1eb04022b0a0f5c203040a07ac0f281c315262a545468a81150629f453880a114dd08160ff8aa2840707f45584201840207fc0fa8aa4840307f455941ff9536000c54e41fd9552065c55541f5837e07ac54b41bf83b206fc54341d983ce076453b41e783e6079c53441f383e607d47058e09148507d60058a5083e706f452f41eb837e079454241bf83b206fc53a41d983ce076453341e783ce07ac7048e07148107ae0058a4e83cf06f452e41e5837e070c53941bf83b206fc53241d983b207947038e05147d07960058a4c83b306f452d41c3837e298c0e181d91c06380451d41d9801629220e1c1bd14ad06fe0df81c31c0a380c51e41c38016292a0dfca59037b25a452a400b92ca291a004c00913f6002a0dcc00913f2002a0dbc00913ee002a0dac00913ea002a0d9c00913de002a003c00913b2002a002c005133a001a0d8c0051336001a0d7c0051332001a001c005132e001a000c001132a000a0d5c0011326000a0cbc0011322000a0c6c001131e000a0c0c96b12ce26220bfc96912ca261a0bbc96712d626120bac96512d2260a0b8c841001505be3ad800682db1d64003416b8eae001a0b4c755000d059e3a9800682c71d44003415f8e9e001a0aec74d000d056e3a5800682af1d2400341438e36000a0a0c717000504fe388800a827b179c003413b8bca001a092c5e3000d04862f08006821f177c003410d8bba001a085c5d9000d04262eb8006820f175400341058b16000a081c4fd000d040627d800681ff13dc00340e989ea001a071c4ef000d033625b8002819712d400140c98946001a063c49f000d031624e80068183126400340bf892e001a05ec495000d02e62248002816f111c00140a1888a000a04fc0070886001204ec0070882001204dc007087e001204cc007087a001204bc0070876001204ac00708720012049c003086e0002048c003086a0002047c00308660002043c00308620002042c003085e0002040c003085a000203fc411001101f6207800880f308bc0024077844e001203ac205000101ce100800880e307f4004406f82860012035c141000901a609f800480cf04f4002406582760012031c10d00010186085800080bf041c000404d820a0002025c09d0009011604d8004807f025400240378126001201ac079000100ce0398000806301bc000402d80d60012015c069000900a60338004804f0194002402580c60012011c05f000900860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6cc405884482f325b428381788b3b238c47a88dc844b08944b7453383f61c1a1a6c34d130110ae4b68533140e0c321f6c9730d1a282434543e993020fb44f683e881c310ac07043b9877225da2ccc61712e1165630e89708b270fb44c043e587ca26021f7c3ef13010d861b0897e8b231aac4ba458f8d4e25d22c6c68912e5162e35489748ae718644b845718c3625c22b7c5fd12dd0ae615c897c8ad7000439041b5836a24322b1c89512fd155644e897e8aa7225c4bf41b7836e25322a8c0050eb9153e449897e8a9b226c4bf45318a6225b2297c52f12d914fe299896c89ff06bc27f453d8faa25f229cc7d112f9094e04682528a6f000410345358fa625f2296c1ab02210afe15f897c80f7065c03d452b831a00ba1b5c36b12fd0da61b4897e828b06c40a2417b82f625c2036c00300d905960b2896e8a5306ac2ca41cf839e25d20e8c1d112e907360e6897483a7074c4ba4281850225ea288c5fb12dd10a62fa896e85130a244bd427f84fe25ea1f3c91913010df6342897286f30f9c4c042a5832e12e213bc6d712ed0026004842883ff0de41be898a837b0a940de8b2f164e2c9413b81bd165e03445928b27166215b45888b15160207fc57281bf15cd09de077896c837b144413b8b11037a14ac288852903fe2c0c5748275096207cc134820b099e099c53d89a314f914ae288896d15fa2c0429481fe837b2bec58081bd03fd14a657280a715cd05860b0896e8a4702c405781748a3f25b437084cd06a1146e4b7849107c2191418743f192da119c1f84519975218a45d5431b863605d228bc9710c42089a28ac97105fe125c3128180899f133c547427784ee2c621ebc3d71bad144e1eb8dd48a2309dc58d41f383e62aea258c4b11595141611a897a89fb25cc35a868889f736cc6da84fb079225fa27dcdb311fa36d227ccccb052a333227bcbff0d72300227ac9730d66168434644f392e625d4359868d020e1aaa278cd1b0ff63472277c637033e0604276c00502fd13a661e81fb1875139e6068c0f17fe30045f989d717d5137e16889b705b50f0e1e1897a89b304cc1b444d384c213464d0825c88eb25d40e981cb06d200fc1b9445183f61be44b883c700b608521b2c131025e25d437c897086770b5c4f282d080a325ec11a830100a10a763fb87f313190a663d787b3050b0cec4c042798782052c1cf427392ba11d20fdc97703f61c0c4b8420f92e217242324205850a25ea101c317074a0d0a0f5c36512fd07660c68450838725cc3468a170d1104e62cf8684826f25d42e086b30d4d02ce665829d1999002e0ec84d1038604dc0fe8b57027209e4139800b03d6080c1028b37164a2ce4572820f05322b9c5728b27164a2adc55c80b30a3625b214ccabf15a60a645728b25019e2b1a14ccae1159e2b7c57a8b09016e2c72139c27315de0a640688b0484f30a64068827916122c7c0058b3889a32dd45bf41d997262e442688b8103b22e0a268c1fd16a60af416382a796ea2df20fec2a709a209dc58f81fd04f22c2a268cb3504ee2c645888b33164e2704592427783fa2c1c582820f03ff079457541fd83ca09cc57841e584ee134426981fd03fe133c0f244d383e62af2268c4b11599133e545805d151912ee6248007189512de6418005190912d64bd8c910492324a182cd49060a352a1fccda9076236aa1ebc3d71ba60fe46e843d787ae26020dccdef037237c213dcdf7001237e213cc27315ea09ec258820315a109ce13c84b503e609ca25ac4b1159d07ce55b8973157207cc041896c844725ec63b8c750446087c4bf41cb839625d2259c5a70d0912c6563808d159112be5928b27095b15fc2bc81808957116429844a9835e05fa253c4610bf91296000823b0412081a251c68b12e5111e4b682ef05ca111c1a843859b1a0e146c744a18a021164228449f826a023435081ca893b1f344be449b8d0625ca24cc1a11315125e4b884650212185a0eac1d512e90fae1f5898080a325ec178817f00a20a1a24ac84f10a205da248c5f712dd122e2b3818080f30984014834b068601e4034817e891314dc4b644878262072a1b9c37306ea05fa195c32d065605d2242c97d0fa628a43ea447f85e2096a23dc7cf12f911ce2bd857d131911c645288a1113e228c0c0857508df15dc4c6446d9b1a229c6c744658c2a25c222bc37502320d22227c97d05ea1f3c109826480bb01744bd41e397fe078c6004179898614c203bc97112f610441e0817d04fe05e403b806502fd11362e2817687af37446e983d7123a25f2225c8a9115e2632224c85710aa05da223c4c912f90a0e141897a888b2ebc5e244438e8a11063f78a0b0fd110fe36b8976887b1f5c4be44078622101a21dc96d020203fc29744398716262a21bc59d0b2910d629f854d061908a61e08228886736f40da8dbe886336346c788b5116e0602217c6e512ed10b60c0872d0fad10ae4d880dc884f0b544f582d0884b33bc68244239aaa06cc6ab440f9bba103a210c6ad12e9107e18b83e6882325ec1e0828287a70f4c6f3440f87a63792204c8a1113e2632203c3f707dd0ff644c897e87e325b437285030a650f8e4b786e507c325bc2fb810d0be90f7e32a859482fb25c41e0817c87bb188c313898c87b736341bb8d8e87af37441fd8dd287a737840db8de287a327b416c43b9944a)) (q (ReplayFast.packedGroup 6 0x84c36cc4cd08f505ae503843c82c705ac0b18538821f0df4087858c8cbf25cc376865e8daf086c29b42f785ee20bc4be46d5807a14aa366c15f0a9d0a5e14b817e8d9718840c046c9835605da362cd870bf619b4360cd951b2e0f6c6be8d828d7f1c942b546bd9b063642105cba903322eaa0f2cbb3176a14645cb84b081a30794068820a8d773354358cca9197d18f65d4863d17551ab65d4818f17551aae187844106ae1d0c26d818086d325c42df854d027615c20f5c97f03d627841b446a99ae2360a107c20f12e11a9e15381b88d4b2ea431b8baa8d472f545ee46a1848e09040ba469f8b3605da34bcba90c5e2eaa34ac04f02f51a364bf8d7f07b617d46c28d950cd91a2e632821318cd19a61b88668841f172447d820f018215c230dc9750d66186a344c52902ed1a1e68086859a263492341cd251a69183e02c860e843b087429b467f8852031c288467d91c623b44c6467b91f6083a33acd851b2919ce18084de8cdb16e421183d30a260a9c20781b883ff07fc0bf466986de262a333c6b503010ede1db897e85af0b5c4f382d28ccb2f745f94661898a0a9232fc5a106f90ede1b783b706d1197635a84dd0b15130626082a48b2325d42de86b30b2110b64be832f061e132c216465388c6159c244464b861e0604396853c874f0e9c13c464392fa1ccc493847a8c7f138415243b387660e7a31dc96d1052119c251c96d099a1bb429843fb92520fec4be40ff86fa03fc251443f8dbe10fa055c0a9015605d230ec331067a0fba021c3a9008609620e8c1cf138e074230dc5c10b21186622d81d88c2f05340ba432990be2604194885912fd096e12d89dd04bd18564b684c90aca0d42081c97d0996163408185348c27052c4b786df04ed0c6e45188a50301079e0f3896c807708f4055803a86330c6418d460f807202ac0a4852a880f101c4c0460d834a068c0ba4603825a14b22fec327064a05d20c3c187031605fa01dc03b02a614aa287c50f054916de6b78d80859f35946a082ce8b6b347c69745b399f234422d8ccf91a1516be6688ce68b5b329465d44bb994a330225ac4bb096916ae6028c1a8b13301461044e985822fba267cbd917dd12fe5ec8bf485370a6c5e2400f801e2e8225ccb87174112de0078b9a89632e1c5cd42cb856616d468642b3856616c467d42b384d216bc674426984d213a46694269844612dc65e4223844609a415982cb18d9088e1118ca684d312c413485ad186512c625385ab1839129e1bf84cf180d0dfe16084bf17e10b0616084b917b50b0614d84b1178d0a6e01784a7176100be00782c11739003e158829b17110036007800d031a015c1bf802e8b0f0c2441d44ef8c5e066c27743df909606ac2e2859f07bd135638685b68927240c249448f928a16ca219c95f0b110fe64af848e879f257432542e792ba161a15ec95d09a9047e1e7811e83cb079415e420b83ca2c54105843316590ac60f282b105ce2c5a1ebc3f907ad16e62dc83d68bf7362c6cd45f99b12366a2fbcd8b1b3117d66c48d988be735ac6bd45e99ad635e22f3cd3905c5179668c8d2a8bc7346469445e19a2e34a22efccef1a0d17766638cdc8bb7332466f45d9858a32c2110cc270441175e61482208bab2ff460845d397f630422e8cbfd1825173e5e78be48b9b2f445f3400b80162ef2163c00b17750af658a82b083cb0af40f28aec857b2ba458141b99bd206e2153cde91bd906f60de8ba484cf06f45d1400b837a002c5d341fd84ce2e2a0dec5cd054e0b1c15e81bd03fa2d522e6c267171d172e1338b8c837337ac0dc43d39bbe0f4a1ebcdcd07ad144e6e4851287f3369c1fc45b99b4a0fe2234cda308d1108e6d0846885c7351c17142df9a8a0b7a182cd4308460c146a744238846356a2daccf70b6333942d7cccf09d332e425bc22319450b1663982c4858731c416142bb98de0aea25acc6b0565088e16584b5096e31a41118c78896f12dc64344b5896a3252110cc3904410a7e61b829e84eb30d413a44bb986209a2165c5ad059612ec61784e9187d12ee25d8c4c8b5b30642d5cc03099f2fb425fcbd709732f0c258cbad094f2e64160c29b17090ac6595820a853710cc25382c105622d34594829a894f2dd45bb443396260b9e5748afe83e729f40f9427b94f607ca0dcc2e704f606e46fa427b84f637f2173c2e7086606e46f9443384f637ea1fcc4331b760fe46d8443388663712234c4691b720fe46d744698866370a171c2e3060a354a171c4231abd0b7e16f83051aa10b7e2118d5c859f0b3c1828d4c859f108c6ac42c5858a0b3c1118c80859f12dc64742c5896a3272161c2c3058a088c63f42c5896e3232161c4b519350aee15d82c3044631f2161c4b719150aee25a8c9885670acc15d822318f50aee25b8c88856712d464b422184420acc2748c46856712ec62a429f85c60a7c2748c44853f12ec629427585be09d42748c4284eb12ec6284269859e09a42748c4084d312ec627426784ce0b140de8b510575099e5ba8b7a8417082c16182b3053e2d3a105cb7516f107ce13a84b103e609a41058267099d011e234804712d9128669f82ef1a790c26184897a862b065c25f84b8822306ac18a81170221111e176844688e725bc31284a688e306342504437835610da189c89f114211cc23842078002082418982068367) (q (ReplayFast.packedGroup 6 0x2e7a0dec1bd176d1e8e5d48bab172e274c5ca47a19b1a0ddc6c7479f879225ea3cdc6f912ed1e664b786df083d0db64bf840506d9196e32d89728f2f25ec02d830104fd130e26182a48d6f263435b89210b191e563f28a2f0fcd1e4e5d985190f191e466808d951a2636143c7cd250efa1cfa3c6cb83097225bc5d98bb50d5a2e54258478b8a6a0bba3c3c3010d42109a2e8c2350ba11e06087818087470e8c1d9477789e23482060c96f08c2030230fc8fb0d96187a3b8c96f0c42168c288473792fe172447d854e8de3076402446ef84020852345c73102d517a618781810e861fba060c0c10e411756175898a8ba30b9416d448992da13242b28488894317542e88bff18022fdc5f589d717d103a629f80e90a610ee61dc841d130111d623a897e8817128420542e385c6102a15dc2e30bd109d613a82ba84cf099c5db45f3837a2ee2205c40b0be50c162058d76858b0c1468f8d3285870b0c34582c5196510661618cae879b0b0c6564305860a106216fcd3705bd0f261e4897f11f60f344b8440d928610344ba43c9879225ea0f4c6ef12e61bc40f4896c8ddf25bc37789728cc300543bb456b812215aa2e5c08f0cc10da61b4897e8207040c4b9450f81221dc226cc72b0e6d028e4bb86ff0b9500e60518038887f10fc4bb44c58cae1314287432392fe101426c424384860c8a397c7650e5d06fe04981be86ef0e3c1bb47238e4625f20c1c18312e11dae32a859b0a51092e041824a84cb084c13241e589720792320c641175512e610b84b881bf022406f47698ed61da40bb477f8b360df2191c3230dad1df669a82de8ef325c447d84968eef17f436b477588ce011c12c477392de116420f459f8b3e14a2397c4830e5d117624185010c32117412c4501890614023b8c0870f5a1d142b5476f851e09823b6c743041e06023b3c1bf02ed1d8e18e831f02e91d2e4b9874b06f90b7618082dc837f023c042864f0dcd02b605681bf12d91d7e25085e88ebb14ac02383aa8eb711b44bf4759805e0a6c22286ad17291d5e6908755883234c418241d183a225d23a9c96d06a227f424446cb8c4a1b2a3a8c13b03011d3e59380f316491a0e689868305bd16d61ed843112fd15ae24a872b0ad50b3e2da82ce8b1f03bc2bc896c8b17162c50c858e87f70fec4b9474d92fe0dd409581ea8ca3194427184c08cc30be4330474b943e126a124c24912f51d264ba8be909ee1c565f98c088db325bc233871483ff25b457e81fe83c71b644be41db83c6076c4c544f592e61bb427a46e986ca1142273cc0f09ce2fa45f945a988b2076221ccd8d1b1e0e1421c43ad97fe1b0c600421f843e0eb208dc11b0b5225ba1bbc377071a25fc0bf88b50dd11d1e6928d951a6a361416f873f881635d239cc13103d51346264818088230e9411b82f109a201e20bec05b082101de4bf85551436154a016c97100ee25ec4b8805307820a0c016817c83cf1b8426685308107020c0f3447f846e11fa39bc21304051ba600181808d8b1d142b541cf92ea074c4d881ce80ef016c03b468d8e861fa2336c1f1042905964b7811b02c9067e06e803701b1066e5d48bab0336067c0bf448b8aca122a076c211074a0962075c0eb01da262a20fc96f0b4e23a4214436193020fdc20f421f843e25ea0ffc6e9056101964bf836106d601940ff450d814a25b40df8276814f09dc28680a712d9179e4128831131905ae4be816b0a7109ee13d86c48b97140c13b44fb84f61a3225ac27b0cd9128625085e6859f13ec25082ce860b12841824217842e172a111c68b096907ce10b868b03e6088c66042bb8d160aea253c21703e6129c61042c38d160b0a2ecc68b0bb1099e10b826683fb085c0fe400f83e6085c00741bd842e06f2159c1f30d16085c1598d0a89d3085c0f984e886ff085c0f9837e859707cc3458217059509a60f982170d1609a467344b783e6085c25b473583e6085c2538c1a8537085c0f9829a805f085c0f9802e8563085c0f982b081a3085c0f980d08583085c0f982c117e9173e00585ce8b9b002c2e645b984f616e21ebc27b07ad11a613d8468884709ec21145f389f617ca2f4c4fb0bd10b7e25082de85c7128469d82e2883313ec6b3440b89f635a21ddc5070a1205da181c40b07760c0c0fb84190011140628081d88e5f140430c472989ce2f4c5ee471f92de11cc23086250e3d1b0e36386c303011c8e29c8a270a691c864b7856f0e3f2854248418382f6273c0c146d9903a1b62041c08312e508ee11d823f02e91c7626e87e88e372c9c2b68b248e331fe407187ea8e2f25bc22c87158dda10a2389c1f3042e00bc222829b0a322e5a147c28f0522262a23ec2f104320a2222ac47d08aa0762388c97b19b213e2320cba90d5a19044b7470f99aa13e2383c2db05ae090405542c7883a26044aa89768017085c163870f172a1c34383800a8e1f099c005470d8d5a2e0227dcd610652358a10bcb49169613ec10b897289f7046c4b7427b89f625ea0f9c70d03e6011c13d470d92de09ec02481f28e130bdc4b6470783fa06f2325c64b12f91c161de839e8e0714645c1416782ce055c3f646eb918222fc0c046e9964e03bc59246cd8d9a153233dc67b12e11b9e0bb84490b8e0d8a32ec65d12e900e602b80388dc725bc0bb859b0cfd00e601c852a8ca7194c4b646db92fa) (ReplayFast.packedGroup 6 0x45c296813501220ff2078c973124e25fc12989410aaa024643181e3105d00364bd839b072e0e541cc83910e0a25fc42a827912e21d144198391072a26041cd8397073225ec382897f0122143c4b984cd0dc2215436287270e4a1d146848279172a25c41df80010f3e010c4ac81db0f7e1a64155829f17d603c41fd8343022e0032078c98112e61334370837d087203c234cc3011302206436a46678d66199a006c1750a4600f4006443982360f641a1429f8d321cda0edc043130225cc3708d0912f61c144bf8279172a25c41df865b0c9a2fac36a82ab01e20fec3e382fb0686250408b844102ea012414f40f18fca141415188111ada34b42788cb712f613e4650898117a6173c57d81ff042e06f45e58be109422e7c3c98bc917ba139c2eb85d90bba0b1c67984250bc21d7c5f98973099a1b846be8dc7103612bc41a8b11060212dc02482d505ee0b84175878b065e076c3fc86a51812111461284cf0fa216241e68275198632a43888cbf19da33546808ceb1a2633f46928d0f0efa348439f87551b0a35c42fd86c11b060f5c1e986a7081e144c2348d91087203c43d04049860202b4166852304c2096408b827100920d0c03f852d08560fd4147812301f607b417888378112036a41ac4cd0dc2140c245830d0a3e20ae402876985ee096236ac97f04a625042a7813506020b442918143822e14b2048c39b072e0e541cc83910e0a25fc42a80010122024c3b487db028605041cd8397072a0e641c8870512fe09e44b888330732010c1ca8391072e09e41cd870513021e7c4b986e1105620bc1fd892706860de408b8333007a096412e82cd04e21b52419c975106324fc39b482f92e613344b8881b104920ae0d181a502ea209e01e80b1001920964c082c708f605ac17b830f04c209641378049007a0b6c16a8333015a045c296842b026a02fc06485728f7f16341f683fb0f7d1f3605e87cc904300f402a410792fe205424d8121020e153240fc11b06f90a7e14f86d481e307b407880de903725fc2df881507fa048424d48198346205e29182d0902b042c09e83fc80ff0d0c03f834680870bb4021407d93020fcc1f7807d069509a628282a30fca32dc134443f8fb210fa409c58904e9044e089852c902320444bf8dd91282376a408cdd9081a376a151cce1054633843d98ce2854725f41518ce28b9b14145e585cc89cf2fe4273480b826a103444781ea82fb05f44bd47ef86a227fc18647af815a0c0421346b98d7207844ba43b58cee147c29880c507691a7e22c869e8e5b0df41da858c8e5304141be46f188b602e405086f1075e0972301c1170c051b364be872d0fb914165df865b17810fae4ba8beb17ee1ca2163c98107ee0a841bc40cb92e6202c3f080cb130214141f582c702ba25ec27582ad06020d82275c15d0fc205ac21e896d05de1fc21b0c97d09be0b6c4b682ef06c10fae065841d13010af6411844a84a726041f583e484970bb43f740cb92fe0b1c4be80cb02ba1b343f0809d0e861ebc129853902d613ac15e824b0cb225da163c2c712ee19644b942c7858e260440582e507ee0a8432d8379063e0c7429182d712f5203e137826088ff010423f40cb82ba032c4bf480d8e7e3612405c95912ed202610882028c2f053c30b40cb8e86032a34dc5ab0445094e3f4869b04a52016023804912dd05b6024853082b7056c0b6807690071f9428c896f03361d3c3ac480197fe077c60047fd83c22f4c6008bdd0e2905be4c083e506f20ffc20183f51316175417e82da82bb05740b780768ff725fc3a1807702de11023f8c301014a0b523f7c301014a0b62129c44104a61fa23f5c2ad05a102de3f280b701f22c9c01740cf8fca03540678b11164a00ba158c97b0782091413f41ff8fca0ac40ff47e595ca02b457347e397be2fcc3a847e182ae05a403b465b8cb625da3efc3cd19851f764be882906c3133424e40cd87ee0c5c1b089d507dd032e06680cb0fd11f6e3b0876502ed0fae4f883ea8fb3195432b81768faf25f424e8a310a710ac615880d10e362c42366c97f12ea172447d86cc8fab23ec42388dc8a9b0ff4515854c8fa705440a983328057053c0a68332804b0094015825c81cf039c07987528bab0b842ea479184ea302460f47818d7e060227ec4fd0f010afe08b8342853f015c4bd40458572011415f427583d209d2110c1e909422fe41108c0d0bb2308c2ee829f084a0f342f08cc30ebe33642fa8ced0f2212d2111c1e904451f460f4829e8baf07a42eb47cf83d20882134c1e904d11f362c6837d0a5e02fc1da47c99afa25fc1828d8504f617ec6b884b51ada11b46ca40558162015429547c592da20a4233853087cf260448d87af07cd1f0e428859e8d47303427384f70d451b0e36189728f832ea43228baa8ea3302c5e984ce8b6f19fc3a88510852f36446c9846d1ada16da059cccb199a02cc14b43c38b2a15c402e83c304fd1efe1a1811b823625ca3dec099013a192a268c4d112f91eee00281808f731b2c2d381f48f6f0c3c2f484dd06ad1ed6034834a89a31344197468b92fa1fd4345431583620bc2144c4d7062908164bd8289135208123d4c97b078e016c13f47a78b8e14a21b6c97f078e0db23d2c95512ed12264b6848913fa18520d9c577036517ce2ba857b086107a661681e9185506f62f981bd0f46)))) (q (q (ReplayFast.packedGroup 6 0xe441cc804907320e541c8839704f225c40068973099a1eb43ec807110521d94077407193020e5c00682ad072a196c1f28339067e25cc3d687d90a12133437083fb0f560e641cd804300e20e64021839507220e5c13c897107361c143cf884111b2032a038c30103b605bc3f582f703da147c29880fb0de209b4138853701b6148c0e38142809300e41be804910521b3403883b5015a0c043f540718602137a024c11b07320e441cb83bf0736133437080431066076c17b85d50a6220142f7816500e2058201cc1c30f7d0036219897b009220a446d800d13020e541c8839907360e5c3cf82790e0a0efc4b8897f12e61b8426680ef00fa0a8432187bf04fa00e437080a312e100e61808039014a0ccc0d581a3022e14b41dd834300fe0d1c09a88d904ee0fec1fa813d03f6040c07580df06ee153213ec391072a25cc26686e110520a8432187bf05520e641cb827912e20e6c382897f0f3e09f426686e11052140c30a865311b204f4325427d84fa0fec33c8343022e0ccc291818d00ae14ac235817884fb0a844b984cd0dc220a4087837d05ea0ed4284850708921a6203ec00d11b601244148399072a0e441cb827912e225cc26680ef077e26041cd80cd0c8601f41c189730dc226044ea81a3034a0fbc05183fb07ea1404180846305a600e405280eb02ea038413e853687070e5c4c080cd12e613343708395073220a41bc83fb0a02118c1c1830112b2137a1c1c4cd0dc220a42988383015a03c2219c973099a10cc4bd444f92e61334219444d916a13f2219c97512e61934370839507220e641cd839704f21c144b8897f0df224fc279865d0eda236439b433f93020fbc4ea837882f314c40bc83bb0892171429442d38a620e0c05682d083c7140c245853a81e30c0416840ef8dc219543ec83bb0e5e116c30c853b0a620174048c0ef06020294070404981e20e64021800d13020e541c8839b072e25ec13c870512fe25cc0488a2b0e86078c006897b12e61b841cc839507220e5c13c83bf13020aa4021839b0f3e196c32a87d9077606344208333022e0c04226804900fe0b4c18084cd0dc2175417b851f0a6203ec24b86f085a7256416a41e383c625c41c883990f3e1bfc41a88d906d1078e4138333034626041cd897b104e0ccc0d583bb022e0c044b984cd0dc20efc154839900860e541c88397089a1efc4ac804905aa0bdc1a183b509d50246006897b01e2236c4c0839b067e00344bd8973099a1b841df8399072a0e441cb827913020aa4150804307361e7c32d86550fb20eec0c68333022e14b409a81e3060202444ac834300920b5417b853108a60fec197897b0f3e00341cc839507220e5c13c89730fb20e6c32d8981031a0ccc08b852d026a078c180865507761334370870512fe25c41df82a90542010c04b809b1036211c4ac807f00920b5417b878b0baa147c169844e867f0cfc0d1882706650cfe4bd8973099a1b841df898105520a841cc8043072a0e441cd839701221efc4ac843312e613343708399072a0e441cb827912e20e6c382897f13021e7c281863f11b2205441a87fb0fea0ce417d882f0f1605a422e833e88670124180882705aa0ccc17b81ab022e0eec1a1851f0a620fec2194501821e0cba275c3fb06f9125e13880e0889b0e641ca8391072e0e6c382897f0f3e211c3c94433818a0f2617a872c867f11342a6409187320e541c8839707361c144bf879f108e0242169c7f3000e10ca0f1c9710dfe120c23241db85a626ec16d416d85ee05b2078c9730dc20e641ca897b0f4225fc4c0839b01e208743a181db001a1e844bd897307320e541c8839704f225fc4c080cd00860e6c3cf865b0fb22104422884706020de41fd897112fe1e7c3b7833f03c6218c2a68959026a210c16841db83b6068c0d2882702e9076e006897b12e613341cc839507220e5c13c8981019a010c1cd879f06f20fec087837d106a078c436884481e30e5c4bd88330f4225cc2668399072a2604066804309d6003446d87a112f625cc2668399072a0e441cb827912fe260406680430f3e196c32a87d904a60de41dd894107f603c4423895903b625c437f84830a02110424b8453061d076e180873a81e30e541cb865b06f20fec00687a112fe094c4a0897b12e619541dd8657099a0e641c8827912e22604066804307361e7c07880cb1036256441281db0602129416d87c712fe1b841e4826d0de205dc22487d90e52153a275c4eb13aa0fbc4ac83fb06fa1634180883a89d725cc2668395072e0de41fd858d06fa23641ca839706f20fec4bf8253128225cc1cc839112f609e44b88981019a010c1cd879f12b213ac36a83b5094a0bdc40c484592f60c041ca839706f20fec41984cd130203341cc89590e75210e296852283c713340f1484192e21bfc2418497106920ee16d82f710730bd41da4833815a142c180833a903309b4130473b82de0b6c00382f70f16147c298844f0fe61fe4062843381f61cec21985848f8f0bdc29847a1877a25ea09ec97f0b7e04f42a647938086260415084cd0dc209e44b8897f124e1dbc4138333022e14b409a854d10c6078e0f188248edf25fc2df88a50a991a6618082a10dc202b41dd81ab0b8a0ccc294803900ae19e429580e1085a11ac2bf852e853f17543b740918086260415089730dc209e449388270666) (q (ReplayFast.packedGroup 6 0xeb42578ca10d4e13e4176816515f633f415981a71a1e1ddc1628068852f25cc1ef82f9052d0b2624b86e6852f25bc4b984cd0de2249c20f89750e3a0abc3ba426f85ee20a4407865c84db25544bb41a9819214ba081c9730dda197c0818180806b00d44aa8976834f0b2c27882ce80d335f46b982971b0601a20b9c46102db159c215411f8e821afa08ec3d30d7504264b788e90ee102d628b89710302120428a4035801a25bc01a86e512ed01a66cb816c809b0d2c1a383fb103d00d61c88973016a18944c0800d12de0e6401a82f70eea107c1cc839112de1dd41ca839711960eac21c81da806b00344b78391072a25cc26680b50cb6260413689750de2042401a83d906860d2c08d804d00d2047408f81a9034d0426136897502e625c44b984cd0c4a00344b78399072e04241de897a821325fc0df810908b214c4339897a84db00344b7817312e20e441ca8973099a02d432d80390c4a26041cc839b072e27540d188cb044a0ad4187897b04da0ab415082a90666140429180570cf21d72136c973099a0fbc0ed83fb055e1e2c39d837c82e70f044bd40b5801a25bc397872912fe0e441cc8397016a17240b982f71052208c416826112f60f04137826d0cba1e6c1e18627059225444bb42c9814a25b44bb89730c9a1334370850d0de61ada0b9c00d12de25cc394872f016a25fc0df810908b206341ca8625072e133437882c70a0a24fc4c0839107320e6c29882c9055a0ccc0b984a7023611cc1c083ab0ade1edc46688c706120bb42d4873705aa1b0430486050ed905ce4b984cd0f3e1d2c2bd811b02e614b2164c3950c4a0e5c006896f12e6133405a86f1058e1ca4397850513020e441cc837907f6137c4bd410992fe24fc17c865102ee112424b40b5801a25bc39785190e5225cc3128dc717020e541c88399072e25d408482f710521dd412c8261083e35b41638cf3016907ce1878356816b20a46508beb12ea13c46848d7d03fa06f42e6816117a62f8425089731a5a25ec65b83c109f209bc5ca865d173e02d45d98afb01de07fc1f584b10bae0b042ec87e30bba30941e987d10bc20f343af8cc319b201f46808d131a4a1df439f8d850bf607cc5ff8c0103be0b220f9c1ff09620b04267897b09f232dc6508d2d0b1209d4353816519fa343c690875509d20b3c2d881f30b5a088c60a85aa85931ae41784109801a1cbc3948973099a26041ca8391072e1e7c08483c112f5042616682ad05420424282857b07f60bec253834b0672046c0348473061e14f44bd896f070211cc4bf839507220e6416483ab0a62231c20887e10b9d0b36006872f0e5225cc266862513020e541c88399072e1e7c1bc83fb058e1cd426f897a85931dd402382cd05920bb412e851305e209c40d780f303020384220c743088115ee4b78535065e1fcc3fb8461056a14ec47188ed0af6177c4c6870112ed14164b9839507221e7c1128735118e0fec389834a89bf25bc266850508c20ad429888ef09be09bc269450592de1334197873b0702141239dc7b10f5a133434f85310602137a39ac96f12e608942d088c7027a126a397c971078225ea394c3bd12f518864b786210b4215ba38ec96f099a23a43b8871f083e0c3c3c587748cc7122c21546198ff21c72271c66309c51416156850505da14c422c804706020be412e87eb035609b430c471392fe16fc45b854c821325fc4b788e90e3e04222d1c0b1066504264238485061e25fc4b788a50b46153408481f48e1f25644bb46f192e6249c2d3874a8c4b25644bb42b592de18942308490855f0abc15a833e8dab22d42a846c184b21dd405a80e88d7717843af4643972a190c4b840c5818a0d4217ec2fd05c20b5209cc92702711a9e65b897b194213e435d45c38b861f0a34cc81d0a61138e27184c28c870e0c32140f18a1603c232ec2f7103a0b5203fc4cd00fd194e35c817e8c870b0438182a2824732dc4bd8cab197e1c3a089c123022518fe34584d08c6f1cac23d462f8c5e18dc0c046198a6e148a30acbff1811177e05f80c90b31173e0d781808b5f10ac40285138fde1da41a84505901e0b6a27ec0bf0a5d13ee45688b3131901264bf804902ed13ce418897e89d728bc24e400d801a25da012cb250e9e00940bf44e99ae60a5c360816d88d20f5c289816f02da1a9a14bc97f1afa360c14b44b78a2605b21ffc98107e60ffc2c944b587e60fd44c544a787f6249c1a144978e8a1cda006c955001911ae282880288bb20443e442a38a0a1f943ac422185462044110427b902209ea227c5050fca1c4a222c81109f510ce40884b483e70a8c2d741e98a0a1f940f481f2884b1f9428284a6881f0a8c2ef43d385461092007c7e5001d0ace15187e50a0a07a415943a38fca1414274437f8fca14141bf42cb854614143f281e905950e0e3f284b685a71f94282873485371f94282829a805f1f9401740d18fca0342160c505088909f628287e50581071e28285ce801714140058bcf17cd05be40883d282db20442074165854633aa0b0c505179503be2828bc880fb0a8c676400d80fa0032075c0eb02da0982075c82908d614c203fc8290c8501f61ca839907360e5c1d1897a80e31b8428f882b08550036006844f12f5012622485c70a9d00364bd8981072e0e5400682ad067e25cc26686e107e60fec06687ab145e) (ReplayFast.packedGroup 6 0x16464bb864d0df209da2bdc57b0c2910862108a0d0b2118b63a483c28c5718ac316898c88b725b4414845b03cd1dd626584dd09fd1dc637080a28edb0344258476999b2099a3b2c2a105ca076a3aec33305091d66493863e827325cc32a81388ea33454692419d975206745d5474b9b0a34543c7430b834a0c2a3a3c7f90fd9180e4ba85230262073a185c97503e20c2a2bdcbeb12ea15ec301875089a3026c04a84d089c7141c27144e189c22ea2317cba90c5e2eaa3a0c3010e7b0ccc19d46d785521b5a338c181061e13fa2ebc97d0ce220e21e8c81d07a10de642b865506f10b0e2eb82c28bb31f3c161440f8bae1762153c7cf0bb105be0b782a680fb01f4207426780fa34020b0c26702c106f60de81608d6f30943e840ef976a03ba081c2f5020516be2d7896c876b19c41da42c7858e2602078c0ad01e117362e6897682e705cc4b646618a161eba2e5c09f0f7915ae043856a810302042e5464f802219821b1c31f06c50e0642583808b87193c2e1407f80fe25f233ac7ef12d915362a6897e8367208c0d942578236095a117c05d045d08b602e822c844719d411142e988921ada0bcc97f127e05e216bc05706650ade15082e905ad01ee3c381a505421e1c16b808b056e01ea256c96d0a5e1ef425644fb89f6363a39dc96d1052079c22d87d88e6f33cc11043898e2208fe11f8388827304e44b9449f92fe15342aa8941093d1cd60a4814702e90b4e1698222849708d4176824b13da1fc21c4c149104103ae075896c870f0e241c3817e87230e446c6472f915a363a394c0f3106d1c7660a83c28e230aac388403f839600fc0e943d185de0f4432e471186661d8c1b140eb81d60972385cc0910250b6615082d888df36346c788b31b1e10c42f988ad08dd181630287e28de31d5469086e79a12343a2a8c30f063615440c044258e4a14f213ac42504e9079e0f3896c8b9b19342e646c189261c2a0bcc36902f11aee26d84fe8d1b24fc333830f0d190e562fa83948d7308743ca46b78fb609bc0bb46a78ec60cfa343c7f90a790b0616084be88bb343c692845c8ceb2f4c169448385421742232c48308c9197e4bf893f0e8a215439b45518e861cc42a8465380fa1a1c3be46518f1a03ba312c4bb09bd059666b81648c13208c28f44458e7e1112302c5b118110b6617282d88c070b0400287fd03350eae59380f9164903ee59280fb075517ee1fd83f70791173637082768987130c0bb45c792aa26022ddc6b712e516c627b8bea895336346c78431071e0e3425445ab97fe30040efc1df0ca50d8e0a383628b3f07c406c4597807a09722bdcbeb18121d442bd83ac8b13088c2d581e197fe30041d681e103be13b2274cbff180207840ef82f0860b0c146c2423180ba08c226ac4d50e790b1e3b182c68703193c1c04341868e27c41a0446b95f62e0c27482c1000a11aa252c763094915ee35282c0818b03142984377916e0dda29acb8312de25c45cb86ad098914b60d8817e8a57308c3e84505976603ba274cafb12da2e0c4b782c105461a5c25744e189de2eaa26fccd502c912ce60484b2898b12c416044b3997e307c13a8ca887230e446c7445d8efa348422e449799b2178403e875f1a020fbe2fa8d1307dd033e57d80ce89030b045ef447781ea262a22fc86710ca11ea22ec75508b910e616084ce885f32ac65f441199aa059467e4123824605921fccba91756066c0d7862e87df1d1c21943d9800a12ba1e1cc1f04e90ece1608bdf17e50eae07e898a853f08d414f439b8d4e05921ccc261134a097a1cbc5f50e7e0e5633a843284770c7c3b1823b10410e461c6838f02fd0e062e3859e86f3165c2dd852886c7068c301434b87f211da167c5a107d90b362e2876a85972494490898c85930ccc16842c582ee138426242b38b4a21ba137c7270d8909b622f842882af05a40ab83fc82f325fc49f89710eda1cda061c7f90e4501a6398886e806b0b54213878a800f001c1de897a801b1c940b54007872e00d4136898112ee141c2848973099a00344b7842f072a25fc003865b00d20ab43d682f90dce166c4ba817906f901a601a800d12de25cc4bb85070a12030c0348971078225ea061c26d1302001c4ba81a3018625ea0bcc3fb067d03364c082a10199030e006896f006a02b41cb839b04da26042178973099a001c32d829707220e5401c89770a0e14244bf84490732142c3cf83c101e209bc180897107b20ccc16a813d0686015c295811b008e030c239842902f210ec46687450f010a5e4b989270965001e0038971078225ea0f2cbff0d723002003c03512ee141c284897f089225cc006896f00d2001c3d682f90fb2069e2e2836280d325fc224864d127e0b22003c00d170207f40de85cd02c22f4c5f084a112de00d44bb8503162203440f280ef17ba139c2eb8c1518461f441618397072a0e641c8826d015a0e6c4c0842f0a12142c4bf829712ea0ffc5f582c719e625cc26685051ada146428384491afa13c46848d2d1b8e1e7c4bd8cb707820ecc1df826f06022e5416a84b105821f8c60f82750832330c2ed871107a601f42f08d010ebe344c692877d0e7e36142fd806908c211cc15a811b094e14d42ea82ed0fe61fdc003852f0cfa1c042ef4069996e25ec679896f0a3213c42668b81061e0cbc29e82fb094e0ce408d87e10726))) (q (ReplayFast.packedGroup 6 0x25d409581cf00de07aa1f0c29b07c1078e04b81e28b2f165c4bb4629813e1f222b4c56912d910b6216896e8c1f1dc44bb4279846e09e22c5c68712f9134604e84d084df1eb413742338b1625d2103c233040d07be0fd81ee848f091c3074241864a0902271c7b109c5181620d823d0ec9007600e801903350086010801f033515a62b486dc888b35b422240778e8601da2dbc0410b6d0f2606283c887cb0e9401443398cb60ce448883e48b6f0a4c12d44558c861152019c301006516be18b83a68b3f0c641d345338a661b04116454592de23bc2a2459b8c8a12422b5c14b12dd15664b786ed083d15162cd86d88a6f0c0402d819e8a371f0c4bb450f939a05ea140c97b078e016c14087a889f725bc372871e840f086c10344f38ca625da262c97f0bfa08641b6447f9b2a361439f877d0dce349a238c42b061a14fc041820b057111565ca897112de2e0428c84c488831ffc403898c886b25fc2028738885b1bb4310426d92fe09b40bf437b82fe08341bd43e185e60f0a075c4d301d50dae1d48019003611fa022c04500f10d1e37a870105390cd62e2868884ff25ec3cf820104fe0a064f18280862b2f741f58bf90d450c2609a85c90395064e314819312e100ce0ba852300ae067a018c03100660b42179c1ff042e2e7c2828bdf04fa18144b942a58cae0a92174c1ab0775078e04c846303c509d61bf827485a72fac16942c589f63632158c08b0b3d082e179870883372ea45d5819b12de14644b8820b0efd07be046855901b103b617280ec809f0dcc334804f03de03d406e40518032006c00e8050855f185c1d4839e84db0dcc10c836a84d71f04254426388ce12420ecc2f703b506e617c82e883231ed41a141838b4206e20b3c3330f9d058e1e985e082bf0864146828a82a3061c0c240c38c7a1f040c0407588060c1c004405990921d0201dc03b12aa260201dc95912aa0c5c01d83c10ca609143e9839f0749011e49f86188077232c46c83c1048a00ec02c80ff0ca60c0416880ad032225b40ed82f700b601d41d380c3008e25b4372897f127e234c279854f0b8205442e68972808f25d419f82af03e20fec4b9863b0946147c266804708c21ca41d2825d062a0cba0a8c13503f61a740c187e9061e118428d40ff843e1e5a061c96d0dca194c3d687b101fe25b446980c308b2079c4b940c392fe24fc3d887ad0186012207fc975067e0fec4b984a30d3e133422c87d906f9030e10f82b080b3194c0c8896d048a0c0416880af015a01d412087cf00b21e04097897508a217344b9403b92aa0c5c01d4071861e11040c0403b848a194c13c8471078201d401d896d0dca140c1d288db11b2234c465839f0fa625cc31d84cd058a01c44ba80cd02be16c44bf80ff02a225b426686e50a0605cc38b845903b2046c2d080c3086a15141a3830f02c61d0c0b386d482a3054408f8745020e122a0a8c9730fb2054c1be81050ed503fe136856b0a1e1af2061c96d0a061b941f0866280770914329827908e20f0403a82ed007625cc36f83a511b62364465839f02a21f4c19a8707015602b418480010482087429b82c512fe09ac4ba826104c603342d880c301fe011c21483e10236166c1a3815308aa10b40c0830f144e1e0c36a44e58b421e32238c9730dbe091432983a7055a0f0403a87ad08e2194c156819088e325b428184cd074a236c465839f0b5e0b144ba85b102be25fc272879b0fb20ce42388459086a0f8433187430a8a1e52272c973099a09dc1be85430b3611c417c426d92e6133436f82970ee61f620afc64f0eee016207fc9730dbe1ccc13689270b4e19543b580ff10de19fc18d86eb0b6e25fc405832302be25d427287948fbb133414b478f8e2e05da331c96d0dca198a1a5c52b06951dfe0c9817e80eb01d44aa89808e43014c141426d8dbe169c136815280eb091403a41d783ae0a3a03ac317083601d235ec21f06d91a064bf8d7f07b61af221ec53d0d0210f203ac3c113ba0e7c3e980748c2719543bf42c58c9a1bec309415385f20b1202cc15300b119ce4ba81f10fb9093e386850482fb118421580c90e4101d618083c10f2e05f403a824d049e1e3c0a8839e832309143394145832205123eec975080a04cc0e547db97ba1f4638a83c284f30ea413c437592fe04a41ba81ea8e5f1cbc6c647cf8602205a02cc15102e900ee02c803a8f0f2f4c5ee878712e5194e20e895513010e1e60486b681f72c9c59280f90e9e0e1c07d43fd8aaa28741fe434b879a1cfc661865284630d2c11847c9812e16940dc47c7818e10aa2b3c96d08c6159c29f445b92da142422d47c38a0617323d7c1ff0f5d1efe51787dc8f7b336403e47b78d3613dc4b947af897214123d0c83512d9010e003804312d91d2617681da8b2f0eec2e642398472165a36bcbdd0e9119c626486708c6b0c3c31a829c8483090436b479b8cb619641f245bd8b7a25ca2d8c3fb12360cfa210c9750df2193421040fb81f62c9a13ac8130b6209d2061c4cb01850b7e69082de8dbb1b741a842dd814a0b72232c9710dfe11923c9c4191985194e66c86528b7b1334370810e884325d42de86b308411e3e29182dc8d0f1324343478d8c9a199c1f64787897e18123c0c1a306991dde0d2834c8e831cac3624043847a010a0dcc64d0cce1a3a0b7c16f0371185629188270e81) (q (ReplayFast.packedGroup 6 0x1123b5c20b05ca11ea3b0ccab09751d7626784390e9e13820afc3c700b60c040af40b389f225ea03ec0b312f5009e013807c8c7303bc31c8b828e9b3494689874784ce009e65b8cbe8047009c011817a8ca30a34106825c891325b4281848888af05743f0853c8733046c2d383f71011005e4bd8017002a1a8432841ff841a0e62077c1ff0a0a03bc3d1846a86f7115c1bd4215842a25c23a0cbd312e61e441e184f717d610e2399c40d080a1552265c8a506360c3c26586bc80d3060418d8068805b25ec4b8853700591b0e282870d01a1136e26d87468d7b25f449385388ce725d430686728c6b1fdc3158634890f068c24346b784160cba255c3bb0dca12aa1a4c5ff07d50d161a489dd06891ace24087d081a3034428280ef0f461db2351c07f12f9176e4b78b810a321eba03fc733124e1efc03f451b9622146c57e41c7838e176a2ecc4bf0bfe128431985d88cff12fc2ff84a107d617620aac15512e112c633f897e801f190c007426799b6099a03eccdb00f9106620c84b08d2b106466243cd879a12c2346cc0b0d6d0f0e60583c282c305845f1400b82c2002a0dec1bd17c117fe0de8be2897f06f4005444f889e12fa267c44f099d12e62278bde83ff07fc25c421783fe085a068c0d1097109d604d85fe83d707ac13a46778d661a3219ac6770669064612681908b87170c4bb439f846e0e7a1e4c3c912e510fe21f897685e7024c179417d82fa25b2341c7dd12e5080647d820085bb08d416e453f92b225da26ec53f12d904460a3811085131ec414442ed89ba0bb20e6c761039901663d680588cdb025c36145ff8d9616842ff45db8942176a2ecc52b0bb1176e2ed85d88c87034410b463392ea2fa427b863283cb079400e87c10d4515ae4bb851b8df6146a1bfc03b0ad50446097811085a70dfc16944459ada178c3af8683088916b618085ac89fb02f427e420184021e7c4b8817b139a1af216cc23505b106461788251032114a602b80e087970e9c321404592fa08441508044860f07e418383ca82ab046c3d3852912ea04d40f8815485a71edc16945ad80b60ac2276c74f075613b425741438c2e050a0ccc971033216b2287c971078e04cc33681f100b6143a2d6c97103e21a52221c7ad088513fe24e87d704160b6a176c4cb0d6a1fe427f40e992da119c074416582ca32dc2d642dd85da0b7239ec307078b0f14004466d92e2016c1e3866c86db25fc10d836c8e731f644bb47218cb6183c4b946c3813e1b0a377c96f11d207d210ac50f04291a6665b897b0bba13e2243c975080a121a338c2ed046a1fc2328c97b06021bba31cc971172a146438245db862a14aa2b1c96d0a16158a29ac2130085115622a84ce844f18ac11344418882346a258c5db196e330a164c4e30371070618080a5059106ee0dd81c101b1029e053897a88d707fc25842a38e4214f2053c0a712b225da053c24b17a625cc60a83c312ee2e0c4b7865b12da2bec37081ff0ca218e43388bdd0a6a1a643078b11054611ac5938b250e9e0eac258857f0d462e54384805b03e21be4053830101b11b6609986d88c531b8426689270c511c8610984a68e3f08fc39e42c98d42091c16445c38df2170c2cb471d92fa1c5615084068cdb25c4099866c892f0f342ee8cc307a6125a384cbeb17a630543ed457b8af60f0a383c7070e3914b63a783ab0a5a12ba383c60d0ce11c165cf85048d3307040d68beb17fe1c5231cc787182a0f0a2b1c69912d9154e4bf8553146a158a319cbf71819098e47782628bcf2ea45d586330c722632035c7c100d511c623384708a77133429d45678bce159a29fc6e10a7d1bbe4bd821b0f511b6636c89708d131a244b746eb92aa2602293c1810cce137435745258a4e149424246e792e2016c36ec971025e1b661e382148daf25c42df84648d771d744c046878d7625fa23ec97b05e20f1c390847c8993132434343cb87960022360c5a70bfd09d65e982748d7b1e7c37744418882347235dc8fb0edd1a8e40084ed075914fe263867487831d3c31e83d903350e7e1d283c1073d0a6e2eb829a89a7097440284d30a7d1a761d28007073d1a2623384288d0f15943fc86ba834f195442b81a68c27184c4b9467f92ea04cc23a4679888e175c12d41258642198a086c10d024a1a3a277cbab17522ffc60081e50d8e13ba0aac17b02aa08522e7c1e50b9d19a6206893704a5173e27b83ad12ea000c400817e84df199c1878775030100b6016897a839b2154137406792f625c40fc806680970e9447d8668806f00dc02581cc80d718f42e7819a80cf25c41e5805b060e0a0c178806b00ce05ea1fec3fd12fd19c64b98bd30dad19a61d888dc850b196c32c82848cc70ea411b8704863308f4157414382ea0c640a1464992fe1014188874c88fb11f40bf447f92e223ec28b4279807609e44b7443399fa34542f2875f0bea11fc21946458be60b12321c03b12dd0f264be896d0a16207437084cd0792147a0c2c1f100b60612076c23d01d9175e186880488ab07fc22a444f889e0a8c4b7440d881a25044bf42598f16084c12c451388ce1b9429d41fd813a025404d867082c305845d481bd03fa2e0c5c089d11755063e4b8896f031e1922115c80504550cd633c85d684eb09d44b942f3810a0cd20bec17d12dd0a6e289896c83d70a6c179412b92fe) (ReplayFast.packedGroup 6 0x2e7c361816109421b8402e896f17021db4012895512b2371c6968671046a2bec3b28cf3182a0a9c2ee83d30bc21d7c1af84e70a561f7c3b48d131a4a1df439f827b1ae21d546908d0f19fa0e6c316806712f60c0414083530205019e6be8067017e0d2a012c611172e16ec5c0876d12de018c27b897b09f232dc2788d6d008a36746508d090c862e7c3618161001625fc6bf83db004a2564696867105422bec6798c1512aa371c1ce402592f625fc1e383db1afe18445cb85bb17021db44b7806309ee13e465b84f1099a35b40228d9d194234243218b9f0d860584005805d12aa371c4ac8d2d0ce208d41808afb0eca076c1418c1519e60944126822109ea0092081c6930b1a0fb41fd811b0689018e4bd84f9196e009c2788d6d008a36746508d090c222e5c00585bb0c862e7c3618161094207ec02e897517d60d2420785dd00c6051c0a4848f182a14fc4bf852b1a5a25543ef82350666371c3de85e10ebe0f2c19f831d02cd018e65b897b09f218445cb800b0b76190c5cf86c302c212846508349081e17745f584f11ada01146ce8d0912de2e043b68103062225fc6be89551b8e018c3878d2d054233cc1e98c150bc214ac3af87df07821da45f98d130902349400e87c10efa12a41cb406382060c74013806312f61c3c11a87ce820718445cb85bb17021db44b78cb712f613e40058643173e1b0c0b084a119420d2420785dd09e235b40228d9d1a1225546e381030e1e34b41508cf307a630542f0852b0ebe1f7c3b48d131a4a1df439f827b1ae21d546908d0f19fa099c1cd410392ea25ec26686e10b620cfc1fb823b046a040a135c01d04d5099e5f5872f12e908ee26686e10a161eac40e80bd0a01040e3b286130e92076c17b84ab05f2040c17a87cc80d732a43a3402780d625ec27c8cb70476009c27884cd1ada01146ce8ca11a1218445cb800b0b76190c5cf86c302c21284370805d086625546e389591a5a19c411f830105421c441338cf30c6635f420785dd00ce0f4c05f85e10ebe0d2a219c97b0c2207ec02e897f0dba256400b861480d725ec11d86fb0c220b740358230869725546e386fd09e235b4684894f05fa30541a5839485bb1334370823505ba03c42b1823d83b214c211dc02712ea08f411d897a847b017430885bb172e190c5cf86c31a1201146ce84f1004e25d45f5895512b234b460a83490a56002c0b084a11942103c1e6823d1b8e35b40fd897b196e13e436c87df0f7a17843af83cb067e08fc38843cb87ee2f4c33283c19afa33cc6b68d090fbe1da46898d2508ba1df426f873f197e0e546548d8d1b1e1e441c688b50b9d08f60fd897f0db225ea11dc31d06c6157411d85230b59009e4b78027063a0c7c4ac86d30a4625ec11a83010ce2059c32e8055100a128a013c611172e16ec5c0876d12de13c42668d6d008a36746508d090c862e7c361816100161b8401384f70dfa25ec65b84f900d625644aa894f0da634b43388dc7017e305415082a905562bec679823d12fe35f417e839d84420d7e24083c109710bf62da846f05d908f637d897b060208d40fd84510dd204a411e426792f611441af8280847b00cc23e406b92f613e465b86fd09ee13c42668d6d008a36746508d090c222e5c2dd8643173e1b0c0b0800b0dc225644aa894f0da634b4338806b1b8e305411a80bf12fe35f43b281db19e60bdc5e9875317ba11bc110406b846a1ba410387ce804f18445cb85bb17021db44b784f11ada01146ce8ca11a12002c3218b9f0d86058425081fb00ba25d45f58349081e256469689551b8e305429583cd004e25ec65b84f90db21f7c3de8d7d0bc21d7c11e833f054233cc3b48d131a4a11743be839b0e7e0e546c68d8f071a22d42e7806b0d6508f64bd84f91a120fdc5e98cf317ba1da45f98d130f4e0e6c22e40279b8e25fc36c8405196a2f4c3ef8bdd17e61e9c6548027197e1114133871519e5019e4bd823509f232dc6968d6d194207ec05685030cc214dc60a8cf305fa0c0429583d301ba0b543ef85e105d61da43af8d131a4a1df439f83951b1a363c1c2839100ce0e2c23b40458836256411e87b5008a0e740a58432873b1d944be40458f6a0e7411e8045079625ea219c43312dd1ed61cf897a808b0c5c1d2823d008911c624084708f1b1a0c4be44bb897605923acc75912f902fe05f878c8b7715745884373904616ea027c37301ee013a247c133078e085223cc22b04ae123c23c479d8f3a238447a88a903691e8e49388470b4e23a434786b500d108c6050823083d71e8c0f547478d2a1d1a397cbd30cca1e9a29dc8290a75159e6c68d8f0e5e16d445985668f5f2f4c21c47a78e821e8e0f2879088671b84266829687b333d4219402581a2120425c802107b200923a6cca90efa1a543a647978ece25fa05ec0bf017a14ea2c7c58f09b908c605e82308f2b0c7c15f478d817a0c32118c23104550d661ac835f04291e1e4aa8dc68f071d8c2d847818dfa1bcc165477f875607823bbc31b10dd12ae0428087095517ce0c0830f084911764be8cf309e233f422e40cd883603322bec5f30b6a15f416247758ed213e2238cbf30e81062e14a825a80db1b9423840538316014c036453b8dc214ea0e4c7eb006907160e281c901b10e7e18b839e846714bc07182328ee325b42c784c70a5d01164be83f705ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3424679821701de0d24295867f079a0f4c2f0875f17d635f44bf80bb078212a45f983ab097100b605582ad05520aac4bd804512fa13344ac800b0dc2092c05f80cd12fe25d44be8927108e25ec37080bd12de09dc47485a70caa00b43c740cd92f625641258afb042e1b84022897d099a02fc68484f9196e25fc4aa8dc709e225d46798d2d194235f46b680bd12de2e0401d8d9d019a03bc2af855706ae1fe42188106819b25ec4ba80bd12de00ec6ce8b811ada092c57d821709f208d465b897f12aa371c27886e1099a34b46508d7d162230540688951129e033405d412386fe0e7a016c72b0059041e60a80ba819b12a42da846f052619e205ec3630e6a1852055c0ab12e902ee1a4867f0a56125a055c97b046a25fc022897d0dc2002c266895900ba092c0f881db047a0c0405f82f701420cec13b8351089202bc05886550fb2151c394878305f21d1419781b105e20a0c3cf8106814f0d8c1588174808b02ac05380ad12b201144bd40ab8f4a2602053c0a712aa2602054c65b04ed029e370800b077225644bd82350ec9029614b80a6810712040f2407f848a106c2d7402797e6009a036c12705e100c629185ad02e9002e368800a805b132c437402592fa20a410987bf0db5002e4aa898112f6009430881fb00ba194c369800b12fe00b42a186fb12ea123c202896f08ce14ec38e402d801625fc4ac86d30ca625544c080250c2207ec02e8017025e25ec0fd896f0462029405780b10a4618ec373897d00c20b1a005cc1512b234b4369894f12a2194c4aa8dc7130232dc4bd80251a1216ec3088b970c862e7c36181fb00ba002c37b85430df6156c4ba8beb069219fc2958699005a1ab4247803100161bec4ba897b004a255432989590da6150c0168981054201b412382b701520522036c05d03f6184400586fb12ea25ec6848025196e2554329895912a2253c36986f70a8630542dd8643172e2e7c36183490a5619fc34c802d0d5a2fac38d8d2d0dc22bec26e8675070613342408cf517e60f4c3a087930eea344c03686e10cea1334041898105420fdc19f833105720b92036c5e50e362e5c57d83830d5a190c5cf86c309022fcc3a08981054225ec2478d7d1b8e35b406683f70ace1d7c6ce833f01760f64194877d024634941118441170616741f8877a806325f467984cd105213c405e807f0a760f4c28985e11ada2e0c3af876d09022fcc3a087930eea344c692877d0e7e00c46ce82450b5d00c64be8d7d072a16d416281b30f0900b64c0896f08ce14ec4be82a107ee0cfc18e831f005a119c29d897d00da0842016c0ab056d002e3298955130225ec012861103f60c0400582450062052c01680af0162167a018c97b12de0e4c01d897d0731002e4bd89590602305469686d3129e254432989551b8e32dc0128d090c222e5c00585bb0c862e7c3618161094207ec02e8d9d006202940578afb042a1ab409f895912f60c04329895513020a842e8413f92fa33cc41484f1017a01fc31d851f045a35b45c1813f08de12343b68533079e120411d84e703560de429586a1061e0b0c34c8221031e0f4c6be8b250bc20f843af87930eea0fba11dc45b059108564ac80a512f60c04369865312aa2604012896f0c7625f415085d0806325644bd802512aa260432986d3060201740f781fb01ba036411880310469063e379897d1052163c31d851f0302063c2c186cd0f3a1e0205dcdc71ada1cfc1ca8d7d078e101c1ae8214806300c41d082d1084e0b543f582a912fa02ec260873508b60152118c1fb00ba25ec18080dd12de08d421382d512fa02ec31d422186b21ea20a4c98107ee1a9a02ac97d099a1b840dc81ab06f20ccc256880500a900960128955130103061ba826c808b0c0416c40258ca618440fd805d004a2564110827b004a0524110897d018225546e38629124e133427b8959008a3674370897b0ce208c43d186d3017d08c637d897b0ce22bec11a823f1a5a16ec3088b97170608c413382ab05520ccc11d87350dd108ee684897d09e233cc65b897b09f2002c3218b9f0d8605842508ca10d5a1db424084e7081e17741e985e10f660ccc34584af04fa0e1c3ef87691a2634943be82e308ba0d8c1cd8be9047509ee4bf812f0dc21e344b7412f92f60f1c11a8017047e08540978166847b1d2411e426781e208f211dc3a30e15030631484cd0dc225bc06087a2844325643b2823512f505263088b97001616ec3218b9f0d8605842508ca10692103c5f5897512b234b401280451b3a34240fd805d12f632dc27c85dd029225f467984f107a617844aa8dc7182a14ac3ef87691a2634943be82e304761ab4247845d073608843708682847705244be80250dc21a0c4b7422197061db423841e597d62fcc3d7868c829325ec4ac82350ec9040e4bf893f08121d142aa80678aa604d41004025804a25f43878765046a25ea031c7930ee9009e3c881e50e8100966b680451b3a32846848611172e16ec3218b9f0d86058400586e1099a13c4013897b196e13e403184f70df61bf401284e312f6051c0a4853f046a0ccc0b382dd0002005c0508797046100964b78b81004a1db4188897f1afa25544ac8dc71a5a19c44a786d3046a2bec05f8c150eca0d7c17e8736804b018c4bd84f9196e13c42668d6d008a36746508d090c222e5c00585bb0c86) (ReplayFast.packedGroup 6 0x10741d042d392fa184c17c878a83af32a425d8b1117d625d457d896d08d60dd4169869b03ae0e32091cbeb17e6048c4ba43b997522eac0ce8498874725bc230859a8743171c4bb4047808e25b212cc97d099a089415a832e83cb096429c4123873a14640f240c192de1bb43b9403792fe04cc02d80c1006e048a1c3c45909450bf617e828e85a70064169862485e700ac2d8427588ce23bc13a42198042086216bc9270b790a0667e8d0f0d0a0b7c179421989da094a0ddc0210c7a13b20c4c46b0501061e5888387172a2e0c4b78afb12da0e840c7838c804b0aa412085b1004903f632d860f060206940d186a10dc21be42c8850d01e20b5c0dd4065831225fc1e38b27164a1d3c07e8187043201921d0cb8316222bec5ca838705a61622183c3050bf20e842118653060d0e861af8d9480cf25fc03383fc873f015c0f7439d97d62bec5c180ef17ba2fcc4ba896f0f2215ec00d802f01321dfa169cb11003a0b4a1a8c96d098e15e41a841e595f625b40f2812e872f093c5f94395808a1ac21c8c63b17050e3634d84ef04450e2e49f85c90df2149a1c2c97d061e20a4266864b03020ab42d886cc86ff0de416442838a8a06e20f1c40506220a0c17d845b12da1b8441484cd053211ec39387d90b1a16f41be8501066a118c0f180ad077612b40d583010a521aea119c97512da131c35a823286db0c441f44357815e02c42fe4193841a064a149cca106ad05ce4b685030dca05ca0c9c38d068104a63a7813681ef106c18b833e81eb04a40c94053846a08fc0b3404181ea0e44149804100a503d66c68d8f070a0e441c580f501ed064e0c9817a81a31f7c1bf401b81a22f7457d896d17e61e441e1801b06d90d760de82b882bb2c9c59284af0b020d720adc15d0fc2056a1bbc2b50301037e07980de80ef1d3c4bf871306ee01dc25740e9994201aa02ac96d0dca25f42c5805501d10dae17b882906d5056e4bf874302b61b521c9c09b095d03de07b898a870f2e544b88afb12de2e0c23584390e060dd21bfc7bd0ed205421bdc183164d0b4e1d582d286eb2bec4b684390d2e133c3ae809d095d0db625784ce86bf0f6c3ad435d8b06112a147c2170c7105860b083ea828b0a3c0d9814486b325bc376824685cb20346ce82e486af01ac0a843558e561dda034c5a711d201a2185c30b01dd0d2e6ce842283bb07740d9433188d20c1a194cb9707050bce406875705e50c1e1588306864b0ebc1bd430b8e1a1c12183c2a502dd0bf6068870d001d0bce6ca8d7105621a040b78469054905462f086850ebe0542172c2b71b2a05bc21182a485bb1a1415d42d98bf20b441ed8d7c858f35c416342d18e7e17da163c73f1b0d0b0625f85d2857312fc25042b79b8e16e2158cdc707ad0a966e384b68207213c08142a1899625f2052c65b01490a2e3f9863484eb027c13a4231846225da141c71513010a06068835e81571b7c055415f846a057a13ec08f05e509ee28485a881cb03944b9426d895625b2131c48712e9094e127844e80c7018c4bd424f81de12e2123c26312dd03064bf83c7018102f64ba893f0179003e0078504848b0f4c2f1423b92fe0c941b642318eda146c23541f9880207e439e409180b625d40f8897f012208b64ba813306150246262897512fe08b40998405078e051c0d18090845b25fc2fe836d02e901ee03d8980842b09341454211882e100c18341838c8a15dc2be40bb99421ac2013c217173e060c1c180bb004d07963c883830756075e0c781e08383201421441b383ae0bc209bc63d0f8204da0d8c2eb08260b6a0c7cb270afe2c92072c6df012e027c272407d8ada039200dcc010cda2ffa00cc019003601f20c1c24f01dd04de3dd819a817b02f40f7813682cb135c25e82a482a31df46e38396829323a40a4414b81762fca0a4c6df0d8102ae04b809f0305024601f815080ab1c9c1dd4047846a1982016c6530122141c284804712fe00b44c0865906aa260449b83e6805b0154048897f005a011c4ba80ab12de142c056897b060205240d5871e8293024402a897f005a011c4ba8509059102ae2838509039a1d9a02ac97f00ba0244016804700aa25ea03dc71104a5015628180ad03e20c0406e8503015a142c2d683010a0e142441481b90356151403d81c10d4203c43f582a90e6a0152048c091001625d432680aa8123011c016897b12fe002c370805d039a052413b87d9014214ec2a380908293002c4bf8047005a1b840e6873b04ed04fe33487e6825f0b043a0412381120392023c653008d041e0b28cfc819b02fc0c040bd92ea24fc30d4047808e25f432c898112b225ec180848281571b8413b404792fa002c4aa898112f60a84370827701e208d2016c02d12aa2602016c6e1005a195c005850704ed00b6329802c808b2fac238402d92fe2564022802d12f608d4326897d099a002c370805d127e02ac3a287ad008e0334056850304960c0432e84fd017a023406c81f10c3617ca066c00b0b9902f649f87e90cee0c3c2e086ae815702ac056850907761d9c0d583010e3e25ba055c00b0b9900b6370804512fa1334016850312b225ec12580ad060208d432e84fd0fd62bec07884f9196e13c4588897f0f0e25d46968ca102460e246ce896f17023054055892708be1d642d3847b06f21cac3c740bb89721c3424040ab9ada)) (q (ReplayFast.packedGroup 6 0x25c2052c2d712e5019607b8980806f0c04241400f92f6003c1d08977006e0c044ac848280ab185c0924037883a0e82007c131001e25da011c7ab0fd5003e007896f004625cc57d8217170203bc2ff82b909ee06644be84f11a1232dc6798d7f12fe25b460a856b0a7e2c4469680631ada0f6c01b896d004625cc007896f0a7e25f4271897b046a0c0437684cd03320e844bf82ad0f5a1fac0788207047a148c22c86c8806f00dc4bf896d004625cc007806307b635b44b7853f1a5a305457d8217170203bc2ff819912fa13c4684897b09f232dc67983a11afe01946ce8bd301ca0c540e380550a5617740524037972a11ac0c484e70a560b0c34c83d30bc21d7c2fa8bd301ca0154085839b006d018e4b7897d0c5215640ca84610f5a04ba007c131001d005e1c3896c801f25dc1d0897b12b20c0411a8199004625cc326800f12e21be44b686e10a1a1fac4be865d15f6085c14785ff12fe05346ce8d2d09e2342427c8cb719e635fc60a80171ada0f6c5e98bdd062a071c29585dd07a605443b480630fbe18b465080fd03c5005e4be84cd029e170a007cafb042e25fc1d0819912b225ec00b805317a60d7401181470dd20c9c0d582350602016c14381f9029a3674696897312da1b84326897d099a13c468484f9196e33cc6bf8c150ad609dc2cb8b11015a1eb432e82d505d609540078ca10a56103c3ef86990f7a1da4091814f92fa249c31b414d92f608d419083bd0cc6053c015814d03b6059c10d8241049a0812032c32104f1003e10b81bd0d5a25fc1e383150c66003c2028133030a0eac0324199883a0e820cac64d12fa133437289270b4e1a3c31488e909c61e643b986e3092a05dc333830f086e1cc424e86910a42173209cc301046a014c09c81da83132bec0c4896c82730f1c02d864f04360852098c95512ed04be4be830f124e1a2c292826e825725cc266882d06e5048e6b683db02a1042e57d896d0f2208640974109804213b202ac96d0dda25f426688290a8a091c2e5805501060602068c2090481029665080d08107031c0d44023804625da039c2f9009f0eec2614023804625ea01bc063050100964b686e112fa13342c6837d0792076419a402392da00944b786e5074225fc4ba8405046a0c0404183c7026607c411d805b042201cc0118073010625d44bf83c700b60e84108823b03e208b4180823512da0c44191803703461c8429f80330a46038416a82eb009d00de4bf83a1046a0c044ba80830266101432481f1007e11f2011c17b06220edc011832303460dc429f852305aa00dc0ca85d480e710741d0402392fe0e841e3897506220c8c1b88133080a0edc32481f100b605ec108823512da073c01f84b100e60bc401181990baa091c12d408392ea0e84084864912fe02941ed89731ada2bec10b8025170203bc2ff83eb057225bc4b88519172a11ac04182c317d612045f9896d0dca13e44be84f119e635fc60a874108320f4c08587210a7e2c445e98d2d1a12255409188cb11de367414941239afe25fc1ed8cf315f62e04077896f0a32085c2ff83eb08d6020c15c82c312ea2fac2408bf30e8210641e9897d09e217843af85f507420c444b68225056a13b41118cab0e8e1a143be880d1b2a0cc43408d710eae343c67e84df097607a46508c011052119c21d8384821733cc57d8025170203bc4b789710a32085c2ff83eb172a11ac04182b9058625d45f5848117e630543a0841907a60e844bf8109014a0f6c4b98d6d12fa13c46bf810b1b3a25544ac81e31a5a3424149410b814a25fc4ba897d07420c4414c840512e60bec012896f12e20c0411a896d0dca0ef418183a512aa232c1a6859303c60ffc11282b504b20aa41fa830f05ee1974291816b086a04c4109836f07ca0a7c0f68474821300944b8896d09f602944b78301046a1b944be83a112fe25d42028973099a1a8c49381230212256420f830f021600d440285390f161a2c05780b1042606042fe825f035e04ac17841238cb60a5a052c41d0741024639586bc804b0e840488afb051e2e540b083a112fe0dd44ac8301046a34b44aa89750a1e25f42788beb19e635fc10b896d182a19fc29580a51ada25cc1ed83110dc213345e98bdd0272068c3908b11024610641e9802512fa0e844bf812505e60b6a012cd9d1a1205440358747194232ac4148025030e18343e7852308ce09d402b82ad095a038209ccafb051e25d44bf83a106ea25544ac80a512fa25cc1ed8d6d172a058460a852b042e19fc69684f909e233cc6bf81e3078232846ce8d09079a0f4c0a88769196e1f7a048c23f0121029657d828f172a058460a852b042e19fc1d0897f06ea25641808d2d12aa25d4287897d09e233cc6bf896d12e61b8426686a3124e32841e683d305b6367409c865b0e42029414b8bd300d62e0c2f181d719fa1d443be82e3060e1d5c6848d0e827325d41ba83a112fe25544ac830112e625f44b68235129e254428784050216028417b865d03b602bc05883330bfa10d419b83e882170a641ab87ea814325b4370897d099a04e4493848508f61fdc3f9872b077614c4062863f0a02169431586d10e72126c050810b0b290b6e4b6897d099a1b8411a83a112fe04941e0802b029e196c30680f105b60df42c6864f05de0cd41098a2f06c10f06092802b06990e360b98b1086eb) (q (ReplayFast.packedGroup 6 0xa3c1a4852b0cfe2e546b68beb12ea25dc4be895509e233cc696862f02e618bc57d8217051e0d242958b951ada003c47d897d09e225b42668cf312ee1b84050811702c60d143af871300ee025c0c083830efa03140228685105203a205dcc1515f6085c14783490a5619fc4b689770dc225f42668951129e09dc37a81e912f607ec0468d6d060208d427c895509e233cc6968025017634246be88c503da027c3fa86cd19420f340b1875f0bea05440b782a5030e20343be868500d62f4c13741ed92ee25b4370862f03d62bec10b828f069214ac5ca8beb12ee25f44aa84f112da133467986e10142058c3af85f502a205bc1528187101a1df4342876903da25b4593818f0e5907b61c18045030902ee60a8afb042e0a3c1a4852b0cfe2e544bb896d0dc209dc0fd808d1ada003c47d897b060208d427c8beb12ea25f44aa84f1099a33cc6968d09004a02ec4be800f12da1d0c3fa80350f1605ac05881db02d20ccc0d1849e817718bc05d817283d708941bb418580d606146508391044507a6007896d086207b416241e5860202c41cf417392de2e0431d846b194201141e6806b0482058c16e40bb92fa13c467980a102c61d7c57d8217051e0d242958977001e23ec4b684cd0dc218bc04b877d0d0a1da405d8afb051e2e544b681bb008a2e0c1c184af0b4204f434740bb996e1e4a04bc62f15f60a3c5ca897712fa2554278896d099a33cc3708199012e1d5c2578181196e343c1c180c50822011441480ba81432bec10b828f069214ac33f8419079a06ec1c88ca0804b25b44be84cd0dc2098c012858d06fa0ccc19a80b107a102064be82f912f60c0411a896d099a25dc0f2896d12fa249c17c868b12f608d44ba84cd12ee0204050872b0d7a1dac3fc81db071207aa050c96d12fa249c17c868b0fb205dc0cb828902ba07aa040c97712f632dc4b686a3194225f449382f90d16003c423846d11f60c0411a84f912aa13c42668cf3182a34b457d8217172a0a3c0b983490cfe2c4429585dd0fbe1da4122820519e625f4278897b09f225dc65b8c1515f6085c147867f0bba25b43518ca1069214ac3ef8769048a05cc5888b95124e1a2c007884708da23ec180823512aa34b437086570512020413b862f011a25444a781fb1a121a143be82e303d225f4493896d04c6028401285a307a107a66be876f0bea12bc0a8838302de011415286b1030e10440f4420582ee0004395814f0d7a1dac1e887f90c5e07ac68485b70d0a1df417182751afa1dbc2fa84af02a20e0c0b78045040909d64b681eb075e25d4058860d015e1d8c4938977001e23ec11a8955099a1b84202860307d20cf414d80eb051a077c24d81c30b4a060436885de83db208c06241e5815a07941dd417392fa003c4b883df05f2211c4b684cd0dc2254428186ff02a6253c0b9872b017e1af40f682fe82e725f449380590e56232435e82a105660c3a00ccafb03521a1400c40b395f611ac10b81a9069214ac5f5897512ee25f44aa84f119e602cc0b987c11622096e022824080331df400c421b95f6085c1a4852b0fbe25b4059818f0ed200bc34280450efa086a03dc23f00f606940aec97d047e0e243b1801d8b62009200ccd6d001e2bec4b681ff101a1d5c16c8d0f02a205bc15281871b1e12a40ae801d00320e0c12d426f95f60a3c5f5897512da19943c883c3100213b422a426b8702053c0bb42678702097e02c8176828b0b4420281511afa05120f9c5410a961b5c0f941dd86a20372087c72d021e0df418685ed08f1074e04184fd0b31049e4ba82f1024e07740e941bb972a2bec235828f12e2011434b8b9515f611ac147897117d625b42bd804502120e5a083c761020d009e5f5897515f606a44b680450376009a12dc395082108e63c4823884b3082401c421b8d62086a102c6b1040a0a9212ac00f15f635b40ff880d0eae0b646878151082205bc3b082a5044609ac0c342538e3217a2123c24712f9093e6b68cb7042e19fc2ee8ca1069214ac3ef8769048a1d7c588802f008a1ac420887510efa07fc3ab8d091a1d091e197830f0545090657d846b1a5a25b403586850efa07fc3ab8d0f08221d8411183ab031e078434d8bd3087108f62d386ee847735b457d82170bfe0ae415385dd02c61d7c18a852b1ada003c57d896d0fbe1da4342877d03fe20343ab82d91a1e0544208816f0d620a943c8818706f6094a116c77d04371044687875703fd08666878757033107fe6b6819883b316dc27481ff0b55066616382d902a205bc152818703320f6c6be86a8812f35f404b809b0d0e16d46b681d8840b061c20881e883f30c4417d41ed8c620a2a0f5c96f11d21ee20f4cd2d0de20c120a5c2fd029507961e8814e832b36440ca41bd9a1206f20f1c2a50d62061c208874a83b317d417241d78fbe1da434282bb0bea05440b782a5030e20343be82df1a5a343c4ac8411182e12ca0e3c1850ed21a143be82e3085e10446878757060a17e40a8816f054a0d7c0c341bd8bea1a140a8877d028b05bc40681870549007e00f8127028900561cb81ea8023004400a84a48353085c185828e8333365c1a541959b2e11a20c4cd950561061e6ca834a830b32ac34a41519b3a0ada0a6c7bd0bc1051e12784e682631204273412f84ce25b2091c18712e1042e326838a81ef1c8c0f240f581ea) (ReplayFast.packedGroup 6 0x73427c897712aa13c46798c151a5a2bec4b6815f0a5a093a00dcd7d0bea054400d816e807f305457d821712ea25ec00080250bb60d242958b8112de016c10881f112ee003c4be8955046a34240e68ca10e8a2154180896d099a34b4370800d009e196c034823512ea1014099831107d200fc1fa8127050d01a601680690b4201dc1c6818080ef35b44be84f119e62bec10b8033054e0d2429583cd02c61d7c28c800f11f625dc4aa896d099a1b8440d8181196e086a034c96f0d9625f4007896d0ade11cc288880503020ec447188ed01ee16fc1a3861e809f25b44bb86e101462c446b68afb042e00cc60a82a71a1225f42788cf31a5a0f3408e896d12ee1b844be84cd12a2253c13b86f503d2182c4ba8d091ada003c47d897b046a2fac4aa84f119e63054696804f12ee25b431789751a1225ec11a897d12aa13c46798c151a5a2bec0af84050a5a01ec2de82fd1702060465b821a809f35f42a785f5081a054403d816f1702006a012c36300a500864be82f912f60c0411a84f917d625d44bb895509e225b42668cf3182a34b43708afb042e1f641dd815302ee013c13b80771622065c144808d03f625c45cb815d00b606a44b78b8101b634241a4867f0c7611ac2958ca112a2009c1e6806b02c61a143be840b00d209045d48bab004218f432081370c8e13b40738255104635f4165802480d325bc4b684cd001e211c493823d02fa0434034403397a60d7200dc2a5030e20343be868500d62f4c00d401992ee003c4be895512f601dc68481cd194202046b682f909f22fac2788cf3182a34b457d821712da0a3c1a4867f0a560f340b1875f003200cc04d8095013a12bc1d680b50cd62f4c264866516221e4422a806b0d361a143b0877d0822086205ac97d0ff202740d7809b12ee003c4bd82351a120734650874510aa23ec27c896d099a305437084d10f1605ac411821302822374025829b04c21e844a88bd301c615d41468b110fd2066c04f89330cf900ce00c80811ada34b44be800f00ee07346508c1515f6085c147867f069214ac1e684f119e625dc4aa897b1a12058c3af82f909f22fac019866b17a63004332879100d61a143be81990eae343c2088cb70d6100ce6b68d2d12fa003c0e68ca1182a2bec10b828f0cfe0d2429583cd09e233cc0b1875f172a25dc47d895512da0034317803316221bfc05a8b8308d6011403586850efa06643ab8d0f082232dc358403392da003460a8bd312fa003c0e68ca112ee23ec4b684cd0dc218bc04f86d1006502860dd8240801b25f43fa800c813f35b46968afb042e0a3c33f83490a560f344be84f119e6058c3af8b9517d625d44bb895517060e741204033801e145c0668514803302046b68d2d12fa003c03b81cd1942305457d8217051e19fc1a4852b079a13c4679897712aa25d44bd80011a12058c3af8b9509f22fac4b686e10146027c5888951129e026c04a809d0ff212bc04b80331afa00544be8921172a2bec04e896d013612bc1c181af012a003c0e68977046a1b841d780190042179c0cd82f10aee208c10684d2803335b4696897d001e07346508afb042e0a3c33f83490a560f342788cf302c61d7c5ca897712aa01140358cb70031027e4b689770dc225f426682770dea25444a781e9001e01dc0e68ca1182a2bec10b828f0cfe0d2429583cd000202046b6897b09f225542788cf31a5a058c3af809f006635f42fa815102de0a940c3880d0efa1a143b48cb70fbd027e0408d6d1a5a25f40078077039a328460a8afb042e0a3c33f83490a560f342788cf302c61d7c4b689770dc2133413b86f512a2253c0f482f912f613e44aa809f12fa25dc4b686e104ee07ec000897b060208d44ba8955099a101418883c5004a16341be8089066a0f4405880d30c1a0ffc1f4860307ea06cc143409f9afa17d40a8816f054a061c406877d0d0a1da465b87de802b25bc5c08519002a090204bc97d001e073442a88fb05f225b426689770dc205ac0a0810f11b900ce4be892107f635b46968c1515f6085c147867f069214ac1e684f119e6058c3af896d12ee1b8413b81fb129e25440518b11172a25ec180823509f22fac4ba8955080a0c440fc81a503461834019852300ae0f4406c80dd0a3e06b42c180f917fe179c19287091702090203bc0811ada25dc4be82f912f60c0411a897512aa13c44b684cd19e6305469686e115f6085c3ec815302ee013c13b8b11032e0a244a8894f011a07ec37a81e50ec607a403b805b0c0e05740f780db1a122eac1ac85db19420d2433f852b079a058c3af809715f6085c2ed83490a562e045f5897512da01ac022802f016e063c0f0879117a6199204bc6850efa0b440a8816f054a061c4068d7d01a219ca03bc96d12ee1b844be84cd12a2253c13b86f503d225ec0f281fb011a35b427c897512aa13c46798c151a5a2bec10b828f069219fc29580bb07f616c415483331a12183413182fb1afa103403b88c5012e027c04c838519420f340b1875f0bea05440b782a5030e20343be86850ed232dc3ef409792ee25b4370862f03d62bec10b828f069214ac5ca8d6d17d625dc4be895509e233cc4b683af01420afc0b1820d0ebe14b42fa838302a201140b782a5030e20343be8685030a1da203bc00f11f625d44b6897d099a01dc3a18457057a127a03bcafb042e)))) (q (q (ReplayFast.packedGroup 6 0x107413b801d004225bc01a87b3145e076c3e7831d0b620b4a01ac97712ea25ec00a896d083a1b8432a8277003a00844b7800f06f208d44be84cd006a0aa418e812f03b616c423086b6806b305457d821712ee25d44bd801512da1074370865504ee00740108b8101de19fc007897d011e0a0c65083490a560f3442b896f059a2e5c235805b03f60de40d58301046a13e45f5895509e213346798d2d0a4634241e881630a3e0314197854901be249c58880dd1ada009c1a8875f006304dc120402180b607ec32a800f10ae06ac180823512fa25b426686e107120ebc38f8025027204bc0ed80af063a0824105815d0b6200e414d837d145e12741da85490e5204143c4815701d601b4100401d92da25dc00a841d0caa003c42b81ab12f608d44ba897d099a1b844b888fb07be1714166896f075e00743d981db0f9e082c103831d0412147c062854d0b62013445a872c803b25dc00a897112da195437080a304ee07ec20e81ab12f60c0411a897512fa006c0b38523003a015c1e881dc803b25b44bb80150caa1b844b880a31622003c42b82cd170625bc1ef827703f610741bc81ab12f60c0411a84f912fa133460a81670a46342402b83d1033e0314270864b194201a200dc97d05520c7400e401592ee194c00a401980b607c4180823512da0d8c11f852302ea00c41e8808b00fa147a00ac97d05f225ec180823509f225d44bb800f12da133460a8021000207346508d09002a25c45cb81f1004a25bc5c080190a0602b458883d10a6e053c03d803d0726006a00cc97512f60084000801512e200945c0896f172e25dc007897d046a34240e68ca10e8a0be4180896d099a30543708019013606bc04e87f9095e00d401e8b110912136c264844307a21584363840d01aa02a40e8401992ee003c4be895512ea25ec11a8021000234242788cf315f6085c0198c15039a32841538015172e06a41a4852b079a058c4b8802512de2e0417c830109f225b42668d2d0dc200646b6801b0ebe0264006807b086232dc1e887df015e02c43b487630c1a1a1417d877d028900f64be84f119e62bec10b8033054e06a41a4852b079a058c6968d6d0ebe11ac27c8beb12ea25dc4aa8027048201ac0cd868502be1df46be8254806b02444be401b92fa13c46798afb042e00cc15381a9069214ac1e6816308d62fac4bb89551a5a030c022806b0d0a1df420581ff01661d5c1d68d0f08221d8434d8bd3087100664b7800f10aa249c0be88e90b4e0d5200ac977001e25f44aa897512f608d40108001039a0be418084f909e225b42668cf3182a34b457d80810032140c05683d100f60054012896f1702176c28c801b12de146457d85db170225dc4b6850312fa003c0e684f912aa13c467986e10c421474593824e803712bc127401592da25f4266897b060208d44bb80ad07a201ec2818b1101e235b400788fb15f6085c0198c15039a3284153895512ea0004684885509f22fac2788cf31a5a2e5414783490a560f340b1875f00360fec01a809b0b1612bc109814111ba012c00a81af12da25ec180897d046a0f445888ca109f225d460a89770dc21e541998057007a03843288771033617c45c18068806b25b44bd830112fa08d44bb80ad07a2140c588800f11f6342427c84cd182a1b8401a862f0d9e074c5e9818108fe027a01acd6d1a5a25dc4be895512ea25ec68484f119e62bec10b8033182a0a9c14783490a560f340b1875f172a25b42818b1109f22fac31780350c5e25f44bd8301046a25dc05682d512da0f442818b111a1213e460a803f075e0fec007897d12ea25ec11a8d09060213e460a8405062207e45e9860d013e015c4138159068a0d0c1a9834f042900fe317897712da140c588800f11f625f426686e117a6027c0278181027a0b3a01acb8100ed006e4bb80ad001e23ec4b6897d099a1b8401a87f70fe625444a786d303a6089c1974019810235b457d8217006630544be800f0042073465082a712ee25544ba897b0002342417c84f917d613c46798d2d12da00640128b810bb60d2429583cd02c61d7c01f809b012a027425783ad00f2006c3358bd3099219945888791099e01ac34d86850ec208b200dc97d124a25d44bd8001004a25dc0078d0912da1b8405182770e021bd400d81830c120b1203cc97d05f200840408019007e1fe404e81af012a25d44bd821103e2003c0e68855060208d44b684cd012e00d43c5816b0cb602bc05881db042605043b1804b00f209841ea83f5024d01ee4be87f5084901de235825a80d335b4696897d09e233cc57d821700660a9c14783490a560f340b1875f172a2fac4ba897712aa0282027c977001e23ec4b686e10da6074a01fcd6d1a5a25dc007897d12aa25d44bd80011a1213c46798afb042e00cc60a81cd19420a9c01285db069214ac1e681630ebe2fac4b686e1007e013c32d866f0cd62f4c2398c010cca10c43c8806b0d0a1df4168815102de0a940c3880d1afa10140fc404f92fa00fc492897512f600040128977001e23ec11a8d09039a1d1442a896d099a1b8405182770e021bd430381e900361fd439286bf0a7a2324177882309220b2c2258805031606d200dcb1112fa35b469684f119e62bec10b8033182a003c0e68ca1054e176c1a4852b079a058c3af896f0a322e044bb8beb12aa006c4be897b001e) (q (ReplayFast.packedGroup 6 0x7ec4be84e3001e112449f84cd0a3e031411080110f3e23d407f829d00ce00740d5815500a60c74104804d094e113200ec97d05f205dc2fd853d0002084c3ca8166802308fc1d78235001e112449f896d12fa133400e80930356012402983330021007649f897d05f205dc000874502ce153c18f81170b82091a006c96f17020a0c0df876704623284329894f05f200043a282a7003a208c1e882c50a46342430c8cb70bba058c3af801f12de016c37e86f30df207ec326800f12fa25b426686e1078e1ea4374836502f60d6c03081f901560034095818111c60e8a00fcd7d0bea05440b782a5030e20343be86850ed21f7c29581310252051a00ec00f0e8a25dc4b6897d127e133437080c500f618640728180803320343c8874c8023087c008401592da25f427184cd001e0e04133806305f205dc124826b000225ec411882d0602016c1e880ad015e148c2e6873503f61be437986fd0dba040a004c96d0ad625f4271864d099a1b84007897111f61be42e485910a1a083c33d841d0ae214244bd822f046a0c0424683d10fd609cc004851d002a25b4284897d099a003c28e85eb04560bb41bf864a802b0bb44b7876700f61b2a004c00f12e21be4107896d0ad61b842c885090cf608bc249883f0c9a10744bd82350a1a0c043f583d109c611244a8893f12aa133429785fb001225b42b58301001e25c437c867b00ba1934370841d0a1a23ec07e81c501c21dc41b68178801308cc21085e902e2161a001c9770ca62bec10b8033182a25dc4be801508b63284153896d0a1206344bd823509f22fac4ba895509e233cc69686e1060200745888d09000607c402d801905de0f440ed80af05520ccc1c487630c1a25bc5c080c108b203bc6b6842b06921ca429583cd02c61d7c00f896d018235b44be84f119e62bec10b803312ee116c65082a7170203bc1a4852b079a058c3af896f08b225d409681f112aa14642168cb70fbe1da4342877d03fe1d5c68784110d62011401780cf09da0d9c00481ca803f2e5c01e846b164a009c2bc8030803325ec001805b12ea08440f8897712fa2554684801d06022bec10b8033182a005422d8ca1054e25b4284823509f22fac27884cd19e61b84136851f12de2e0c39483af0712006407781b1040e0c741048349008235f419f80eb0a562f4c1f984e905e20f343328119003e32dc0b183371ada075a004c11500de0f541a2400392ee25f44aa897512f6342400e8b1106022bec10b8033182a005422d8ca1054e08d427c8beb09e233cc696896d12e22e5414783490a560f34001816300120bbc1e881db055a0aa4011897112ee25f422d896d0a1208d400786e1108e249c060868b0b6e00b404d82750d0d00b61d7896d12fa249c3458235099a0c3c0c086bd01ee21b42eb81010935008e6b6875f00462bec10b803312ee25f422d8ca1054e0a3c1a4852b079a13c467981631a5a35b43af823509f22fac4ba895503b200d4342877d03fe1d5c687841117a619943c88038804725bc5c0851900ed00264b88977001e25f44aa897512f6342400e8b110602005422d8ca112da14240c6823509f2133460a86e104da147c0f3803f12de2e0c40280b90f6628bc01183af0ca200b40ed80af00d20b843b18ba9175606740cd833f0b62068425a808901e60d840fb840301b6084c004827101d500fe007896d12fa13344bb801512e214240f380b9005a09b44b783af1706000c00e8b1108b632840c6897b09f2305401f82ab066634243b1811700d21a5c123403f801e25b44be84cd12ee00544b8850903ce02e4016845b04da25bc1d7897b046a20143288b83003a2c441808ca1031a13e44ba8c15067602bc3b185b105ea0fe46848068807332dc358403595f6085c14783490a561da465b87de805b25f449387d508be219c275400395f6085c0198c1512ee25f400a845b19420a9c14783490a560f345ca8971003a2c444bd830112da142411a84f917d6255427884cd19e634b437080950132000c0c786a5018a114c1c183d1196e10ac09780450fbe1ac406482a900d634240a684110d0a343c3be8757081607fc0a48275170635f411181c6803b25ec180897712da0054284818d046a25d44be86e1001e00d417783d103b6035c06a82ad05520ccc131860d003a00e41c4812d005a25bc0e5845904f61034215856500e223241f1403992da1b84284801d001e25c447d86d708ca04d418481d5081a07cc355807114161b1c0fe403592da142411a800f099a1b84136851f018a15a44b785490a82152c054894f006a0e2400c8669063a082435c40358a9615042a38549001e25444b6897105fe1de447d828b091607cc3a187b3027d00764b6845302d900564bb865312da25ec180897d046a25dc00e80ad07a2140c5888015001e0de442b81ab011e13e45f5897512aa13c46798c151a5a2bec10b80f10fd60ccc684805701c200d40f8871f0a6e25bc5c08283059a03bc6508b97069219fc235852b004e0f3403581630d0a1df42058039007a042412040358caa003c1bc885712da25f426686e112e223ec1ef85c504fa0b3408d896f075e00d41878247087a0c4410981570a9a0d040c0838f035e1dc41788238807325bc4be84cd124e08f43cc80c7065d00d627e80830ae500764bb80150caa06ac4bd823512ea25f44b684cd0dc2) (ReplayFast.packedGroup 6 0x2e0c0918245000e013414884e9020e1d7c15780fb04d2002412185b30efa35f43ab880d05a2003200ec2850672032a00dc001046e13cc007800512fa000c00a8317074e25dc4aa896d0dc225c446988db11b21334351892707be01641dd85c312ea006c3438125080a00ac3cd80a48037003c18d897d00020ea411b896d030215443a1868b052a1ccc156861d01d5006600785bf000223ec09e854d027604841f686d10451005e00082370f9e059c0158826800b25dc000801512b21812001c4f3002a000411b800f12da25bc37688cb11b2236c00281af098e000c00080150c0a25644bb400392fa00743fc89770602253c4a8803b12e2069c00d8021002e02b428385090776000c16a81c905061b141fd8317042613640c8811b0382097200bc09d012a25dc007809b12fa25bc000803b12e2042c4ba801512da1bb426381a7004208dc180801b0ff206bc3e28165002e0c5c00c811b048e0bbc1e881db01620aa40b3860d004625b4411896f0dda003c49087cb07ba1b1434f8490804705ac109820304c21a741a083d505e2017c03781ce803325f43fc896d098e25bc376800f085207d438b88050c4e188c0bb80f70d8a0b2c10985770535005e007896d0182097a002c00111a6236c46c88cb12da25bc37684f3002a003c0028001119625b44b786ed002a0e642148689100a03b2002c97d099a00744bb8301129e254401d8971044a0ad400b81a703020064010811f07761f142c8897512fa25bc0008977007625c44b686ed0b22005418b800f0e86001415a8225061e0c042668237023e008c08d824705de0f4441181db01620aa4199860d003e03dc0b58805042605a424880290d3a1ccc1ee805f126606dc0ef81ce804725f44b78001007625c44b686ed0b220ad4112830f099a005411b842903ea1c5c40286230c4e10fc3ec80f7059607ec30080730b62208c04681e50a7a0ccc13181568043000411b896d055a0be422c812e803f0fec17d8345081a10140ad401d92b225da00dc001074900664be8927002a000411b896d03020c3c3458731055a0d8200bc001074900564bb89551301004e4ac8976802310541df8074801b06243548195054a13cc0b7400b84261af2004c4f10ea1000e4be84cd015a0eec32e814e800325cc000895912ed00064bb800112aa2602000c0010ca625da000c001006e25ea000cc151a5a25b44bb86e1001e2bec4be8cf309e2255400184f70ad624fc588800900020214043850908b6165c20e8591194207ec37986fd00162e5c4a781a9002625dc000896d000619340428087083a165c0c6800912fa1334370897b06020ebc0088763001a00943498258801b003c4b6800312ee00240008085010e165c0fd897b00b608d418085090dc216441108d7d09f225f422d8ca1182a2bec10b8b97035217fc15c82a7196e17740068d6d0d5a253c37e86f3083a25542788cf31a5a18cc29587df0ed209143af801510460b140de401589e225dc22d8ca1182a2bec10b896d0a121b842c88b97035217fc15c82a70bba18cc29587df0ed209143af8be9129e021404385970dfa13dc0078955099a09b428f80c5170611bc11885f5076605443c881e302dd004e4b78b8100c6005c22c827b05de208c21582491192076c4bd8cb709220f8c15684f9019234241298587107a0b9c00980c912f6016c007893f078e057c02880ff01ea05fc30c80f30b09004e6be8bd30475004600980af0e3d00364b6800312ee00244bd805b060208d44be80010a121b842c8894f010a021c2cb86fd0de607ec326800f127e13344238221001a019c10f827f0a9a1a440e1400d801e25b41898609081100064bb865312f613e44b6800f12fa25dc00184e300020a0c6508c1515f6085c5c080ef0bfe0ae41538009002a00344b781bf05f21d9c3a280ad0ad60c0411a83d1099a01ec65b85dd00b635b4588893f0c9a25542788cf31a5a1b8416a8d090c32058c061875f0022003c18887a9050e0d4c1268251009900466be865f172e08c4098852b0fbe1da4342877d03fe20343ab82d91a1e0544208816f0d620a941f08187031e10c2000c977001a02b44bd80030602002400081ab0ca61c7a000c96d12ee0034056897d12f608d4001856b06020f44004805b047e138c326800f099a0b2417c81771942000403d80a7017a12bc65b865312ee000c00480151ada34b4679897d09e2305457d821709ee0034056896d0ad625ec180805b047e00040538be905820a9c58882fd0bfe18cc29583cd09f21f7c3b482450ebe25540298d090d0a1df40ff87571a1e104435887070f2204440a5865f065100364bb8003001200546b6896d12fa138c007856b162224fc4aa84f119e630546968afb042e173437c86f30dfa2e5c0d485ff057225ec27c8235060200344bb8003001225b42b5823f002a0ebc4bd8301046a2bec10b85cd0df22e5c0d485ff0dfa1bcc0fd8d6d12fa138c0078449162224fc32684f712aa13c46798c151a5a10744a78011046a25f4012802105f2006a008cbe90c661764295801105de20a441183d103b6328416280af1a120aa419983cd0e6a058c0d581170dd21d7c0bb8d7d0bea1d140a8806702de064c22582a50a5a061c1c1814b003100464bb800312da1b844a7864d083a002411f8015075e25ec02d8301046a173437e86f30df2))) (q (ReplayFast.packedGroup 4 0x249c0e480af01620cac04a809d001e026c085897512a2253c46988d90dc2076c27f844704260c4c0038319043a1ccc3cd872c801b0004001807f002900264ac801500021812002c977002a0014004800111a625b44be84cd046e1b840088301001a25b405686d307a2074a006c01500060014004800d002225c4180896d0dc20004469897d099a13cc11b80c50b2202fc17783d112ea076c05780b1055218340a181350ae603243e34011802a000c03f8000801b25644bb40098002234c46c800512fa000c2798015046e25b418b83a712e225dc3708009001a0aa4155805500320c62006c9710842000418b84f312da16c42de86d1050a0ce41b44009800208dc279800f000a25f4001801512ee256446d88d912da060400480f1055a0aa408f82e9002d0026002897d061e060400d8001046e13cc0018015062e0e9c4bb895912da1b844b888d90b2225d400482ad055200ac34e821302d6005c0d18117003d002657d8001046e13cc007800512fa000c00a8317074e0a3c10b8c1512e225b44bb86e10b2219fc4ac8975070a32845ca81610a560f345f5830f0302006c6b68d2d12aa10c446c84cd09e233cc1d485b100ca0fd41f98bd3003a09dc051837d03f62c44008830103b604bc137833b06c20b8440285ef00d602bc10983b904ba) (q (ReplayFast.packedGroup 3 0x5c18081ab065a0f440dc82af0a6a162a003c959000225b400284c7013a06bc04a809b00060ea42798015046e003c004897d001a25c40858975062e001c15682a90056005c34e81a30226045c106824706d605fa003c0150002001c18b8959046e0014004800d12e20c0404a809d001e026c085897512fa1fe44b686e1098e13cc0ed812f0b62111c3c584ff02021ec43d6872d09361e2413286550d3e135412b400792b2000411b8003000a0024180897d0ff225b426384f3002a1a8c49381c9015e02c41958007055a0aa4157800b0085001e000823700060014004800d12e225644b684c712fa1fe400a830109e6) (ReplayFast.packedGroup 1 0x4bb86eb002625ec125897312f625dc002800309e600540008237001e25b44ac8007015a011c07885070a1225f415682a90556))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000804000000004000000000000000020084020000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000804000000004000000000000000020084020000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000804000000004000000000000000020084020000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 77, 86, 91, 101, 170, 206, 215, 235, 251] 0x800080000804000000004000000000000000020084020000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
