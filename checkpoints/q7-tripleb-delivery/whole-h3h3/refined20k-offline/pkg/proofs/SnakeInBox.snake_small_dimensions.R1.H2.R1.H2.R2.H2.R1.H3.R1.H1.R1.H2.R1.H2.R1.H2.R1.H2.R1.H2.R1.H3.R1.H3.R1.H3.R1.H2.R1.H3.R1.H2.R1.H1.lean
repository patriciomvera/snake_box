import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39471865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0x15224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023fc78881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19a3144684d)) (.fork (leaf 0xee1d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1aa2644a893) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xea1942a845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c71867)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3544a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12222408809)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644a889) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1f636c5d89b)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1aa34c62855)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x6704e)) (.fork (leaf 0x1822c457891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3446784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a453889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4c839) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x121892))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239c728a9)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1be35c63857)) (.fork (leaf 0x16224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec3986b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1a233c668cb)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a433849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239462865)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c69853)) (.fork (leaf 0x15623c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x7)) (.fork (leaf 0x1622bc568a9) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe618c29833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d234464889)) (.fork (leaf 0x1da1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c69897)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2e45a895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x17627c4e89b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec578ab)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61bc3584b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3646a855)) (.fork (leaf 0x10f18d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c456891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x110619268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1da344668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c54869)) (.fork (leaf 0x1c62cc51883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x12e25449883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2cc4b837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233464851)) (.fork (leaf 0x2022043c861) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422744d895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xb0d5a2b2)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a433865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0x1922a444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023e478881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa25449815) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1c22844f891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15e27c4780f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1cc33857) (leaf 0x12789e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1181f5)) (.fork (leaf 0x17a2c4568ab) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22844c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1de39c578a7)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde1b435863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7506a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16629451883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1941a825)) (.fork (leaf 0x1ee2e45b897) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a433829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1be2844f88f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235469895)) (.fork (leaf 0x19a2444688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5602c)) (.fork (leaf 0x1622bc56831) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c6388f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x10e195) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45b839) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc35867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1c22844e891) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee35c698c7)) (.fork (leaf 0x11218f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2944a835) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43b859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2c45688d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1762744d88b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ba354668c5)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14227c4e891) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3746a895)) (.fork (leaf 0x15e27c4888f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11620c05803)) (.fork (leaf 0x1161b1) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ea1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3446688d)) (.fork (leaf 0x1021c434851) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16625c49883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2dc4b837) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e234466851)) (.fork (leaf 0x18622c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x110a1f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ba2844e895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb2d5e2ba)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea394718a5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023f478881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1cc31833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23646a899)) (.fork (leaf 0x1aa2744a893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b232463889)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4c821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x15222414809)) (.fork (leaf 0x1762dc598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc39857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1762bc5582b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ea3945a8a5)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca33462845)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17e27c4b81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea35469855)) (.fork (leaf 0x19a2b44888d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x72064)) (.fork (leaf 0x1622bc48831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1de3446784f)) (.fork (leaf 0xf21d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1de1bc35867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14e29451883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c4b857)) (.fork (leaf 0x14224446889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c234467851)) (.fork (leaf 0x104a07) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023846e8d9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea39462865)) (.fork (leaf 0x14227c4b88f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b2354698c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x4e01c)) (.fork (leaf 0x1622bc56891) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1b23542c855)) (.fork (leaf 0x1822e45b8a9) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10316d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x105145) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744c821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be3646b857)) (.fork (leaf 0x10d18f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x13683c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x17e2ec5b8b3)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c638a7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba35462895)) (.fork (leaf 0x15e2444788b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c456831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x10d197) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da374688cd)) (.fork (leaf 0x1021c436869) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x1a625449883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2dc53897) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c234466851)) (.fork (leaf 0x12622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ce39471863)) (.fork (leaf 0x1ba2744d895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xb1d5c2b6)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21a433829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x13623445883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23646a899)) (.fork (leaf 0x1aa2744c895) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232462889)) (.fork (leaf 0x1da1b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2b4558a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e2744d893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1622bc568ab)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac3184b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235462895)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c456891) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63d479873)) (.fork (leaf 0x1722c454889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a899) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3346584d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x122814))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23a473869)) (.fork (leaf 0x15629c51883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xde19c17827)) (.fork (leaf 0x16e2cc53897) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1d239c728e3)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32462845)) (.fork (leaf 0xf21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17e2844f81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12589a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc53827) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f636c698cb)) (.fork (leaf 0x117195) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844e821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae34c63857)) (.fork (leaf 0x12223c46889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc59897) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2b45288d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x116a2b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3946a8c5)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c71867)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3544a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21dc39867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822f45d89d) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a23344684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123816))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x18628c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0x104151) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422744681d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11a804)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea394718c5)) (.fork (leaf 0x17a2744a81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0x19224444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3746684d)) (.fork (leaf 0xea1cc31853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13e23c4580f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1762bc5588b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1da394568a5)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21a432829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e25c4781f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea35469895)) (.fork (leaf 0x19a2744888d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6a054)) (.fork (leaf 0x1e22c457891) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a453889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b839) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1ac3382f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239c72869)) (.fork (leaf 0x10e1a1) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1a224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c234467891)) (.fork (leaf 0x102a03) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b627c4d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be36c678cb)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a433829) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39452865)) (.fork (leaf 0x14227c4d897) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c69893)) (.fork (leaf 0x19623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x87)) (.fork (leaf 0x1822c4578ad) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc31833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722dc5a839) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d236464889)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x120890))) (.fork (.fork (leaf 0x103145) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c22844e899) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c69857)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xba1540e815)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0xee19c2b837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2b45588d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1722dc5a8b3)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd618c2582b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3a473867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b23544a855)) (.fork (leaf 0x13e2444788b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b448831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ea1d439835) (leaf 0x12689c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16625449883) (leaf 0x131832))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc59837) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c234466891)) (.fork (leaf 0x2022043c841) (leaf 0x129822))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1de2c45788f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ce394718a3)) (.fork (leaf 0x17a2744d895) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb155b2b4)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c698c3)) (.fork (leaf 0x11e23445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023c460881)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1cc29833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235464859)) (.fork (leaf 0x16a2744c895) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de39c53867)) (.fork (leaf 0x14227c48821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e27c4780f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762dc59833) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22e44c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ee39c5b8a7)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x10e1c5)) (.fork (leaf 0xda1ac3182b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x79072)) (.fork (leaf 0x1622b454831) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e32c6384f)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d22a452889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d454839) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3346588d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c629451883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16228448889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc4b837) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x202384688a1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63cc6d8d3)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14227c4781f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba354698c5)) (.fork (leaf 0x15a2744688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5702e)) (.fork (leaf 0x1822c4578a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12581a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x115195) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227448821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae34c63897)) (.fork (leaf 0x11718f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xbe15c0f817)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1a233c66851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1da394668c5)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c718a7)) (.fork (leaf 0x1822844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e27c4888f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d432835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446684d)) (.fork (leaf 0x1021c428831) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d239464869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c64859)) (.fork (leaf 0x1a625c49883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x20230440841)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233448851)) (.fork (leaf 0x18624c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x2023f47d8dd)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422744a81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb355f2bc)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea39471865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0x19226444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f460881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61dc39833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23646a859)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee19c2b847)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43584d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10e1f5)) (.fork (leaf 0x1622b4558a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722844c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17e2dc578a7)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca35462845)) (.fork (leaf 0x104169) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x73066)) (.fork (leaf 0x1822c4568a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622a452889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a23346584d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1e23a473869)) (.fork (leaf 0x15629451883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc53897) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e234467891)) (.fork (leaf 0x1021f43a86d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023846e8d1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1378be))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a433849) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ca31452865)) (.fork (leaf 0x17e2844f88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x15a2444688b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4f01e)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be344678c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e334658c3)) (.fork (leaf 0x10616d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10c145) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1822844e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c4b857)) (.fork (leaf 0x11018f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xea1541a815)) (.fork (leaf 0x1722d44a835) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b62744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1f63cc5d8b3)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4e899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba35462855)) (.fork (leaf 0x19e2444788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6388f)) (.fork (leaf 0xea1942a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x111197) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec598ab) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021c436851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b859)) (.fork (leaf 0x13625c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e234466891)) (.fork (leaf 0x14622c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10ea1b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639471863)) (.fork (leaf 0x17a2844e895) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xb255d2b8)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 0 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x19623445883) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61cc29833) (leaf 0x124898))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb215c2a853)) (.fork (leaf 0x1722dc5a899) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43584d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc39857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6789f)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17a2ec568ab)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3a473867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c456831) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10218428821) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d44c839) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1de1bc3582f) (leaf 0x122894))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d239c64869)) (.fork (leaf 0x1c62ac51883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2cc53837) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x2022043c871) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1ee3cc738e3)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21e434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x6604c)) (.fork (leaf 0x1622bc54831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1de39c6786f)) (.fork (leaf 0x15229c52889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f636c6589b)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45b899) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844e821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ae34c4b857)) (.fork (leaf 0x14224447889) (leaf 0x130830))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722dc59837) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1da2f45688d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1181df)) (.fork (leaf 0x1762744d81b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1de39c678c7)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce33c63847)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee39c718c7)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa3144a855)) (.fork (leaf 0x15e27c4788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d459893) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21dc39857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b45582b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b22644b889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14227c4e89b)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xee1d439863) (leaf 0x123896))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f23646b859)) (.fork (leaf 0x16a2644a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x13224444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e29c4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394718c5)) (.fork (leaf 0x17a2844e81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb4561234)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20fc593438f906e23121c2cb2b035a0e121a2c34516450e16256849c87031b4436d8276829305243438b2486ff12645954285850a0a040ef433785120cda1bcc69703c10dce58d86950e050d961b7836b03c50d660ca8b1a86ab23245ef88cc86a7182c58a434f878a132c24a434d9382272459b434995de0d1a19ec96b06790d1e4d589a3166d0d161878949067b25bc0f243398c1e2c5219bc28703bd0cbe58d870d17921c1a18dc3c5164e0ee41ea8b2515820c6208ac113022a078a18cc81f14be287218bc8ff12020782189c49506230c3418581de861f2c8c4a2818f12910c26183830503bd0bf616982d903c50bee7d68fbc84d309a470642f584d2382a175c2691c110ba61348e0685cf09a4702422b845634a2172c22b1a4d0b8e1158d2485c308ac69142df84563482117c22f1a350b761178d18859f08bc68b42cd845e3452165c22f1a2508ce1198cfe859308cc67e42c7846633ea162c23319f10b0e1198cf68583002c67742ab84ae325a154c25719290a9e12b8c92854b095c648429f847231d2127c24f18c90a661278c6284a3094462b425d84a23152118cc4704ba08c461c429384ba30d2148cb0f0b2d0a3e589855284fb2c3c297427b961e14b2126c24d104e2c9213cc283088109de58d870d17661c2a13ac68f0e1509ce3238649166d09c60f58587120e15f2137c109162d09b670f8e21107d09a670080011c0509660c88b1a84a7020c03c424796321ba45d486e6847731b463780918b260244591423399e607d467a422f9a1e34440afc69b1636057c34e8b26845734741018d1e8453177c58e40f799be33746588b65196503c666380f11991002e0058cd9198e3324113800b04aa095c66c80f7190e325c654800b04ae08e466c80f719b632fc6608cb11966329464a82691909089e64d8b63193903de6648cc718fa2d7463f400b84da03dc12b8c9904aa322c1298c7b049e31ac1158229045e08cc11d822700163eec7dc8bfa8017002c6044227844e305a11dc23b184108ce1198c2e845f08bc61f42298452313a115c24718b903de12b82550472093c1288cad195e326c64e8c97190e322463e8c7f18ee319462b80f7046208ac61b8c391866309c06a8c2481ef311c6208c4301ee0962136c25704aa08e46618cc5196232cc1338ca9192e3224134cc7518da2d546374267996632c464d8b611939097612e8c2303ce309212ec22b184d096630f8b1684af32340ff8c8e84ab08e41298c788473095412b8239046208ac6248c4b188630dc61c8c33184e034c612425784a2316212ac24f18cd094e1298251048e316a129c24f18d10946628800318a5093e62f81eb18c1091e1148239189908a61178229187908be119822f185908ce11d8233183d08ee11d82471f723edc5fc42478016301a11dc227182908e61148231187508a61178229185508be119822f183908ce11982391f6e3ed45fb423980163012119c227182508c6114822b185108a61178229183508be11782311f6a3ecc5fa42318016300a117c227182108ae1148c19045608bc7d88faf17e108be0058bfe8457089c6064229845208ac7d98fb117e508ae0058c008453303c113cb111815002e5868bfc801300245d3800a844b00245d2800a844700245d1800a844300245d0800a843f00245cb800a800f00245bd800a800b00145a38006840700145a2800683ff00145a18006800700145a080068003000459f800283eb000459e800283d7000459d800283cf000459c800283cb2c4c5878b3283c72c445868b3083c32c3c5898b2e83bf2c345888b2c83bb2bfc00541db95f6002a0eccae70015073e572800a83872a9c00541b993d6002a0dbc9e90015066e4f3800a8327213c003418f9096001a0c6c849000d061642380068307210c00341778ff6000a0bac7f3001505ce358800682e31abc003416f8d5a001a0b6c6a7000d05ae352800682d31a8c00341678d42001a0b2c66d0005058e333800282c3172c00341538b92001a0a7c5c7000d05362e280068297170c003413f8b82001a09ec5bf000d04ee2de8006827316ec00341378b72001a09ac57b000504b62bc8002825315c400141038ade001a080c56d000d03fe2b5800681fb159c00340fb8aca001a07cc563000d03ae2b0800681bb157c00340db8aba001a06cc51100050356286800281a7142c00140d1800e142400240cd800e141c00240cb800e141400240c7800e140c00240b5800e140400240b3800e13fc00240b1800613f400040af800613ec00040ad800613e400040ab800613dc00040a9800613d400040a7801213cc00540a584fa0012051c27b000901ee13b800480ef09cc002407584de0012039c231000101c6117800080df08ac004406b84520022034c1770009019e0ba800480cb05c4002406382de0012030c16d0009017e0b5800480bb059c002405b82ca0012024c139000100fe09b8000807702ac002403780ea000201ac071000100ce0358004806301a4002402f80ce0012016c063000900ae01b8000805300cc0004027805e0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2c921f4c3e91649100e2018b268803100459343ff87fe2c9a110c22108f901b6001806c887f10fc594443988722ca221ec43d165110ee21d8b288ad307d4339422d800e08b215ac2b5163d0ac61588b1e888311045944567943e2c922b2ca211649158e3708b188ac31ba458c455f8dc62c622aeca231649156e50c8b24820f041c58b4105820a2c5a24bc497165515663178b168a9b07ac2be44ed8c662c5a208c629162d102e3188b16858f1ee458e42a78c5a2c5a004c00909d909462058411166901160228b1e844f0b1c1138ce719d2337c66e80f7054e089c67380f719ba337c674863f1992333465b8251193608a464e42a7962a046c58b8cc7199a32dc1288c9b0bd63272113c54d054e33246638227054e331c2ad854d0ab2094465c8c9f054a146411d829904ba14d41498c31169630ca2adc2a7198e153458a8cb3196e15641284227996232dc11382508ab3326c05e8c9c85170a2c14681de8aa7357c38c8d60877b0ef40ef410b82162c5a2a8cb1b0e2209d2018c03103c514d629a8c44854f0a9c66843ab87563e122a7c3ab1f0515361538cd2847708ec63845198a3232022a5c7051635152673a82db1ced150e6d587931b59145676289711d8d11966d587991b5910de6f3821d1bc910166dc8dab16f236b21fec987166d0f8e58a80e116be037a1adc9af163e0a0c15742c1953e119459342b784ca100a159cb1f056e2d2415942a984920c8202cc0590a962c5a14fc46304dd06660cc8b1a84df10fc5c4843681d325b44b48b3681cb2c540748b4901c9087658e826f043a1f8458d426f8fca2c5a133c5af0c51095e2028b2a84ab2c6c34c848c847305240eb4233964a0ee422583e2845f0ff4593422b83ce14520a4c1491631043e1ad8eb281e3241c48181e081db2c5c1378b5b021d02fe1b683691669002e2a18549045608bc1278d0d04660aa414f800b0472095412b8cef19ba33c464d826701da327464d8cdf19ba31b463780bf0be22c52076cc75191203c464e8c9b19be337463e8c7f01da184c58b40f1992e321464a8cab197e03c466a429f853e329416080f719750aa616080f7055232fc66b800b19e115262928d368a8734e46a442c98a4a34d2127c2c90a860a9c66b824f055233022a1cced054e33446638cc919d6337c5b38cdc854f093c65e8cbb04ce09461188ca0849f08c414f8ca684630a9c2a18549049e094429a82308a9308ec63945438a32320a29ac535162e31042a58c428a6b310402c8c428a5f37cc0038df48a5b38b40028e2e8a5738ec4328e3c874714ac58b8ef507463bca295cef313b23bd2259cb1909662c947aa8a8d1ead12ce7aa844d1ead0eae1d58f8109663dfa1d5cb2507563e042578f7e87570eac59545279f3a08947cf42ab9f4a00247d342a9853e32ac155851904aa321a14fc2a90a4e08ec14f45278a32321211dcc6d04762c540478c6e8a4b2c646958b1d0d7e34b2136ce2104da2c9c1358e1e8a47022c0438b23135a2c5228fc6990fb21e1228ec04b06b1081e6d582071b59146663e80a118fd144e66e8cdf0cb619540f245119cde3a0c7428e751cee39a45c68e5e832b2c8c17f823d0651064628d860680bb2c6c0c8805d0329143e0f2850d83fe078a285c25f051608d2284c5210dd5141e4738b368a0b2314467853b0a02079446f8b368a03237428045038b161d6a280c8e303c913fe2e7851b0a290bde17b8b1e89fb2c5c2d1862b029e1e0a0b3cb1b0e0e059c08181e489f72c9450f8bdd1441059e58d848d02ce1c1a27cc2f905de078a27bcb1b0fce1a4c24644f59d8a3b1c21a898f164509e6594846104f112be25784f389662c9224dc49b165513c613283fa89df1b9458c44eb8d7e2c72259cab309662caa273cb170c5a04e4272c63903c9138e223844f1669136e3068b1480b3153402c8b1a89b30f4c1e881de89af2c8c4a48bdd129504e658b862d027218a2267c9451645130e50d8b2483e707cc0f144b98f861f1c58a838b011a038225ac6570cb22cda252ca6114ba296c52f81e50ca2194c59b44a39e72298c79d4499867a0d7c248c98b13220792247cbc11341075e0e98b5103ad11362268b28891b1c0c58d448b9386273459b44878b0a181a1d5cf7f1f020eac55a8b2288f7118423d448396d6065a01ec03d163d12066b28d7883ef36ac0fb8dac86e71ad41b9447b84ca0b4223ccbb10c6504360868b1688ef2c7435b87b888eb2ca41e2846108a511be4a68b2288130ed4204446d96520f14231845288b729445ef8a5488af19ec3394455965210dc5cc843a88a710dc59444499ed208847b54137826e04fc31a44458772127a21acec506e23b1a219cf391e7629bc53881e488630c0424c4109962e2d6408440a1814216c458b442f9d323aba213ceff043e3c0220acf8b082910961e28494883f2e4424e441d8772125a20dcaf116390e9e1d38f94882b0e9c7c9440f94ba296c59b43d5876a0f52204c4ab093d101624f8b7509290fe65298b2682db2c64372816d0dc50fb62e6857c87bf1a040f243dd89620f6e0d6849a87b31d0433943d78962126a1eacb2b09960e121cfcadb073d0f0e58d846b06b10ebe3898717166d0eb679c84091e750eae7bf84b91f010ea64be8b36874f3e3c1118f90873f1a643be4399962a1f0c2e88606872b1c0c5e687048723) (ReplayFast.packedGroup 6 0x1b1421c4661962a0edc31685210b6d197e5928b37081e2a042b3465d901e20b42cd465b96362a5c38b85b488b7116c59346598dbe1b7427d4167918a23240c181668caf11b458d46538d7a1aec0f0465182b215b2327c2b116fe0ad2324c13b029e156231ec6bb08ad18ee58a858d0c6e0d4a319c5e9162a26b42c686370f860d4a318c9f113e60782317cb190f7e13ac163462b8b461e3c0d1c78717961e0a017c9f10c5500b6016802f01cd06760ce81a306c918b652f8a6103c9167e2cf85088123024458a448396ae0c9a1accb1b09060d62315c8150a1518a621c8b7108810ef61dd83bc8c4f08f42b8462384c615c2204c4091655188659584b10362126a1eec3dd1655187e59584cd092a06ce0da81b303bd18761208570879f0f3c1e681de8c3701040bd80388c2f17842a64615963e26bc1c68b22849b093458f46139d9e3b4421a8eb91d3a3a9a2dfc44b16520ecc13c42db85b62c7a2decb2709a6056c1fd42cd859a3aea2ddcea31d7516e67518eb48b3b39ec74845819c9e3992295ce4f1cd510de21b852a8aaf36c46e245359b62372a297c50f1b3514b66c38d9a8a53361c6d043d987b235e2293cd3f1aad0b0e1618d5085cf34fc6a842cd859a16fc75242cd853216f4749429984da14bc73e426d84da14b4733426d84da0a6416682e71c2d09b61368e508533149c14c85bb1bb9149e29285b91b8d149628c85811b65146628785351b39143e28785291b11143e1ec85271af50f6616f85251acd0b7e16182df1aa5094e0f580130612094a161c2cb0586350217cc2f911c223ac177850e83eb1b044f981f50d2a19f41ec44b38fda1672224caf90aad0b2657b882a846308c4164425d8462333412e851919c90b2e11882cb0966333a1d5c4490755109e21383aa8c1f3cdc7a3460d9e6a3d1a305cf371e89182679a8f448c0f3c5479346059e2a3c92301cee305d517ee7618ed48bf33b0476a45f79d863b4a2facec11da517ce74c8eb08be33a6c75745df9ce23a1a2e7ce731d0d17367388e888b9739cc74445c985c6396a134cdd104d1171e6e982688b8b36a46de45c39b4e36f2172cda91b7d0b766c08d928017002c6b842c9999a0b2a118c2c90462328a164cc9f19710aae7cb82aa85273e5c7cd4227844e356a005c22700163572127c2931a85089e2e182c905ca0b74113824f1a15170e1498d468b830a4c6a242ab9f320aaa1d3cf8d074d0eae7bd83aa8a9f3ddc2a744499ea61122213cf5108910bd67a682f485d73bc417542e99dde0ba21d1ceed084e0e8c77c4427884e3c122dfce8f0b7b39e4297ce630a5b09b472642e39c3a0b8a170ce1b05c10b3e70c82ce8a573854166426d85ce14ac2968e1304da388a296c52d1c6114ae2958e3e84d3378c13442c59bc20b12152cddf054910de6ed829885cf16ec173852f1bb210dc6f4452f8a5e37da2ddcdc30b7336bc2c0cd990a6b3614294cd770a4f358c292cd4f05bf0b0c69e42cb99c60972161c5190a4a0b7c1658d0519c20b0a292c5251a5d146666584b3993e32d211dcc3304750bee618823a85570bec15585271f450aae1558faa85f70bec25985271f4112ce1558fa8889311247b384b31eb911262248f7085eb0bd47b284b31eb50bd62248f6e85d70bac1d18efc85d7109c78442e985d20e8c77d42e9884e3c1a171c2e305d209b471542e98a5a38e2171c52b1c8d0b8617082e304da38a2171c52d1c6d0b862958e44859f0b3c170826d1c4d0b862968e34859f14ac72142cd859a0b3c1368e24859f14b471942cd8a563902134c269059a10dc6f842cd8a5e37fa162c2f5058a10dc6f742c58a5e37f2152c2eb054a10dc6f642a58a5e37ea14cc2e9053210dc6f542998a5e37e2149c29305c6089c68482ce85271494699425d84ba0b8416682c51a0d09762928d3084770a9428c823b053209741498534879714a40228b14877f0f2c59383bf13ea2c92283cf5f05823d82282cee91dce1414773838d1dd114164d78b228a031e2c3c787910f1a141441981e50a762324280850686272cac26483128afb2cac2668312828307d40bc815702810ff67628ec709ea0ff2285c00110c220e4404450983d616042be407983d6020403c42b7964e132415b44ff8002142a25acb190e2a142204cc1eb0172026403c4445965612ac22244a583ce13fa22bc1f508ad0ede52d8a5d096a129211ac001047e0edc11a4487962a1754243437386e62c6a1f6c1eb07d90d3e1a78b2a84df09bc59442718bda1d0c138436786ce2d6c1b045b7962a18245db83388213042408640b783fe02da2dac7071635127624e8b2a892b1254595449f893e2caa1fdc3fb164d001e00387f68b671c2458d45b18e162c6a2d2c6eb16310c861908b228b3700044044599943a2c922cbca4f164d165652b8b268b272944593458f84462ba22c4c00510a915ee5268b2689d329545934225844a13a22bcc607162915de3048b148aeb252c5914573928e2c8a2b8c001046915be4a48b22843f087c4f6456d83ea050218fc31f16450c8e1918b22864b0c94591432986522c8a1d8c21f07610c9e1938b228ad7080c359447d83d601e206fc0df162903860708b1481c7038c58a40e781ce2c52157c2af163d00e60f38038832f065c58d42ad855a2c7a13fc00504fd0fae1f58b2487cf0f9c59243e587ca))) (q (ReplayFast.packedGroup 6 0x1dc43584095822a02520f9c1f103e501de1fd80770801119658d87110d1a16c2182c90b121e0782130c90f0b5a1532128cdab1b5a11943d18b3682330c1411e828104c1045e08b811904a20452202cdbb080a365c6cf461d84be0bfc30e46b98a8a1ae43f9c51b04551fc637f816903c91fbe35c84a48f1336ac3c48dac8fdb112c58f42a98c2a26b458f82a916451fae04d847c8fd302e405d81de8fcb3b3c7a087e39dbe3cc417487e18ee23c823ebc24303c51f4e5be83248f9316340f247c7964e118c2004417882e298c59347bd8bde17b40f04651820a2d7c083436382f219421b0c36317060d82125c24b163d1ee6591832916a60c8a3dbc7db0ef91eb63d68b248f5f027c1b140918f8216442bc408f811e02423d6c599178615723d5c00306ee078a0acc15907f51ea641d859a8f4f2c6c0cb8b4d03310abe1c582ae8f4b085412c45eb864a0ca4042823d03bd02f605e85eb162d1e8672f8e811c961602272c5e30d39120e58b8113012e042a01dc0e10076038a0cac2ff047a120c0ca440b8c6e1392157cb1f0492112c15741d5962e0a9c5dc840a80c7074403181d48f3f151c153479b822e046459a479985fe098c31347979632112c5928685151a157a3aeca8d08760a0c58f441d965612ac20e462196561d741e9862109b11d7659584b1093a127c0d783088c430c24310473987162c7a25bc0f705961cac66342ad963e0ab45c482b4863f2c8c046831f096e2e3c190470996460c04381c4b106411bae10181e48d672c8c38485728d5b2bc458e42fb8d5a0bec38146ad964a0bec799860f0eba1ab2282c2fb0a0a1ce47428e971cfe1aca301c2fb0dd5170617d86ac8a4b141430143a38a0a0e8a283c5070b8110de3618436859f1b0c167423b8a0e08ec2928dca85c31b0c17045c98d861722127c507049d089e283822684db141c361823b04d914be283823b0a5d1466283823b0a310a6611d85070d860a6474842c38476141c16147938476141c2928dc487b3141c11d83d885bf141c11d82de8597141c11d82ca81ef141c11d80f68a1f141c11d850f1b410b7600582dc859b141c361823b0599109e17d842687570bec1d542f585f60bd2303c7390c0d181639c860485d3141417442eb8a0a3b9417547918e723c423b8c7391e2517662ea85d903c10ece1d98b26896b2c6425a85210e2a1dc23c4c7af0f5607921c8cb2703ca18b441983f884d709ac1c8478788c6056412c45a5963216943b8cbc309dd0be673a82f91ced1dae594846b02f6114a3afc547153a231216ccdab040a36b2021cb1f05b2010c15a431f9646023425b831e87b72cac26683da8c7f337c31f8cdc8def2c8c74f84350ded1d767a08f4309463cac79747599632146c3e6855e8ea73ce427e8f3a8ea308ec28382df09020f642a98d4c8e9f18544d042d585aa0b5c59a474d811a023c26740e7962a038c5a880e68a6714cc28b822a84631f6c3a382308e6f298c20c8b268017141c69c873700151ce65948f0b077e3c32283cd010292340a17dc507165108ee58c823b07960bea361c6c3163d14162828b1e8e6f093c11347358bc616a42a64731964e0994397c46107f5102659584c9081113f653e8a7b03c90de658b85a309fa1df42a083788e57337c08d8cdc830b0614274472580a22c5c4e745e78bc6179c0f0471f8c2a268206ac0d501a61042386c55901ba1042385cbb50aed1c265db846e831b064c0c6857289cf2c5c0f2853b09cd011e58b86370b46156201ec03d008e00e21f6c5a907d9190e41e8a58889b1134592426184c215c21c6c643071a2c7a321c9bd16450e561ca8b1a8a972c6c388868f0a9506160c2857a8c83190c3208b368e0f2c6c388868d04ed1ace74a8ead1d7a1aca382c71103c91c0e799860f0d5a3d047a183ad1e523cba0d4cd5f0352358237fcdab0f3a36b237cc5531a9a0b9a37bcea704bb3ae476542318b521df207bc23101ee0972379ce531cd11bc66af872b1ac11bbe2a084a48ddb3ce453e8f3a86fb3b141be8ec68dd33c74797456f9636095434c86e88923360c6c5416f96361a343c2816f0b6105a66d587a11b59058676284911d8d052e0b0814b0add05363c181690ef902de237814d099d025604a80b68dd72c9c79583ad0c123cc47a086ac8dd303ac2d846b38bf6184c3018edf0c0a0ba435946d78f161b5a373c547162d19de3c686768257337c66e812b025e078a372c1e5067a1b8e41889668dc313ac58c46d78f222cda368ceab0d933af476746c79d9e3b7a361ce0f0496384235fc46108811ad641888ce81fb157c07e85608d67182478986ad0d633c84357cf311e811ab621382f5074e153c149841505551aae34285628d531e3c0f246a79b16367a352c7330ac518a63148b288d471e3c2d387828d432c5c4ea8b170b5e151c20841738b0615320b5c17302d61e1234fc4b1092d1a762d5854c89e71a642d78adb0ef912ee25d84f28d3723a44728b368d2b2c9458c8685151a1592345c7bf08ed0936160843a849709341258b228d13269c4db840e8d0f0b0423588c48cff205c28546778d221e1233ac0a101361042339c2c1087519c640f855a8cdf0efc33241339656133412b4131826604c459a466d965613341ee466b955e2cac25781ad093519a658d8a9d04a9199e36186c103c119963148b1b0cc7) (q (ReplayFast.packedGroup 6 0x222c297451990ea222c28c42c390ea0b0a361c87511161e4a1ecc87511160f6216fc87505bd03de43a80f68903222c240450f911621d428742dd91160b72005c88b001636046ca42cd8606222c43a86c305990e9e10283a6882b081420a48d186063a52465c88b1afd23264458d7c91430c0c74b447988f2156244ec54111891aa6595849f16ee125a14cc78d0d5109b6445830310ea09b42ce888d0531226e0fb8d9689fb105c0ff84fc912f2cac12b81af0621224e6db8d830a59224644588751a720f620fec1fd166914d629a82a487370e6c004488f8b5222120b3c13902cd223672f87fe840b08145938f8715ba3e22102cf8709aa3e220cfcda5080906760ce819f017d0806102820103c5222e6b98d750e971d2c58e486d90da17121f3c3eb16d20f9a444c85d0e45221e3f08f30910b218443181e090f70334063862d14de2c94225887a868f0d1c2374883964a297c2ae4881964a0924119487f8aae10da35cc3cb1631176e2ed88630d7121f65928a5f0f5921ee255824907720faa43cc36506020caa18fc38b063d21de43a8b1719921cac16f459b88a210ea25bc1e1060a166a0a2c14502810b2e43a82cb096d21d664d80bd193921566c68d9f10a921ce3918e6c90e3133418084b106fe2e7c1ee486f87721712436c74b163907ee17e81fb05a90b2e16580f70c7e3322435c1eb03c121a62d7896690cf266c4cf841090bf1e6c09882a6907f2c9c1e7826502b113ce3f384f28243048417883b0863f2c8c124831e8dd70ddc4c586ea8f2b39d427c8e768ad70a946da8dc885ff39d417f8e7686bf1e542b542c586ba2e3c1af42a58d860a92134c6c305ca36941348db90b9237342ef82c5085e1c8c2fa8e6d10163a0c3048e97107e170221bc6c3086d217636182c48b8f1b0c2e347ed8d8609a2136c6c304d90a6636182988dd71bac0f1460f8fda2ca21dec3bd0896110a2f8cf29164e0b8c79882fb0c1e3c742e08f1909463d020b3c9cf02cd1446188837e83db07b40f4825888ab11ac22a44019ca639bc28885cb1d2e17c475585f51d7a202c7678609102210042e0485b83620c3404d807887d32c940a3840707d11cde28a8eb2892336e420285430921105e20b873703c50efe1df8b288b672c6c29e85b290b3114422584fa8e67357c3998d6090af39d44758e7690ab07dc6da48538d6e2c62428c4510896156a0b8c0fd02e21582350c6a10fce2c5a112c4a90449213e497892d0ab521364318545118911462288b1e8af72c9c2bd8bed0b2d1a2e39d8b1d0fb22f0434547c58f761f1459b484b8a7a1c542da4095812a2c8a413c51b03c11f2600281e48c770524338405f964e18ec230805f08050d165928233089601941f540958f920d12043c08701291cbe591896b104d18ee3978b26834f2c540d38ba90c751b0e6eb820d1ba9089e361822710923552113c2271ad921266af8d611a9a2dcc6a543039d1a3a2c18189091645211e2ad866397da130a325cb2515821e3c3c6862d0ce20792322c6631639074e322864b03c901be0e8806f03a521162a081e0908716bc386469f96560c2434f46bf878a1afa2f2c7e904a517862f085e503c121062c2854c907f3aac7a08ebd1e6220c676788110fc120be56e84c90af51dc658d85470ee120b61d1882b9d963b3428a8eb30b71209658c852110490ea64ba83a890530c0c4828b22904f207c359482581d616920d3c1a716291dc658d87e704a9069e2c6863709b5067e0cf81a706c9181e6d582011b591816591832716ae0ca22e2cb2b095a1fea172c5c505ca36ac6d68da316f2365a09fc577027e15e21b9cb1b153a0dca292c5250c0d0bae1758606859f0bac30242a5854a0b3a361c2271add181e3b8860685c71dc479142e185c21b0c1718e5c8f9f0b8472c472385c2395a174cee105d11c8621a8b2302c21c8c39083fc841b2c6410687cf1629200641788008c3b0a2c0ef83bd0c39139647e858709c90ece5948aa5153a0ecc220478782f21e1a33fc9f10cfd195e35b84eb0cad1a5622586948ccb199459447438e86161c30b461b8512186a18cc3191649094e00682528fdf12ec5624119879a04621e3c287078e1e623a0c53f0fdd0eee48784e485ff238427c88eb0dd509061dd82ff048213fa1b1c3c906c515fe39f857f0b42153233cc7410cf21aec2b4464f8c9e2c7a017c903005d16fe2df8b28895f1fdc2578aad09350a4604782909047092c58788288a4f141c29342298e7e08a2410cb2b09b2125a40ec4d90ae1206e1e28b2690330cdc58f481796520cdc409c44b0871204676f82e8901b151c246467d8cfa15a22d9c7150b6508a62c38260817b02f41148b1482172c5c0858b4d0219202e292860485ef128c59342f385e60bdc59a480990c2218c40147919d960e8e3c88edb0745201e53a8f3a900b2c541a98ba909b51c1638a870490071d1c3a281e082e305c40f240958042007c00c81f301290476010801f19be3374095811d162a18fc58b46c79d7a1b1c17442f79cea0bdc73b48018c62203c2cd42f39cee39d41798b1e8fff39d45c68e768ffb24241808b228ff72cac24b8b9309391fe64e7854711911ad64e386b48fef2bd458e47f5962e273c20846558236195458a47a38bae160c39f82608147028c0f146b19b2e150c6cf8db4896f2c5465984b68803) (ReplayFast.packedGroup 6 0x149c4b148178772205a4f4cb1b164e1a642b7816b8efa1e1409d816a911f23742a7460396361f6458b85e90a8e13dc447816689d316b44b341859e322c942fb8ebf1016180a0b5c4e9030a05ac0f246e78dce1fd2418c7f100060802301c8310c05043604b810c938b2c743e085dd1389279e07b82cb199232cc4f2c9ad11d51d5e39d87570345278e2d48410824b049466f49e18a8e04e24efcecb05d11bfe37f851282cf2c6c58b87df139e059a29fcb1b0fbe14fa4eec7cf1cd91b4674186d0836b3b341744099836a0262129c3d107a613643f4809b04a51fae18887ea902b205458d41f583ea07824b8c4a912e11ebe26687ae91d7174c47549db89762abc3fd48158cce07842a287d904a91ea62f785ed0f7a18c440a87a893b31cec14c875a93af2c9c12b84d50d3215ea155c4bb155e125a149c2930555274e593869912252746298831091c72c9c47189749303202c309898093931a3c2cb49c5963a1cec4e0c7d9058d0b5643082d5110926fe07b82cb198e32c44dec7b70a621362447cb17111e1fd21ebc30107ad26ee2648897062526e644a8e768e3b1ac4490471b8e361c7459b49b7962e16bc4ea80d5089126d61f983ef092926ce2b58204936303dc17349a99cda25de74188ca92e3129c3cd48f999be04c466e44bd897a23e23c4c9610aae215c2c0878910fd20b62dd882c92272c9c56d883d0af523be6c18d8b0a5225c2450cebf1d9d10de6c1851910fe226c21b42d58f7a08a20fdc1fb03f20b522eac5d511dd07f66d58dad040e07f241fc08f12ed2006009800f107d13b62768b168bcb004c00a85e48b8f02b4057880085c3171c17047ed8fda0b822e4c5c70b910e9e3f685c885270e9c14945f3914217ca47dc8a11d59232e4508eaa844f089c465485d9b9e2172464cd6b1191135626a8add164d239e4898b2a886310c4595488b9202239a31cc639162921c647d8b2a90b721c459546bf8d7e2ca20cac19516450b4e48382d28cfb27cc33e48558b06222a3dbc0b910b51a2e3458b1c8f0f1e1c58d463d8e8a27cc34b863c8d872154449439f8e8e16b43ec839e83a71a5c36141d1836202040e8412b99be33740e9812a8d8716bc3db421f876e087c2074093895a125a03ec09300f910de3618436934b3704490495b9b6a14d2152c33d0c5a256c0f2423b84760a92048c0911629267e0748966931f03640f0498d8b4e259a4c2c5f51d7a202c7678981902225fe7948b27164a3c5c25186ae92f712042944977935e0e2c26b453f8a7e12324adc83511a3207c2c446d191421b44408425d84ba0ba22abce8111a1049e2a18db48247337c0918cdc823f0e7408f412599ba0494093450d8c5619dc0f244339cde256a211c557086d108679c8f3b0866108c210850c83a700140e9497581a2031c06683908e7b0b8c798428f80b20a3a2abc9550aad19f639e867c8f2739d473b88570f251ffe17c859c81f703ec2bc47a191a21ffc3d04971912607dc6da437b8fda17244a343759d8a3b1c1ba837b166925ae375820492d3080c0f149658922222220bcdcd10b9028e79c84171e7500ce01980a292c735a4464411f861a047a218c4b108610b4e2c382d292c339fc468495f8b4214224aec2730c591cfe0d781b103bd0b4e39f873484ff0b4c13f411f81360d72083c213023e041a1f6c74707d9256e2958504928b3acc17c87ab1d0617d4450880b1d56182475e894492b312046c648899b9a22224abc7df10192556240852c8dd73b14763837d0dd513b62d184ec92a3395473446eb93221baa4a7ceb9129b39fc4688ea6929718b41fc4949840200143f849479d66368c2488dcd10ba1c8c6cf8db50b9e39b46e48e83054a228472985f31cd21412449cd8d112525163f285c092870014289493f854a36346e488939b2e1ac46cf889292633ae43c849219b920a9248cc4811b1a367a03ec07d08f9049e0938b3484bf097c2b84913897e129c24d46af8c121f8435785c092232c6c3ec870689fb3ce427e8f3a9097212c58d490d8a7a16d233ec6970cf914c602880bb0c3511262f081e1082b15041154393889214c2112c41503bd082e105839304490846108820904591d0e0f085ab0e8523fe2a48e4891f7130447cc4a7093916762c0859c91ef2b341d748f5903e289208acb15163e0acc07280a5022919463288b1686e72c6c2a3837291d339d434d8e768c73148431c85b69107220c47448f38d2615a21f3c3e7164923c620585b691df1d1c47348ed959a2cda471cbcb11c523ae4e789a091d3238c27340fb81f60d4a473c5ad108123961be81e306ef3b141bb8ec691c7031c06688da89cf011c27347ab9d8a3b1c1be87ab02c1220e05a80cb11b50fb62c283ec8e5f2c9440f8882812b1cbc04a44ed819a032c20584ed1762011a100cdab040236b246dcb270c5a165422d883311b31a440f248d78d22116a187c1ff03c9052e187814b03c923565678b3691a7260c36b488b8e7e0fb243aca6f03c91e4e47081e48f1b23f44e389a08a9f1e3c3c686d711be079220ac31109fd10062a78414860726b447e85d313962682102c303040a10022f8c2050be109a6181820504d10bee10282fa8a0b0c0c10285048ea3222c43a87508c07081430145c1840a17022cec3030b3908ee43a888b047517ce18185f2885f0c0c217452f90ea)))) (q (q (ReplayFast.packedGroup 6 0x28543d6831d07da17444d08884855711ac57881310fea2c9c59287db142a2c542e887c30496062415587ad13e2114c27582c71006146c2db888913361862444c8030a362c944d6863d0e8e1744444899d089122264d08808900316bc19e883515b6259a30cc61909491fd61e284c904ad0c7658a89ad01e2248c18e470d910a194c0f0851b08910c7628d8398845b1db422d4189830e13ac22941878e960b1a0bfc53303c104c61168999049604c41dc822d078a2c9c592863d01e2079c26c81b103a904c65788af5026217140d886c3142e08fc58f4131826208b457a899d1b8223f4578890904ae132459381331d66241c4818ed70bd22c9478b863d094603c458f86530a66132479484c5097e365c10e8af11eea11ac141820b04de110469c818702fe062414b8447049e357c6a68e4b11f2089c6aa84490a82258c28d885f1b2232cc3fa8da30e9612440c584171d3a1c8c18e422d939e08b458f824b08670f1459383b9077e1c321dec4c5166908b64e78131163e0ef45928af5041620046cb82831a72093c1138f17043a3b5c2f48af11eea11ac220876b04de370414b844702f213ac0c3817f0312392c18889bb045a357c6a68257164e3ca43a581b11aaa12fc2628433094618bc1638a1712c623e47598d830f8608f46c88d8b19663a746d1840511120c72400c28315e2287a3a6cb2709921cc21decb1f16fe0a0c2358af5088104c609883bd04960ee41e28b27164a18f407881e709b206c44cc81d4877b0ef41418b1e877b04c448389030ca623f475989091dae17a45788f75049611ac3a68b251e2e2c7c57a899d13320e6c12b8133041611047a484c9097e365c69c8451052e111c6e08b271e521f6c1278e4b11f218f4251822701e2002c29984490a82146c42f8cb305961be46c882e51b460e9c24884170e461fd43a587b30316276c5098e9d02c20c74102805707791fd623584411c96370469c8cb305961be46cb824f044e36446d18491082e1c8c00582e5074e132479482a3052e0a847a4845315e23dd4163862f041a360c06f8d8b010202346cf8a171d3a08dc18e804f0dd608044d9474d88d62c7c5bf8af5088104c609883b9078a2c9c1df824b163e273c386c70d09b206c40ea470d964a00bc31e87db0bd2079c298880303c216a43fa859f1162123a0eac3c5164e0ee4592802f0c7a1f6c5778aeb07a60efc2f484d9062207ac3db88850ca60784224854101aa075409c86d10f5a196425782c709aa1db422d44c3964a11ac39d8ac10d0a18bc3ae84c28b3f167c59286170e1a24e431687ac8da3296c52e895c873713141cd413182620a0c58f413188d604c42758af508a51b0e0d781b1051504c609889cf15ea11ac2298d39049e089c6e0817908821dac3ed8ed70bd22bc47ba89bb06222c9c7948257026612fc2628d97163e082c14b8b7f088e392c47c8b251e2e128c2198eb3045a1d2c0d8862f058e285c6c187c3047a363c6598e9d1b460b2c37c86c2845b11ac5788af50ed6114c0bc831104ae110414b84331d6626ec5938b7f164a128c31e8f17098a12fc223820b11f2392c0998d971e5234e412782271b823b5c7ba818b05563a74368844105460a843ed85e90496265c404888511621d3416383ed0b5208b420846d193ce123c37c89ad1b2232cc6d186c392ca0c72219c35706a20b4218ecdc108d634e412782270016364417283a71e920c7416880710676285c76287b7040a0ef666389210ea2224a18ec24f044e002c6c882e5074e0e7419a8cc71d8a0c563a8893f040908b610683e283f31c8c368418b863a0c5424b4181964a24a419e86810ab504c6235813109d62bd4229413180aa2bc4235822d14421f6c6cb8057198e03dc28382270016015402c8ed70bd22bc47ba846b02621d2c5ba81af03620b1c6e081df0f861efc57a80731966360c7a484530882127c6c7818b03020b946d18d391a9a357c37c82e70922120420b86c305c224843e789cf04ce3acc4dd84c5097e3ca458f85490416111c1de823d0b9e23e47258b251e2e3a7421b8e53094610bc21941319442365c02b8cc701ee141c113800b00aa013c02c8ed70bd22bc47ba846b139e07541338eb315ea17143fd8b251e2e0c7425384a909463a747a48453088237040bc818b030234e418889bb1a9a357c37c82571e520b9c6c884c509020b946d186c30922217449082e10f9e2c7c7258447040a04c44728375041207e2116cb270992200457a89ba83f307e41164a2195e22bd450f420b889e082a50fc13300e60c3450b46f98a4e258c37c88c88a2319ec2614145835a12b40a2851084cf1f6c1334511899a144250ecb2709922002505ca8d088107c60f88a0a943714c40ef4a1989d6114a50bc46b0ed628442294a15962a17743e186330c7218b2509cb250196034434081710ab50ef611f83bd142305e40ef4a0b828e075a504c3b90881173672f85df0b9a39d473b88571cda238439187f1140b36d442e4a038f1e140a500c97513b127ee2ca8bcb07f1074e56d81d293531c8c4d446d19cda1b421c9c393051d1a0e05a868313b127ae16589ea82231e6c59a8213022127e658b87db09cd0b061608b2890ef2c5465988768bfb2c5c2a0822b0bfa07524c0cf171d663af42fd898093ef3a0c2f949f590fe150c21b49ed886e14bc2a1887e93d7) (q (ReplayFast.packedGroup 6 0x1e44c980c3162e2c7c4de8b150f860c543bf40c3939e01e606186bd15e22cac02180c300f2123c4d68b15163e26f458b83b9164a0f14593863d077e2f0429980c50b460f7c5ee8432818b02b40548b170fb6035422440c380f2123c5788b2b00862c7c4d68b15137a0f1459383b9164a0efc5e0802f162e1f6c592863d03c2200c2d48735126a167a03ccaf11656010c1dc8b25078a2c9c31e83bf17822bd4481890701e2194c0f384d9040a1edc58b87db0a6601e426187bf0d0a2b0418d891f13b101e60218af116560ee459283c5164e18f407881e709b2241c4818653077e2f04299816d0f6e2bd45788043077e2cac1dc83c5164e2c7c2358225198e241c481865317822bc4595804307722c941e28b270c7a03c42998d8305ba2bd41df8b1f137e141c1138d390df23644172890907a2079c39f88e709b23b5c038842b01be02842d1862d07be13ec25d84af0292065c11c84c503a2082c03c81fb018a030c15c42258876113c48389030ca62f04592863d01e214cc48483d103ce1cfc47384d900e2037c05085a300f218b41ef84fb097612bc0a48239098a07440fd80c501860ab2102c9071206194c0788be7164a2c543e183570a36130448f857882db18cc18e83de81bf1f6c06a844880872bc45958af500e218e42e28af116562bd4038846b164a037c58f828304de28640d384410ed605e46e08379062208944dd863d04ae097c30f81eb0362131425f89db0d3e3a744428d391e5207ac592863d09462c7c223844f1c962f040218d971a72093c113800b088e113c78b8b251e922bc47ba8bc11dae2bd447e8be701e23acc0b688fd1d6626646cb8d39049e089c0058f171e922bc47ba8b2b17823b5c57a88f90f6e2c5c66388070a6603dc6c186f91b1e362c1728da3080a0e9c20b8723040a331c07b86f911261d4465985fc840b24841028ec702c22454509416d962a32c41ab851b05961e5c09f84ef02da08ac37c8d8303ca058437a8d911b1600146a682e51b4610146cf82e7074e105c39182051242224c6da89290901010e33d8d97049e089c0058f2903d62c9431e84a3163e0a0c7258f171e922bc47ba8b2b17823b5c57a807111f21edc58b8cc7100e1f6c07b8d830df2363c6c582e51b4610141d384170e46273c247874f135a010c659875111262484017844903c226dc28b8eb312d519ee58a89ad091e00bc46087f303c118e60d886c3035e1dac11243798c722caa06fc7bf1b060b743e18cb30596141c1138d8f05ca370458a87b30f622f3c1068f17164a3d245788f7516562f0476b8af500e211ac58f8e4b050609bc10583a708821dac69c8179088e1be418882251376362c12b825f0c3e07ac3db808103622c9c7948da5080a135426284bf162e331c4ed869f094618f420b88f91d3a1c8c3a88893124200bc4e78885089207844db837907961b7429980d31d6618b442f820510a2037c76389150e9d18e65938a1d137518de26383a500110f6e382870e87330a6c14e83e2862f0a0c58f40938e7e024a0d3c4510881065e5938b150f8618e45928dc10c7e32c42518f171e523dd457a819707be3acc25d8ac1122e24946c18ec71d3a34e41ed8d8b1c961d446d28405074e224c20b89210e463d241024197964a0c5c33d8b150f86174431c819709f624740d3862c862f2c543e185d10c722c9418b851b0b6e18dc316872f0f5a247c48d83988e5f248c48e83988cf31a5c33c43df964a18b42b2872f07bd14463ac81e0832f2c9439781970d0229842b24197962a174459288f103ca146c0d3831712361442035c06b032d23c658a87c311e124e65788b2a925306a4100407180e22bc459547c7964e05743e348e58342078a45ac3a3129e3b2a331c66310a122ae0f182fd009e0b42444cbc10c5d08a62f68228900f17a439d87db0c5d1d0e18b874280e32bc403883b9100e1b0c57a85c4900f01c425683b915e211ac58f8b7f047e2bd43fd844302f61cfa37ec17b142104c60af86fd04b101c60388283163d01c657a807102622c5c1258b1f100e2c5444483bf078a1982444c071061a01cc50b4807861a01cc4de8a1680e32bd403847819a721be20c5cf4905e901c603883c5077e04c458b824b163e062c4de86618bba26b43e18b27164a18f43308aeb15de0c543bf89a1115e22ac4fd477f964e22fc45a89fa8cc32c9401785dd0f86241c07884c1110a194c28d8825045513064d68b2501e2146c09f85790c5a248c3d643578a4216dc07f85a4862b19841db858d1009062e58f8131162e01c458a85310f6e1362038c07105062c7a038caf104ae3c5c5928131199203dc283822700162c5c7ba846b099212fc2628133164e3ca46cb84a3163e34e426086f900e20d5c19d8d911d663b141728da309223b5c2208447089e392c09285c91e92285c6e081b10f6e105c0c58cb10e463a7418a46198efe2f543c044c1873a015c23582d1052e1102155c8071e71062626084e280f306c403c413195ea11ac5788131162a0aac0c480730772171418686c3142d062625683b90ba21f0c57a84970d861f6c0c442ab95ea04c4155824b162a2c9430c890900e60fb41868a17077e0f1426c8b2703ce18f40f0850a8feb2c943408a610acd0aae30c8af5055518661418b1e855704c457887f5164e0aac1df89cf04962c5459289ad0c7a) (ReplayFast.packedGroup 6 0x12de0f08837096d1ae622882c1087d1ace22e846916691a0e34c83da897b3d2425e897e8ae715cc359808f01c1145e28b8537045519865788b1c8b830a7417c459f9d4e3afc2fd880b0c12167c2e0460f92c21e244708e748753169c1d489668bab10d476545bd866e19d228dc4d5099215ea27ccb190ca6157a263c7d908ed0a36594828d0ed512f65948463078a10fa25acb2900862c621dec4bf0779107e59382650b7910163a88b18828f2c941f48b7f028d100e1138d39049d09ee35c827a84fb2c54022827c868f0d1c591404f809e2c6a1abc357163106064938180828b051459543d991fa1ea2093c3d9024d024e0498b2a87ff034434143d793762caa08dc11b164505560aa8b28828f051c592426784ce2c5a1ddc3d716550d9e25e8b2a86b32cac20f849481330c1c04c431592021752045c08b08650bb600e801900c10a76011801f00c10a6e591824306d618120b6c16d1645098e58a87c301f5091e37e846c84730eec31842358d02091a0ffcab7157a2cda0d4c6cd0d9e15e20d2c70504ed0686432860f0c510666593840316de0ffa0b2c165131d0626125832082db08f419040df96361a4c47986d50b61013e1ac8199009e037a08dc08b017b0dbc192409784c608d203fc411023618d203ec781163101d658c87c30d6e12d2019ccc91632357c6b081a9034200cc03e8075163a2bc4595407588760a6c14b8365060201d203eccc90066025c5948cc9006605ec0bc8189034a01f45788b1c80fb2cac33a8b291656136403f81eb164a2c6439986f103fe0794593887b07a20c241df8b1d1abe35840d081a9096201f40d88315162a02f43e1823906ca10cc0b6822d128215e4413802e834b0f145958af1163906265948cc9006618a414d829706de05e40bd8189061201d20c4cb1d15e22caa052caf1165501d6258808b065500ce58c85531a9a1bc407b8507044e34e437c8061000a01d45948b1900c2090c6af8d61034200cc29880a50cf6065a052cb2b15e22c7203acb151962144c4488d9100160b946af8b191ac2068401984f905fa397c0308005048601d417680a51e72062458e8af1165506266c68da5080a2ca458c87330de2079473b8d5f1ac2069433a8b25098e079c0bd8051087609bc236829b053a2c9c01c8e4b017a2c746e085c906020624244848506ce0ca44e3883d11fa03120c4cd8d06023ca45938f17164a12c458a87c31dae3d2459486050b1a26b40178353029e36b45788f75093606246cb8239128e200c44581e0898f19d4592867b162a2ca458c87330de20794184866103d62c742ee87c309620214219832b135a0a6c09f86290a360f14593802f047207820c4c4c7031119ee594817907a609ba33acb2908960ee43144661903a077a04cc083013118e61df826e8c6711042fecaf51639179636b873b0345167e7a08f310fc220442b0c4351d9d1136546844c8a6b1b1458e423987720f1411c8b248a4727b437f887e89f72c9c132805e89df2c9c54e857a824f049c49044dd85b201821c7c9c7071d130e76683a28983189c0ef44af962a0e2c02083e289232c5c3f481df00a203b2089c61516460d9421983290a461f5a086cb1702260432240c09b0bc90d1e074834688fb090c43c44498f6e286a142c23d050a097a219cb230fa60c8a203cd8b1b4a12421f2cb27153a274a0d0c71903422c6a035c0590a8e01aa093c2cb0a0e35544b18d8d0a1e049c11d43cb9e820c7617a831c86f32c5c31686d10a760a9a1aec45d08750d6e58b8cc90e560b0a18ec3ab08022bd41494315801a0c24042847c80c3357c6b08b190aa62c6c0d488e480b7016c03087a685770d943dc42af855e2c7a15cc81716510ab66598b15162e3324395843684770b2c2838d5512c60b9c24088ef1b06146411d889b0a690a96303812a828f051c20383e480fb077c39f87e900f901ae03582588263087409842398c7a2c9a116cb25103e21f2112c40b1009082e0d68d96840b10bc2fa41fb84b60b420eac4dd04150556009801702a9074639f869e832f12c4046838b06120caa0b6c93b126e1eb20aac3d3142d037e0aa81e281871bc439981e480f31efc342856080e32c943408a6109f5010e0218283163d010e5788b2b00860ee45928af508d601e43ae83d10dfa07ac1e28b270c7a22145788b2b00860ee459283c5164e18f41df8bc115de2bac06f8af11656010c58f89bd162e273c5788b2b00860ee45928af508d601e43ae8b1f137a2c5c038845107a21bf40f584eb078a2c9c31e80c315e22cac02183b9164a2bd423580790eba2c7c4de8b170fb601c422882b307a605ec18883d10e7e1bf40f584eb078a2c9c31e83bf178223f448180f103aa11242a082bb057a283436f80d50cea0d7416384d50459030e247835b0796030a06fcb15040a1f0c4d68315091e1dfa061c02f089101e602183bf15e22cac1dc83c5164e2c945e08079133a265c58f80c3162e26f458a87c301be1d1c4af84870a420f7c5ee866081bf010c5788b2b07720f145938079164a18f444240c595b60cf44c682a481872bc4595804300f226741dc83c5164e2c9431e80c315e22cac0218079163e26f43ed80c50b52219c45840c595e22cac02183b9164a0f14593863d1109030e58a83ed110901e65788b2b00860ee459283c5164e0efc5e08aef15d6))) (q (ReplayFast.packedGroup 6 0x123413b8b190a7a1514388863105021d1c284455b835a1df2284cb1b0a12079440f84770daa0e042ad45d78bae21024c6cd9712a926263ec877c8e4f219414189c701f10d7e530872706bd261e6cf8a0492df1cfc36f4167962e17a40b340e381c6258c4648849136125ae2a88d551192247469d89b08c472c6469c855313d50b7616e8622808f011c59348cb9d0a232a47dce8511f517ce74285f28f9f3a0c47d45cb8f9e172a49bc7cf1cdd1c8e39185ca92431c8c737485d9b6e217248dcdb71241245e6d18dba8807100c6c7468388063642005c4030015089e1138d8e8a5b089c6c84529844e002a202c4050a51149e202852c8a0f10146c642cb8596149a07bc2cb0a0d038e07b8526806300c4071403380662c5a331c6b70d05022e0458b22879f198c5924015802a0f3a437c0b1122d0a1600a828488870a0c22148158e8e1d1440a45bd8b7a2ca205bc0b7164512de44284b686af0d5c58a414382f2050a278c4f1164d160649b8b1a8787160459343b587862c6a140c3b51655097e140825e88ab115459446df90de2caa26dc6df164d11e623c8b1686ff136c58a427f86fe2caa12dc25b04fd185e2d487470c2d23ae03e8e4a82cf059c58b47ed817e0d8227ccb190f7e13e2311c2e512361fb203ecb190806002c03e8d8f05ca37041d3455181ee141a03ecd83163a37043df83a70c46154439d807d01ee0b2c6648cb30fb617441638af10d7a1aec5948d83165606b4475885b164523ae16989ad01e2221447547ad9b2e150c44946238016364417245b38806360c0058d8f05c915466cb800b0b860b942a18d831b1d0f3e1e786228a3314644fa43a596362a742d9410980a6042210dcb1b153a212c2a881e483af086c1d287ac80d301a40eb482b8b7620aa341ca9d0fb21a0a3e5cb1b153a2052003c7cb000d1dc63b88b1a92d321944d041518c52110433282c10add050e0a1815107a615b24b2c9cb091d1bde75986f692bb031c05987d90d320f6a4abc0450abd13c626484f0929f2f0416349478582118446745d59d3e2c8c2dd85d481f303e44624943877e09ba315c73b0fb618aa414c4eb08751e863d089608ffb1ff44148b2a927f24fc58e45818d3213ba250c4b10fee0f14250455792c2155c446858080c70234031493f80861a2c58d416d82da2c8a49dc87f0dcf0bb4399894888e32c8c0b6873e82bb2c6c02b847102b9178e58b85e30b521b9a434cadb10d1206e78b8f1d15ea0bea1e1c05707851d360af86990e17206c3a64091962a177404844db8e16136a49bc84b178e16ca49ac09909b124a623580430cf60c24591465599be337408e865505fd1aae228844b164a2c643e686aa924f3b144c38ec687971f841e54925843200220b6c38b02d9248e2a387e712290ffe2a383fe923f2c643e18b1c88fb007423e491d9636352c2a988f09237101c20b4279889a09e2406c80d164d1ac64ab8b1a89370854358437f89362e7c1bf408b86ca022c0f1484d89762ac43fd447389aa126a1cdc4730735166e2cd8b28879b005c0088b2b079a0c4a2e7c83d153a21321dac4ad076a12722e5c5cb0b9e2234736479f8f3e2c5a105cdb90416368a360c547153a1b043338917939e20e444288c48ee32a743b842e785960b9a48ac5af07ff275431a40ed8f82164456083fe81af035c07644f78d8213da3d2c00f002e1cfa0aecb1b02ba1e92481c1d306090aee011801d05762c8a480cd83035a362c6e08d971b3e24844a48db491e7047409189690a2523c66aa89628bc32c5c2f089e303c123be6e084168abb157459246b18d622692423cb23017e1ee23e3c2870ae115ce3ee86d688df2c8c23789af0ae509fe011801d04fd1e26160846316361adc2da422f908e2c920ccc7c7033208bc0af82c10f11239658e87df08ed226e4d6878c9127368c6dc489182462522204cb2b06021022445c86508d90f6e35b83da90fb18f458c4879906627e2187c733061d219e5918301096210ca42fc3370c4d20de4d688278b22184240ec9ab13460eba40bc62d14b1204e48383ec87df0efc16083ef0b290fc61df815f07e2164a023c047101b18b401d427f86ca090c13f4425884a2caa18bcb2b062d1f5e59584c906b1040e08185a48fa7276c04a431796520c5c23a40f981f2233a3d9c80f03c9132e59584cb06b11eb6239800882db2c8c04684b102d915762ae8bc50acd1d76235875c8d2b1a5458f47a996460d9421941679636151c0b34789901a2c6a3c2c2c1087d1e0608e86f112860182027c19d009d110e225846b0885104e4098b28881b0a0c4298b1b08d6286458c4117822e1034209879a8eff028404f876b962e1f7c2f486e68dc302a40558453910a271c46240bd8dc2114a044cb23011202f2153c139054e04040f244f98d0a13e2307c9610c1e39da22ac28308a90f2e798860b07951d4666385311961070e46281c311991cbe2a38634871f21841c7431f863e2c8a38ccb1713aa099a05bc0b708de26240f242b7964e11841e282b684bf08fc12f44258992109237fc78502761df237ccb170bd2273c09c46f59652112c5044663889a198a29ccb1b0a721c5419746df94e2272236ec5a712de259a368cb290516114a367cb2715b620f42cb46cd962e16bc4e587db0bd21562187c6f1061e018201dc9fb164d00c601d80310c9d) (q (ReplayFast.packedGroup 6 0x3b2c75c8eb311fa2b6c19e839f028202dc56781cf0a3d050637f846f0aea1fbc25982908063193c018801b0c0e0fa4210887f1e5214ac46587a10bee3a9c75f82e90a8e0afc0a08b16822b2c9458f844b07722c7458d87d915ea2f0457884ad068a08cc1f384b90e9606f40e08849022a2c5c3b844b9895a1fea0a0ccc9028112ce2598ac8855f2c942dd84ad163e0ee458e817b16362c640148025005605f459182af09722c542ee87d90d5a1fdc0c387fa8813101c3458d82830b154c4ac8184828f2c940a38b23120a2c9c58e8af508110c763f2831c830b154c6e0868b030924460fb856a828f2c7457a8d39163205ec49289050b760094015817d028e25aa1e5cebd0bee3b3c4058811079506166c1818c828f1454127891d0a5a2c6c2a98d4b19660b9c4ac819f00160b946e0841705c2392c3918b15164a0abc74e842f163e3dd459383b9163a251c72f88731dae1a2c4888d83095a06340a38e5305f239a44bb89611d4e3d240c2496b962a2c941578e9d163e392c1dc89471cbe3dd476b8dc11a72093c58c891d0a5a2c6c2a98d4b19660b9c4ac819f082e21cc00582e505c21c8c2178b25164e0eb47958f19163a244425681471e9225124a3cb25163e16fc59348bf917e23041ca4925963a2bd42ee8b19120a2c940bd8b1b0dbe1d2c3ec8848920b2bc458e45d59632154c6e08d390d160ab22ddcb1d15e22caa174c5bb0baa3b4417482cf07951ee628a8eb31d711c0e41c80f88af30234381432386521ee41918b15011e0e343e0857891eb1eb46c184069193394c49048278f82209a162c0590589110e1dc844283671adc488414185ce255443f8e5f0b3a1954136400f801e06cc0a0489d9caa14aa415c909120a12522eac82b0ba921d630a89a090872c5c4e585e90a6b1f6c421417d82fa14d458d4849913a2c7240dcf3914f23cea3cac795163d1b164fb84db0be5199e165891d1a7518ee4d889548b33352c4b54597861e255229fc9771196136e4468e68893b1e0c0988618829305243428b250956220213cc279163d126659581ad0dbd0f8659180f109ad0e96593859709b621d2165c2cb12c6232442482e6862f092c2cc421b83ca18b447a404f809e2c6a0c6c97b0ad6246c0b7c1f71319052e69c80e2809f0dbc1b5804e825b34e429341298fee2c741f08a47147a27c44f783bf025218c40f38b2916560f5c0098017048e199a094cdc113e227cc58e87bd07ea360c1f080bd1cbe0c5c76b83a51e922ca44f78f75165629145238a41147a0efc0968129026a127458d8d4b0436100c0d6839f0462147c2d087d91d663324264896b04ae101c16e830111de2c8c74e8b1f10a6061c0b7856f163234e43e1879302c207942a98b1519660ab42ef872b0476395421789dd1cd217d44bb89611d7a3a9c3098eb910223b2c17583a305c6206c50386f5029606344c98997128d086e58d83a513e227cc58e87bd165227bc5238a3d077e1b7c3eb87fb164612ec4298b19163604b42d087d9043611dc2d8881f07021b5411743f589320fd41f089ef077e1fdc24ec1eb0a7d126658d868b16310fd64f989f107ea18c41f089ef077e1fdc0f38b29165611b40bc83d687eb1f2c58e43e18fee0f8459189ef16560efc264830104ad0f864f78b2b077e0f8426487f704ad0f864f78b2b099227bc5948b1f05120efc3fb889713de0efc59483a5163e291c14482870932262431887f7093a2cac188897d16360b440968bed163a1f642d086c504de0fd42b683e116322c7458d86b708ee086c1c0863a8d8b2c7458d8b2b0d8a2c64163827707021c1436a896f124926264f78b2b16522c7c14483110fee02a44f78b2b13e627c458e87cb12fb2ca4231867a8ccf02a458d8667131d12664f989f10f7a2c7216dcb1b033a1e9a168c89713b502f659480bd05062c7a162c057091902f61628b230fee2ca42308317074a27bc5958a45148e27cc51e89f117da0efc05e8b19163a010c58d87d908ca12342b780590f9602842d081e509920e741328499103e162416d82d0858b0b144f787f7077e1f5a162c3a513de2cac0508317058a16b431881e70e7e046458f489d8f8611da08fc4c904ca047a162c4c9073a09941624317962e0c5c31885a9074914fe59584c91652091c1858256862f1fdc18b44a18602132439f84a0862f2c5c4e78b1712fa2c7418b86bd16310c5e51e89f3148a22744f78017148e2c7459480130a7e1bf418b489d8152221444e497d93de0efc0f383d6832317643e1819092f32cac264843080f301e458c4925903e08ba383c58f12fa25e40f2455b86160c3437e86b116390e961d28b1c8a131a141e743f385ce25521d2cb1f13de2cac26489890ab627c44f987bd07e62ca45238a3d17da0efc3fb84250fae09bc24e888f0ffa2c8c36284bb1632263c3188281074a20543ec87070a1209da1d0c3a11249263e2a287d9091926262ad83f313de0efc58d8b1f0fee223e5948b2b079a1094137830d0df9210644782988efb09bc58f455b8ab62c6c1f989ef077e1fdc5948b2b0992225c0bd826f163d1c464e3890f12cd156e3a589ef1656291c52081ad13110fce3fb83f31652118c58d8a47148227bc5958b1d0e961f642ad43f39652118c58d83f313de291c4f98a3d13e22fb41df89b506b2127459184bb12122c7442987bd0fb2) (ReplayFast.packedGroup 6 0x2c6474f88a31cee230c72f8e4b07ce150c6cb84090df6353400585c3163e2ca46e083a70bbe10bc39d82ef08363dd444482c104de0ee41e88f49128619ec59184351dae05242098f171e920b041778b290e76222476b8e4b163e2c9c144859b1a72069c12783211d6614b42fa87ad1016105c4bf80d70d8d104e74f88a31cee230c72f8e4b0a86365c00585c3074e177c2178f751e2e2c8c21a8b1f03be188439f808510ce0dac1b7834300c23acc2fa880b12fe20447678ebd01ae105c3d6868312c6355407b855119621204663440985de1f0439d894e81f30ee422181a10f0a03e21f3cb291646106c0de432181c61d44165431d8a6224d217dc5431409069e58c86790e762c9456d87a30cee1a8c0d381e50c5a203c2ae42ef8e7600ca0eec1dd11d90aa62d38618850b258447d41898aba12ec0c440d79146230c06b427b96460e2c0418190826303740988577011e0aa212dc6f10a2507ee73482ee8193394c06441d992b21e0428341ab9abe35840d58124839325644bd41c183b22cda0d3cb190ca614420b9c53b162e14c4098c0dd04f5043e07580db0ac5041606981c8819324dc29f40378c120c72019cb1f00661c043da8af11656219457a8675164a267459488a90bba087402c88ad006e222c1e2878702f60f5a01bcb270cfa05cc442403596463a7c2cf403380662bc459540338fb62bc46e087b515ea1c046a6800b1a723324071868305ca26c40e08b2306023a7c10e8b1f1c960e9c3e8810500662ca40bd83c7094100ce33687ad082e1c8c217805916522bd45788b1f02f605e45b88035164a2c64593863d1dae3c5c59181491c963dd45758aef1a7233240718b171e920c0421a85dd0066016457a8af1163e2ca40bc8035164a2c64593863d16e22c8c0a48aef06021a2401b8e5f118622ec141803b077e27c450582850eb221ac37e403795ea2bc458f8b2902f200d47258b23060221cc0648b23086a17dc78b8b2902f62bc47ba8af51e920e3476b880b12fe20447678ebd1d6618841a18195006e219a019c10f1cbe230445388c311760e7414189a100662c9c4a98305043e1d6401d83bf034d00ce75985f5101625fc4088ecf1d7a03244908e530e3a2564176829d006612c40fd808a821f392c58f8b2306022c6443980c9164610d42fb8b25164e18f478b8f751e922ca42ee8ed7101625fc4088ecf1d7a3acc4e389a1021e0c12082c1c11d3e37043808d4d001634e466480e30d060b9472583a716322c8c1808b2915ea2bc458f829f043a0f9c592866d0f5a105c391842f029226c402c81051b822bc43da8aeb15de2bd476b87c1164a209478b8b270fa2002c34182e51c960e9c58f8f751e922c8c21a8e9f16320e344d386890cda1eb420b8723085e0fa472f8873064217dc405897f10223b3c75e8eb30f462b6c41e8131077e18c4137875905822a04367857313fa102459b4105820a0a7c5938b2910e6248472f8e5307d21c7443d8a6304b62562082c0c9164610d42fb829f164e2c64592863d1e2e2ca47ba8f490bba3b5c405897f10223b3c75e8eb3138e268418281e7021d00de04286fc806b2ca459183010956111420e85bd006e00d4082843283c734e40718b1912b20bec28382ed053a001408e81e2821f1884087835106861944433808f0061096e12d830e819334e466480e31d3e2c6419082e9019232c2204c6910e0d04c6098803a87d32ca446188bb08d618e401d43e796522c8c18083b90826107414482870e7d0bbe7258b1f19922c5c69c8b1912c2183c73a8e770caa14bc17788e1061d0d16591830112b23584176829d09621b2c1b283230486022a190ce4b163e3a7c190417382e60ce63bb87750af50c864bb853f1cea39dc72988e10e3a0bee4ac829b061d04c65938059058222dc549813111aa164a174ce4b163e33240718b170a7e25dc72986550a0e1c7214fcb29078a0a7a082c335068204120e0c2e916322ca42ee89ad052a16443e081c116522c7c57a8675050e2bc4144814083832c9456086850eb62bd45778aeb15e227643b2876110820c6c40f82fb02f605e41eb8b270382297c4198a9311a6162217dcb2906362c9417d8b29078a118c3be42fb964e192c41982be85d32bc459542bf8d7215ea157c7fd13410a5606e80db104d072606d81c881af39dc72f89a88193032406b41f983f212f2148cb2b09920f1424f427b81b60ce2122c287085a187a119cb271cee23a444c8acf0af507be1268b9f0879073e591824909560ca20e0c1c1164d07261c9827a83831d9414c88330af506f60d6885a83232c8c12484ab064105460e481ee828f26b430a829a828325bc59541158a4e21fc7258b1f0b3a170413640b78fbe1e7a018c0ab015a0642015c3b9078a252c5924025855e05ec0a385bb00520094015817d163234e4127891d16362c743ec8b25095a2c7c22583b91a962bd45788aeb178218cc7a481510582119412a81150ff62c6469c824f0a5a102400582e51b82105c1708e4b0e462c7c59282491d3a10bc12281611eea1a2c6c18b1d0fb212b478c85530e9606b40c388491b2e083465982e7030a2554729893700622c7c59282491d3a092c0b08f750d322c643458b1d0fb23c6430a82951cea3b5c4bb85f7101602dc7258e5312c2151c2ea852a816f3a9c75f8ecf10221f8417d8f1d0746))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5476b8cb301ee33240a5852d1e523dd42a18f490a521fec35c8629087e0a1c22e846912e21edc2e281cd0962124478b8e9d0ada09a40af8232843f1a143df8af10e762b040f5858704e213644ec875b0b8a20cc3b187670ed2192c44482be818b20f456d86dd0c5a236c22d88a30d22031205cc4d907a602e4040c0810fd507e639d87bf0d0a253c3b1875a83eb2c9c0f1cb29163e0a7c58c86850f7e05ec0be83c508c625f458a868b100e2c5c0b9855f14160a1c19b87e901021faa0c8c535162d01ae03580eb01b62c8c58f8b1503222ca429d8b170a620c7458c87bf0d0a043c2d2845102fa199421f830115e209120c9cb2901b603ac235828316321efc342810f0b4a05f42cd41919652150c6cb806b01d6358406e8cdf016602d43c980db03223a7c5918b15163e23ac7258cb301ee2c6469c87bf0d0a0b2c08785a50a5a114437d817d0f5a353414f875d05ce397c4ac853b0bbe367c58b8cc9085e2814297887312b625dc7298e6912c23a9c75f85610bf6058c7a484390f0a3b5c40882eb01ae1bdc1d185f115e23dd206bc83d0e4d01ae0358b2915e206f459140cf853a04aa035cb2316522c5458f821f03222c6431e873b0a8632cc07b8d39059614b43d68d971646064c21a83011d663d245948b15163e0e2c74f88eb1c9617a42a085470c561f6c4038d4d0c5a033c17383e915e23dd420e8f1703ea0efc1e98163198e078c6cf85cd140a10bc2fa806b066e3b5c0f5880b03c225fc41c8811101a3b3c06b8ebc80d72c8c1808b29083a0eec1df862d16460c0459484d508fe131446d845b058209340af859b088e113c03581f8843f2c5c298848115e22c8c18084b1104107e62ae824b108d07d659184b10ff5064e5788b29164606f40c88b190d0a2ca458a8b1f1646064c58b816315e22c8c25887fa83272b6c39d89c7165217a42a085af0c561f6c40389030c5a033c28683e90dc600ec0c78451089621442ae83bf1099058e298825280771f6c577873b107a2b6c2d789030a1a21a44b981930076219435a8aeb02c500ee01d8628834f063c434419196522c7c593829f02f625f45918b15100e2c5c24083c703bd05ce069839304f9059639d85a70f1e12720b1ca930bc904f647e8964826b32cc1658b150e56141c6e0871c826319042ac410b963234e4378863a820b1cec00385dd05de033c58f40f996460c0400384c916520f1420d8256819f18bc14f40c189aa1bfa049c5571d4d011e160846b119d00ee1f7843a801715140fa4007800e106c595400795ea177400389ad052a164459387c10076273c4e688b3138622f402380d90df6002c5948b1f15e219d414382890281002e5928ac101822c940768b27005e2b042ee89ad052a036439d85910f822bac005857f16320794342881f0eb608bc54086d6808f0bbc3e0873b129d00ee0038b2915e217744d682950b222c7c59387c10076036402389ad0bba0ee433a81a1050e0a241578092808f2c9456080ed019e2c9c592802f1582219445688a9008e241c2bf880d03ca19bc40f85091631033e4d080c1920e03c4318816306322762023c8ad01b22c9c44281650c62058c500403b85de1f0439d894e8017177459387c10c62194c0b2810507f20edc41b400795ea0bbc59483e70e7622242a18d971d3e2c8c76b8e4b163e10d400585c3000e03ac06d853b10ae1aac6648551029614b43d685c90076271c4608eb31cbe177c21785f508363dd40238f17101612f44088ecf1d7a25dc4398dc1082d00ee01d83e70a86365c204800b0b86392c003853b199215440a5852d0f5a172458f8b2901d6036c3558857164610d417787c10e76222474f85dd1dae106c7ba80471e2e370420b8723085e03040f585830f4605cc75984d90bea10344058e5f03f103065938b1f16321aec32988850e0611ac1418828808f036c59183010bba1f042558249088a04c4191838b066a0d040c880c1019e042a01dc3e708121bec6a68007163e2ca407580db0d560bbc39d88891dae0b0445e88b70ce619ec7a480f9050e0a2420d8dc10825001e1f385431b2e002c2e18b23086a0c045948e9f1dae392c58f841b1eea3d2400389cf138e227c4608cc91d6639dc72f8551029614b43d685c90bbe10bc2fa803b077219d41438289012500ee78b880b12fe20447678ebd12ee21cc6e08416800f2c6421e82ef163e2ca41f3840901b21bec0d3841b0f821cec2ee8aef15d6108478b8b251b823d247ba8d4d16460c044448b2702921aec01d80d9164e229c23583e91286297c31683b70532162c28181a3141e168409e81e10a162654308821f0d96001a01dc03b008e0efc12b84d50cee110c0578e5f1b2e2c9c0f287931066233c46e88df0bca04d421640478b0602bc592873b0bba2c9c3e088e3053227640d18ab90b52168409a828f11b607944d085551796269c164835f1046197a01dc14915d62bbc180873b0bba2c9c3e0863103c2238c0008839053212c4406803b008e162c28183b7141e142c4ca88050a621edc39f882088871e3c2d081a2887b2c7c59483e708121bec20d84211e2e2c946e08f491eea35346cb8895116221844ce8e771cbe2c64216cb270946150c00585c30bba3b5c7258b1f1e52194c3d188551992154469c814b136214b41a2837a88432c8c18083b90cea0a1c1448092834f) (q (ReplayFast.packedGroup 6 0x5020a3c7f716522c7c595804f162e14c433a82870281047e2cb887e821f0aac40d848a8123041401d40899b2e108a02ac68f07b5013e5788b2b009e2ca457a8b27078a2c7c14f897d02f60f5a027c04f15e22caa027c04f0d162c62027cb151632047c0f48dc1009e353458c811f162a1fdc7a48af1196203dc29480890a5a0b945948b1f1dae015404785910b16392c1d3810e80ab0c0421a8b2509463c5c7ba8cb101ee14a429682e51cbe2c542ee87c11b823acc2588e4b05220e9c79480911d3e06f40a38e9f06020a447948cb101ee14a429682e5074e10d478b8f751cbe2c5475981bd0f5a105c3918873043e10bc38e80d912ee006400d802101160c3c1018959081601520a3c7ad19be0d4c20b838d028e1c8c439821f023610bc38e806101b225644bb82c305fe18ac66441e996461644048410f9d3e0c047ba8e5f096206f443382910f5a0dbc20b82ff0e4621cc217810e81232c9431e873b0d0a2c542ee87c1135a0244560802f04c600c43ad81e10c9609c436981f883b3078432987f2823f1fdc5788b29163e19d4144828702810276348835e80ab144c66482c2809f013c3458b18809f013c5788b2a809f08e47a48b291632010c74f8b23196203dc2948d4d011214b41728b151b822bc47ba87f7163e0a0c69c82e7009e201c58b8cc91c9607641d3819f082e1c8c2178ed704921c7406480d9078e047c123404f9962353458c8239162a17743fb8b1f1a720b9c594846b05062bc47ba873b1e92010c591830101121f046e0826f053e10ec227844704821f6c4a78345009e091426681e8809f2ca422787f716460c04235839b048a13340278361013a01540f64241965232c46a68d3905ce010c5918e9f01ee14a4044852d05ca2c5458b8cc903b2067c20b82e11dae090424d85cb085e03640648e4a848332c407b8d4d011214b458a8d3905ce33240ec819f0a520b9420b82e1162e0e74594844f00862c8c1808e9f07360ed40ce87af1c961c74391824084930c0426683dc80ab015426c424596463a7c65880f7011214b40cf852905ca105c1708e4b0e4610bc38e80c91dae0362120c0c9085e036211ccaf116322ca40218b2304820ee418087f7083a0a3439f41c78de21ccc0e3420f9a720b9a0f4c20f042e07a43f6422f9d66184c75e87cf09b623ea105c4f5124e082a10fc5cb031e10bc1e540379cbe394c7348eb30e4621cc0c7842f1d7a3c5c75985f91016141478b8b250032064c27e803684171c6c39040378dd600da0fac7db0bc1078e72a8e690f41073e6d6879d1b55008601180210f29064e05980b50f25006e06680d10f25006600c801b0f29063e72580c8821f25dc06c403b80162bc4595400b801606b401d40d99e2e3acc21a8984818b002c0d6803a811334e4165403b818a14ec0628089164e18ac01d8807164e18b41f48b1e811303145948807001600ec361847480770314005874b162a14ec2a08bb11632064c5938af10c7a071459180890e722c7c3ed8adb0a1a240c41e85af12ce063c0d1863d038a18ac31686851652201c01d810f08a20f3c2b3875504710226062854103262c645788d3900162c7c593863d038a2c8c180862b1cbe2c5404480d91c95071e3e4806081b33acc59184351d3e150c65980f7059614b410585291b2e170c06c82e10bbe10bc2fa8b1510e625dc75e8ecf1dae2c8c1808f751e922044175897f0f4a03aa0e2c2d3005e07820c9c00b018a201c2368b29035e06c440c408996460e2c17f81c70111031600581ad163e2ca40628b1500162c5c29884b502e5031658f80c5162a002c58b8b290a622c54591830108e105ce59181af061211c2093c3710865043e5918301088a0d0c0e740eb84f616f2062cb1f01d608a447e89c716321efc58b8b2900162c5429880c5162a2c5c59483c512fa14c4264831115e2095a062cb270c7a00bc0f0865301a614dc3cb80c5077e18a4143873e81d72c7c58a8b170e56332465980f7029634e42838e5f0a86365c294852d05ca3d24594800b0a623b5c0758b29162e2c542988b2912fa0f1457883d681d72c9c79484a315e23dd40e281af036206fc6e083370b7a136478b8629073239d4725837a81b7260c2c440d98a5a082c47740819e723cec155875314f21902035c8111eea1aba005c00b0a76002c0758d6101ba337c05980b50f26036c0358b15163e23ac7258cb301ee2c5c664814b0a5a05cc58c8d3901021efc3428507021e16945948f490326067c22880d90df613ac35d8531005e397c6a681e10bbe143c0f582fb09b221cc31487851b8227dc06b81271dae394c7348af112c223ec7ba85c5130105ce0058b1f01d6036c593808196321efc2d284eb053d002e03581f5005e002c2a082d303c218f458c400b83c61cec0fa8b2900d62b0458f802f16321efc342863d0f7a002c47e822915b620f44e383e50ca61b7406281730c5a0efc2af87970c522a04543896913462bbc36b875b1256253c2c787d10691002e58c87bf00d607d40178b1516522c7c58b853103c6087c005865302e61e5c05c8629050e08bc0bc86fd0fd20202117cb1500d62ca439d8b17163e14c458c87bf0d0a02e40fa802f03c6087c329800b02e6157c5438a810f2e3acc0218e5f199232cc0a5872b1a72141c57884a31c9637044a78aef0fa20ff410e8b171652) (ReplayFast.packedGroup 6 0x2caa04dc94f1639026648385d6812313441d040838d020272022c1af028500de01b8404807705f44a140378596141a01ac5d903b100ce21785f680172ca405287f7001600cc593829f163d002e57a8033163e002c2988179164e0f1457883d6801702940078b17139602e43fb8105001500ce0198035006e2c7c01d8b1915e22cac14187f70cad00ee58f828315e22cac04880bd163201140078af116562c7c0218b2302320e2c29883c5050611ac0bc86fd0612020c13d803b089a18ca01dcadb16321a143df80fd0076297c51b817105320aa2048c7f708e901165788b2b163e2c640218b230232026437e868b02b900de0198b190086003c58b89cb15e22cac05c87f701f2002a01ac035006e1fdc58c8033001e2b6c02b8b1f0a62010c591838b0d0a1efc141846b15e22cac137859b08aa24a41df831d09b20594041803b14be04440b8403b8312159201bc7f7163e00cc403800f15e22cac58c8043006a05e439d88890a622c8c18480d90c7a2f0401b8b1f163214c459184eb05060efc21584d903d62c7c1c588850076087402b82bd0136194201dc2b105660114125822b096d00de0e88b1f047a13fa01ac00f15e22cac58b89cb0fee024405c403396321fdc5788b2b163e00d423183c500661d2c4474033801e2bc45958b1f006a0a7c275817b078a118c4be83f50f7e20f44e38889020200cc080800f15e22cac14f84eb078a25f41fa8685107a271c47e802f091e26b401d88c5145e292c42c85690c521ef419b81eb03c208ac022803680672c8c1c5830901d600cc46688c5153228bc3e880c5050e074208ac6f1022903163428a0b12ae15942ae8ab9157e092c34d82b4806700cc062410195e22cac1e28865026a04040074135964618f444281eb0f32091a05ccb170bd2099a01bc63d107a271c578810103ae0f6446681c303ce1c6457780b8806b1cec58f81970a621cac69c824f028e32cc165852d01b23ca47a4800f107a271c72f8af11eea2cac2518e4b00fa3b5c01b8cc90a0e067c0e285ef0d7a218c37085cf04561a1c46681c315323534022867b006a003c4e381c5107a03643708a9910c6233434385ef0d7a145c0cb86850f7e2bc458f81cd16462b0447e878d15d6066c56d854f0eb624ac4a7877912cd00d60b181350e4621cc72986c501722c8c18480eb1e2e370401a40b98d0a1efc4e38b2b158223f43c6874f15d6066c36b875b011e0f8c0df81cb01721fea0e2c147006e065c65980d91e52003c41e89c715e23dd459584a303a62c7c0cb85310d0a003c41e89c715e22cac43288610cea2b6c31e81010f7a22141828b2303d609842d6838b09b2023c4b3862906020dc40e241d38d0e231454e8d4d03b6003c5788b1f039a2c8c017863d03a5076e31e81d71646392c58f807d1a720b2c3958cc90a0e093c296819f02c61c8c74f842f0cf614c47a48ed7061203ac78b8dc1006b3a7c72f8e4b1a72093c165852d033e058c4398d970e3a0ba472981fb0069075e01781d3845207820e2c3270866092c25d83ce820318f416a4037832e0364007883d138e2bc458f85e915de00dc35e88630a661a1c46681c30202003c57785e90f7e20f44e388fd027a2bac0cd81d7058d040659181cd0fb616bc0d18aeb108100de007868503b62c7c06c81970202003c2f480370c62243c34e85ab038a1f6c3ab4037963e0e2c0078aef0bd20364342883d138e2bc459588650cea07140e989030fb616bc01b8869110a1cd431a81a306020dc40db808f15d61d543c58327081e0c5a0edcb23005e13943a186310ca61a5c2b441d78faa18940ee899e8203003c57785e9107a271c5788687119a073448187db0b5e259431a81a303b6040442041cd8a622cac33d8309063a12c435441c595e22cac0d6885a832f003c06c8b170bd21c620a3c0d9028e2c7a081c5210205051e2ee800f107a271c5788b2b0f46099c31e88850a621a1c44d81470cf62c8c0f0830506121c7c33f857882c7365c2a18986828f1af43f940d9800e00ea040c2ab103609cc040400f95e2003a027c6fd053d003e0278b1f0fee003c0a38b2a809f2c7c3fb8b291656003c1e284c9009e2c5c29883d7112e03643fd4147900e0a7a06cc1cd06c5003e594800f165607140de8b22801f37040b18cc70aa22c643458d4d029614b43d684170e76003c3ed85e90f7e253c7a48b2b0fee051c0e28e9f16462c7c4758f751dae34e44d883450e3a172c21780d90192392a0b1cb29038a2c8c3fb804f163e14c40cb8b2a822314c4591830108d60a0c02b839d02aa103421d83d102c6136422784470fd2122424280830136075c219836d06d204420e2cb19164e051c592800f006f18f43ed873b0f7e253c35e81c4801f2ca458f8b2b009e2c5c01b85310fee06b40f480b90afa0c2c3fd81cd001d07b6329894e83d32cac0d680b9026500de5948b1f1656013c58b85310fee00dc59181978f6e065a01bcdc1199215445948b1f1656013c58b8b190d1635340a5852d0f5a105c76b85310fee2c9c0a38b2509463c5c4758f291eea010c72f8e4b0e4621cc7a487b7032e3a7421780370e3a07a44a2829d12b234e44d841e98de203b44ac8cb306b5065e59584d9060212c431088210e7e06bc1438627047a0cec0cb41478fee051c58f8b2908962cac1dc873b0fb6222421c82870512))) (q (ReplayFast.packedGroup 6 0x68606380d10341062e7a1818a82bb3d040ae42c99e82062a162ce55126d058e7a48162831317cc0c442bf885e062215ec9f70be90ad62f985f4856717cc2fb42ab8aae23ea154c5571d5104c60988b1683af075c58b429585522c9a13ac275162d00560088014837b0b840de40fb882e0b740de40379a7200da035c6ad163a01ac1558b2901f62c6458a87c30fb21adc3fb8b27078a026c3a587d681f72c6c5938b2908c60aac58f83c50fee09bc4be817b07ad02565918b15135a23f42ee80fb012901ae58e8b150fee0aac2ee8b2709920a5458d87d916520f145918af1135a095c4848b190f8611dc345880900d6123c3a688be85632214139429596521fdc5938b1f05560a7c58e817b12fa0f14264831115e2095a0d5c29503c1043e6cb8d391962043c0d581e2806b221401a41159cbe045411442af9962331c13442ab96562bc458e42a995b609ea14cceb3086a1b2214ac69308ad0976759843504b907be0f78f16851f10d445041f583ea2c5a13dcb2714c2235a129c2d904a507e6418826c83c7360c69c8d970a4e2c6449d8436831b063459581f9036206bc5928b1f03c61fdc2de41f9831a2c745948af503f1096e32988850ddd06365788b1c819b32c4134811d1b0632c469c82cb1b162c640c6825b019a071a12dcd83196234e41658d8b16322c54134825b031909d62e887db09d9048e6648cb1024509a66c18d390596362c58c803705be15ac16c8d83031a15ac129c169038d07ee75c80191299048e07b8d83044e071420340059b0633240718d8b1b3e2c5c65881fb0ad6246c00282010246149a126c301011507ee0718d8b19622c546cf856b1236073c0fd42478fe215aa117cb29050619d20f1c7f703c50876113816483c72c6c58c8b29164a078c59583b9162a2c743e185dd10da03aa026c04d08f5078e5788b1c83bb0f5459541bf9b06167401080190f2a08040df41db843a0b120e8cd4b048e2c6a0dfc11d04d905ae58d8161041609d203ac43500ea2c8a087cd8319620b9c4aa81dd162901d60e786070f5501ae58e8af516362c6403580a502d609a458a80750d6e1f0c1f287d9049a2cac59483c516561774264818710560d644d687d280d72c6c03586b7163101ae57a824d16562ca413d83c50992095c1808e9d196203dc6c1822703b2101c0b28d8b00d6365c6cf8d4b1a720b9c58d8b190aa605bc17081bd085e255458a87c304d201d42ee8295021e1b7c78b816b05323cac3fe8ed71cbe370404d8185101227740c789e5037e2c5c66481da821f1d2c147406b849a2cac13d84c916520f1458a82531e2e2c6c0b58269052a0a6479582571e922bac1808e9d135a3b5c2ee8d83196207646c580f7044e101c0b28d4b163234e403a85530f860294173897b02de058417081bd085e2cac1808e9d1d662c6c04d818510121dbc0c782af04ee01ac389810e837f3acc0c4880b1e9239540f1822f1d4e204475c8887043e07440b18161037e1bb47a04299962a177458d8a9d005e205414742958fb22c6a13dcb1b0fb22c9c334854504d22c542ee816b005e200c13d428f90922c6213ec0f112bd09ee58d8b1510922c62139c5dd113509c672f841710e6063c4bb856b039e0be2134c24d162a2c6c5948af50bba2c9459583b90fb221b44248b1884a72cac0d68af50dbd09365788b1c82df28140b7885c849308a42dc4247963234e42a983f2848b078c753424196362a7434c839484732c6c54e854a83bb148c06381da82d72ca458e8b1b162a17740b5874b0fb2212458c416b963a2bd458d8241164e2a7458a8b1d164608e459584b103ba02743fd83bb077e13543ec8699105e20e440a807502d5090658e8b2304722cac258830115ea0a4211ccaf1163908ae59389ef153a2c5c3f38ad5110508a6725826c843f067c30684a31e5507ee289852683df0eb417b41dd965207743a581ef163a2bd40fcc6df164907be0ee87491639009601282b883d32c6c34c8a9d0a8e1f9c1ca41dd96362c6458a8b1d0f861adc3ec809a83b7360c43f88910a31076607b866680db23f403641d18bee1e444058f1d0c1a3cbc7a181d083af273c2e984e683a72ca4223835c8343272c47e880080db2b6c036413194ba296c098837882ff34e416541318b4604c20a2c5e702fd01b641e89c70db900fe3d18510801724e458c8af5163e002c592803f165201b40d083b915e219d414481448343010c3fb8b1f07720684403800f0b5e1f6c39d89cb08960a7c5938aef03a6068a036c06d15e22caa036cb1f16522c5c298800b164a2bc457a8675050e0502016c02d00d9074e5758af50f0a140201fcaf1007d06fe57a8f49037d00fe5958b2306022bd4595800b164a2ca4591841d163e2c9459184ab110200fc592827b0b7907460b181be839b051c14941cb9d72064c4a641c59a72038a035c5f50d92202c03541bf85260bd40a3419b9e3a066a0dece4b0e4506ce171860a833f1f84305419b8fc23cca0cbcebf1da1062675e85f882e33af476841658a520b920b1cf75084d05767ba83aa828f3dd42004143811e153209acaf1165500ae1df802a823305f42ad411183a22caa082c2c103dd040655782d081f3112c1e740eb898e2c7205bc0b7162d03662bc8b22802b0c2c00a40c5815e21ba05ecaf1163902960d98b1a806300c458a409d837a) (q (ReplayFast.packedGroup 6 0x101c07d8417040a202c3048af1013a058c6cb82930d4e051c164888710221b240c7856b0c0e09c47254039996203dc0668b29027e0f4458e800f1b06089c0358b19164a0f14794804b16460c6421a8e9f09463c5c7598b1f1dae06a46e081c11a9a05fc20382dd082e00e437e8d39010a0b9c433836f06d6018419185cb040a202c30481630526051c164888710221b240c7403980960334594813f163a2c640358b250352370465880f7001e360c1138b2306320f140e08d4d02fe101c20b8b1f1dae3ca421a830109623a7c2518f171d6600e41c48d390536046c173806101f60c8c0c78205068900e658f80cd00d62c645928b29027e02f458e81d300962c8c18c83c5035207041dd84c50602239c00784b101de0414214804500a2016c02e8213077a02fc01c405b964a01ac0258b2306322c64594813f078a033458e81a9038235346588d3905ce0efc22d8a5f1b8203dc0078d83044e05fc203841705ba02746cb8b1f1dae3ca413d84351d3e128c78b8eb305f2016c00182ed0fe20c8c4aa85cb10fe08141628e4b101625dc12f86090532097202dcb2500d6012c591831916322ca409f83c5019a2c740d481c11a9a37040078f29077e09ec21a830109623a7c58f81130f52023c1128124808b2ca42148b2309622c7c26c8045010a084c037886700b6067428e8364820b32c40bf8104838301ac58a83c31072041a077cb1f019a01ac594813f017a074c0258b2303520eec2628301096232c40af869902fe041421482db10ce0214410805104b2084c1de8039872e0e0c19482a3052e00e407783b0820b012c0668b29027e2c740358b250352370465880f7001e360c1138407082e2c8c04e8d970d4e2c7c0e983bb098a3b5c1e28f29077e10d41808e9f09463c5c759810511c603ec102880b0c12058c14981470592221c40886c9031e15ac3f8800301a506a65788b1c827f012c59184b10ff62bc458e404596460c042588b29163e111c27180bf072e0e0c090829b0089034e591820103fa0e0c14d40cd80d6012c5918319060212c45928b2916362c6458e8af10d6e027414887fb077e2c6c3ec8699153a13bc4f48839102902663648ed702b9012e58a89ad164a2ca40358b1f005e08ac58e85dd00960efc1e883d3078a2c6431e87c301ba033418c80d303d61614483874712be026419b862d11b61bf422d81050eea21640d482c6819b01ac02583bf16520f1458c8b25005e2c7431e80dd036a2c540838d4d06b63324794822b1b8232c407b800f1b06089c57884a31e2e3acc74e8d390596101c07d841705ce03340c782bf0d920b3c30481630526051c16488871dae2042069c06b164a00bc31e80dd162a1f0c2ee89ad006a07840698031027e250415741b5964a0584041827b00e22b645438a8107f904967598cb101ee360c1138d390596101c07d841719920b9c066818f057e01ac59284a31e2e1b24167860902c60a4c0a382c9110e3b5c40841078f8617742ed880301d5012e58f822b163a370465880f7001e360c113806b164a2bc401780bd09463c5c7598b290ff612c425384a91d3a2c641ad863d199203740da830d06163b5c37e829f04de3ca422e8469024a071420380fb082e09a40c782bf101618240b18293028e0b2444388110d923b14375837506620cb40258106836b01ac592802f163a2c6431e80dd15e21fec258835706b6332474e84a9094e276c11584b51b8232c407b800f1b06087405e8eb31652109409984951e52365c26a84c50246105c0de8d39000a063c15f82af021e353454e8234821f34e46cb8d8300d62c942518f171d6632c458a810f039a3ae40cb82cf0c12058c14981470592221c4ef81b51d8a3b1c1be807506ee16e44c581c703810abe592822d04f6079206ecb150f8617744d68521090e16dc06e803484fb200c13e81e0846b2c544d6806b005e177415783570bb6275c35b863101e220cc2c284cf13fe08d21abcb150bba26b42c68031100a054c1f042af962a1f0c2908357090e194a115cb25162a2c742ee806b005e2c6c54e88150fb2212458c40bd96520d745918b17162a2c7405e809d09621fec1df8dc1196203dc31f8cc7038a14b41ac800f1b06101c20b830105220b7421a8e9f164a3acc58f82750456022c6a682af0b9608140f18f29086a01ac59284a31e2e3acc16289770d920b3c30481630526051c16488871dae20421aecb1716322c9458e835b80d600bc58a863d10261c32022c5eb008a09321accb1700d62c640f4422b962e1f9c58a85d300d6273c54e822b08e6220a0e0c8f3045105d60ba81c086a720441a0c8870591097612e8340868b0a640aec80b102205720f7c1ef1e31067e395806a82bb221c0cf815c8683221c0ae42498f22130c03a8248864f0be445a4323839224444c6891a863b008400c82008633135456a83ba862f3acc21a82b50a920af2171c6c9051e145417142fb9216171a101c9c70b9d022e01080190f26080c04542b59cbe0ad417bce4b0de50ba672f895105d10ace3a0830484bf2274049424587820c2c12f4225962a174c112418985661cdc0c441cd9cbe09120aec2c902ba073217ac0f113c90ba672582aa85cb392c15442e39d3e253216fc435056508d658c8705046a079216ac1c902dd06ae40181aa85a70c0414840978616025a168caf51639) (ReplayFast.packedGroup 6 0xfc72f8b1d1c9621cc0358af116362ca458f805d007e2c5400287a300d62c7458c863d110a150c7258cb11a7235341738b1b1b820b2c72f8b29077e0f1402b80070de600d42b5890b0cba030c48c405d80de0a7c4be817b0612188402e811080f32bc4595406f807e2c5400287a300d62c6431e88850f9a271c41e8b29163e001c01a83550d0e242c4f8865d04de0a540f2817d0205015e002806b15e2128c59483bf078a0a5479487931dae057201fcb19165201e458e8af1163217f40e08b1f16520a0c002806b162a05240e98b1b045e05542358b25043a114404c805700de00fc58e8b2915e2027201fcadb0b4e18f439d878f0d4612743da842b02f600fc000811080f324fc591406f81322ca410e84510bfa2c7c0e081d3163608bc592846b05062c640a48b1d15de2f0458a87cd000a01ac0378b1d15e20274594406f95b61e8c03c852101fa047c03784f902fa286407f872d0f4e20ec10f837e80f32c7439d8b15000a1e8c0358adb165211445928aef15d62f0458c85fd163e18b403c87b50076194c33b87b30ab901e60358b250c5a2c7439d8b190c7a2c5400287a3165211440e08b1f02921f3403c8759007e026c31883050fa21a542ae8ab9101e05dc0f28729069a2cdc4d389a0843f1a241f8409983a62c6c58e8bc10bfa07040028b1713962c7c04c8807053d087658e81c1163e2ca42fe81d3163611ac1418af1087605ec31084b1096a0554184862907a21bf40428433068600120e9c68b1631070658e8af11655066e5928f170dda0702085cf17164a397c0c786c910221bcc4a68eb90f22066c10f81630216065a0e5c2c512ee227412f82df051e072a048c45f0121048e13b8a97024506ce26f84670c6d056e58e800b16321a2c58d4117819206ca084cb17073a0c2c59382b70e16045c0ad83110fd204220d9c6f30d9225344088eb9036506a636488111e56074c4438f390351084e5938f2b075a07020fdcb1d10a627120d4c21f0351076e76b881083671e440d941d39e562c9c3648811110e18340b18197028e0b240c58f3b0dda1ba420c8326820b0a6408241b385d61cf40d981a88397202c40881c18c12221c0d4c163035106d64e388fd091d06a61648147032f17f414941159c96397c3798eb31e562c9c74e8b1f080e105c07d818f057e04144058811110e18340b18293028e0b240c58f391e761bb43748419022904163798eb3020905764bb894d05be0a3c0ae417182fa026a09fc631096d04b64a8825f11fe2532092cb1b02c21c84486412384161a342da853d02c103a619e864701d1043e594844708b21102082c105016a043a08fc5210d5504563d58326821f3acc74e8b230d9205c40fd86ea8217051c164818b09463cac3744097850e025a067c0cf162d041674e80c90de63a7459186c902e2072c0b040f993620c8a06ec0dd165103be58b89cf13c1037623086d081a71f3450140cf821a076c24140cd9d6610d449840bf91421ee40cb40bd998e34e44d8810b198e2c5c4aa80cf0259029e0a582cb199227946594099800a2c54003826680df2c6429086a480bb08f41fb87c680971a145608b2900d62c7c40f831b008b03e43144005800a2cac5788b1c8073397c4ee82b48037008400d831d023d003e164818b03de1ba2002c7f71652001400780390dbe2bc458e4039963e06c40d785bc801f2c6458f8b29000a112c1dc8b151636003c3a581b1035e0cdc58e86450bba1f0c4e0400f9652001436f8af1163900160028b23086a3a7c65880f700722c74022800f1b06089c58a85dd035a365c6e08b290e9601ac59284a31e2e3acc58c87c301d635340bf88f505ba1a9c20b804b078a124c7948ed71a720b9c02d85cb040a202c30481630526051c164888710221b240c7405b8ad61b9c191404b9632012c5788b1c8097001459184351d663a7c01c8dc1196203dc58e8045001e360c11381ad162a17743a587c301d635340bf82dd11ea105c58f83011b2e1a9c59481af03620cdc3148447089e34e41738b75093e1314025856b06460bb4069404b8b9608141698f2900d62c942518f17031e0262002c039163a06b40358b2515e232c407b8045001e360c10e8b151b2e37045948b1f16ea128c78b8eb3005e012c21a82d31e522c64021835b020e397c58b8cc90246353420b81bd1dae392c4398d39000a1bcc18b880b0c12058c14981470592221c40886c905d20a1432a81e280a30aa408a831d0b39012e0358b25005e00e458e8af1196203dc022800f1b0608746e084a31e2e3acc5948e9d1632010c31e835b01ba397c091841702fe06f402583bf078a06d479482051c9621cc76b880b0c12058c14981470592221c40886c9031e25dc00c8900809732c407b8039163a01140078d83043a06b46cb8b251d3a2c641ad81231652010c6e08417037a2c54035802f020e35346648b170c7a0d5c5788b1f035e06c419b8eb30c5234e42278005031e0afc025817b112e0f5c25f84c51e52043a025cb1f165200e40d781b1066e01140d68629089e111c58e804300d62c94578800f1b82128c78b8eb3053e09bc7948469021e029c1ba8098808b2c5401c8b1d0bba1d2c58d87d910922c6201cc0cd00d6012c59184351d3e2c942518f171d6632c407b8b29163e04fc1e28b1d1e52003c6c1822700720a0c76b8dc102fe)))) (q (q (ReplayFast.packedGroup 6 0x93c48e80071b06100c6e08b1d0602009476b82c1162e331c3b580f9043606bc11a833700521bd478b81fb016d086e5948b2709920f1410e830b163606dc1868dc11a72001c6c18cc701f2352c1808b230ffa2c7458b876b049e247420180251dae0b041318f1703f6279405b8cb30052055c10541fb9e2e2c8c45785af022902de5948b2709920f1410e830b16360c346e080071b06352c2018d39049e2474203841706023a7466380f916461ff458e8b171c96032416e85cb0bd2273c05b876b004a3b5c5518a97058201ac79589e50e9e2bac659808102ae077c02080e70c9a0ff4019880b0c12051c164888710221b242d78eb283db2c9c26483c5043900965948b2504c605040d78024819f2c9c2648b29078a01ac398828309f6057c23a86b100922c5c3f481df073a033c01382fd08f502c643080ad01622c6c2a98d4b01f20c8c66482e705ea32ca0bccf2b164e097c05f81db110e18340a382c903163ce479d86e908321ffc416404f809e2ca20abcdc1000e360c07b8227163e2ca45938ed709920f1413780491a7213c41fd82e70696061408a4151841a2392057c4cd044a04cc188817902ae05442b640839a722c6416580e31966332413983150f861f6c430880903d9011602285ed015e02a441e8803014a0b8c130892b16522c9422583b90fee25a431440458bda02bc05481eb107a0b6c3408b29008a2ca404183b9099a1fdc10d4045829a200c05282e304c214c4495892d125e1364022408385de020c3fb85ed0d020b7c58d8b2903d60b6c29884d9099a06b453080af015207ec40182610622213c495817908a225a421c4083962e2bbc4b68b290d02298405780a91006020c39a809d109e24b44978aeb15020d1a177c83d05c72b6c27440458fee25a402242df953a2b6c347883d14c213bc094864285b72c7458a89ad036a0634035831510fa221213ec80b04f90b5630482d484fb182413e42d58682051a02dc6a700b503fe14280ff0de63a7c0218e5e84fb0d4c0a3424d8592051a0d0c02308f9058e59184b104990366008801701b1051e0b18146824f17f421f405780ae2c6a07ec9c7024d01a607e8069034106ae35b81aa81a722140694107820e2c7210cc7bd04f906ce10c81b285a70b8c14c42c7835a01a4438412d825a0732162c8b91176123215bc53d12b901e66c18078832f34e407c4147828e065a15acb1b001616ca154cb1b0016360c201414780d2051a0bec06902f903f607e8b2a833701a40cd411580d204520d4c0690351084e0348212821701a4085411780d2045a0e5c0690395058e0348162854f01a416941dd80d20772088c06902210276034809c852301a414842a580d225e2151c069111d0a6e0348498828301a40a0427f80d209fa149c06907990a06034828084f701a4265426780d21092131c0690dbd097603483ba84b301a41b3425780d2275a129c06907ad09260348430846b01a444b422f80d221b2115c0690d3d089603487fa843f01a4310413380d204ca10ec06904ad086e0348384841701a418941fb80d212520e9c069093d0716034857c81a301a424b40cb80d20d3a02ac0cb01a201520e1cb170b4619243c141a7906a069a03dc07b0649070627b8b1a82b72c6c34c86b70fb22a740528581070209dc36a821a800f056c00341bd9636214c35841b7858209ba0c8c33b0655053647e8adb107a271c58b81910172150443485af0fb60cf4401814c834b069458d41a38bd22c7208fc6f3023d060e58b8547139e1fe44628183054d068626a82570f6e13620becb1b153a1d2c40a86df005e2c920b6ccc903890366591830902d901ee03d80d882ef2c8c2588301064902f60058d83198e052c35380bd1235047e6c1811e82eb1d2c0754095923615ac04a852682df079c330882082bb259c1b8886682b30b0413740c38f22145406141558bd22c720a4c06d1086244c0d088d8824f2b6c47e806d0dc9048e5938b17139e20f448185af0d9a165443481a3152606dc0ba411f929a006c09641038a8e198a03cc1c900f103fe4bb88cb111a0bda07dc40701f5002e005800681fb2bc458e40f981c62c6c6a5855301f103b611384071126137447840d383c2179c20a40c39b063acc1244099964e118c1e48158812b073c152404d85fa0a0c1ce804c80f3360c502825302dd01be6c18551044e16642038d4b16362c6469c855313620b52034caf11639017616586a71232360c02e82e680cb1adc58c405d8016352a02bc20b02460ff2025c06500d1002e0058b1c807f01ac0028adb107a2c8c58a85dd163e243c3a385ad0286049c3884007962a001c2ee8b1c800f00fc58a81fb000d00fe3308b2a800f00144e38007164623f458a89ad0fee2c7c4b48b1b009600fc58e404b8cea2c9201fc005000e2c8c58a859115821f040768094806b01ac58a863d0069001e58a80070bba2c72003cb190d1617f458c8b1b163a2c543e68005138e2ca458f80790292001c2c889ad11fa098c4b48675164a2b0402589d8800f2c6c58e800716522bc458f8675050e0a240a0400796322c7c59481491d3e2c6c6e08b1d196203dc69c82cb0a5a059401f8005138e01ac41e8b15164a3c5c0038b1d15e2027459440079b2e1eb456d87a30e7618f420b8885037a001c06986a3157e1f7417787d1006a070c48583a8800f) (q (ReplayFast.packedGroup 6 0x19412a85b1016a2c643898233022d009e78b81051c95009658c8027165200140128b17099217f41e2821d06162c7435b8aef17820c04591801102521edc54e802f163e013c01680290e961cfc0ba81e70f621eec06f8699043206dc13b862d02b6207c419871703fe237406d40298992009458b8027165200142fe83c5043a0c2c58e8a9d0f6e2c7c027802d0bfa1324140802716520f1410e83011646004409489db045a00140128b170f6e0c2c58e87fd17822c7c027802f005205f431e895f0f9500b635b87d9109500a605281e4804f2c7c0088007000a009458b87b71e56009c6e08d83199215441138b1d178200a40ba87c3196605b4203841701f61eec3d881ad1b2e13242fe8b29078a08741808e9d16461adc5778aeb0616397c2a9872b1d663b5c0278d4b00ae09a469c82cf00d200e4364812d12a2204475c82eb018606a439e81ef03f500a626480070bfa2ca41e2821d06022c8c0088005004a2c5c3db8027061637046c18cc90aa2089c76b82811e2e2c7c027859901720452013c025162e0e7413280050f6e13242fe8b29078a1c2c02f821d0616009c12987e90516014c086847b05fa2c7a013c5fd16520f14230804904de2c7a012cb1f099217f459483c5043a0c2c186804f012e17f4264800716520f1410e830b061a013c6a58d83016e06b46e081af066e365c58e87df0e962f0458c88491966016c20181d905ba101c2a98d3905ce01e42e581750f761adc39f8aef15d6079c1808e9d16463acc76b8f2b004a132459483c5043a0c2c186804f01ba00a400440259cbe065c0c78547014a015c78b81ef0112392c225811707661e4c0608d391a96001c6c1840300020c340128b2900d607544308b1b163a1adc0678167033e1ff41808e9d16463b5c6e08553164e0f1479580a7080e02c407d8417031e046478b81ef0896077413181411b2e1d2c0d78289008202ec3ec80a50b02026c15c810f088205843e1802708be00cc65981d1017e36ac10381fd129206ec3cd838705e200b205fc87f039a02fc0ed85250c12051c164873d105a1e441148eb919923acc2a3838e8233000459384c916520f1410e830d163a2c6c35b80cf1cbe1ff44308d4b06022c8c05380071b06100c6e082dd080e105c2e58e9d1dae154c7958e4b1192032408c80071b062c8c76b8547071e045208cc1150de609cc0c482ad101607340bc80bf03b6084c0cd40c18382086205bc4c90bfa2ca41e2821d06160c3418082811e2e02dc0608b1e816f2c7c0278b19032e1184385826f0092082c014800996521c2c0af8119115e2ca459384c9078a08741858b1b061a2c742f4830116461ff44e780b71a72093c48e802500d607545518a970582352c4f289a10e9e32cc4d18009044609643e281748013055c59384c916520f1410e830d00d607540d780090469055e1318f1702ae00240ef4197800e360c6a58403164617f40088ed71b8234e4127891d022a061405882e7020e32ca060cb29078a13242fe821d06160c34027809783d22c62037ca9d162e17a42a38055030501a66a58d3900de08ec0c7401196322ca42fe8b1f164a098c0d88011048a0092008cb2504c606c458f81af066e065c58d8b1d05361f6435b844b077212b40c683b30b02180c0128011061608fc04b857100d207b41f5826b0d3203041d24197964a2c7c2fe82630cea06c40d783368273360c18781f8824321fc79481ca823f397c0f4828d0c3903d605f828f164503866c1828500360aaa005cd3905962c6417380e10016150c58d856b0aa62462070cd8300b503061dc822f0182087205cc1971631028e0178631035501ce54e82b680b3360c191811e802f005c58c80431639005e58c85fd050e0f4431482971cea397c725807d0bbe0a842238073043a08fc5928dc1163a08f474e8f17046e005c00880010a2a07540058d831dae03d420b887312ee00cc4058253164e066440880bf129a1334262835106861bcc6cb80830c7a1a9c3de856b029a07f40908200807b06c40d78337164605cc1c5808d01c205ec02c803d02ee0c7c1b780a3164901660b98b23011a0e2c0d881af066e3a7c0038d831cbe370458e81ad1b2e2dd4298817b0c362c5c663803d00b21c9476b87db0346154405c8139044e3acc0d08301086a080404587f71a72224c15380e3082e3ca435380fb1c9615ac17b40e182e60104591808d07162c743a58b1b0fb22f0407580e110922c62075c20d01d62c6217bc205022d018e258806285eb032401942bf850a0622044c2bf0e6e00ca010c0210032018404442ef8596247c65942df882e041216ac80b05a71b24126c8110331062e26c80ae8127397c3798f17164a0ba404981891022202c443860d028e0b240c580a30dd200642ce82e5049a20b2049c0bf049a024a167cb1b1a961752130c811059e0662126c09d1d3906667948b27164a3c5c25182d482d72c6c2a387df065d04167598e5f031e041415f827c824b2c9c2698198816b05ac05a812484370a1416941fb8c1209320f9ce9f164610d4019405b9a722c6416582e700b502266c1820103e602220dbcb1b0fb211942b7821903c903e616d800481eb002c6c18d39049e089c041840681e72c743ed88090135002619b8041021e039c07980f500121e6a05bcb2709922ca41e2821d061a2c6c0db830b1a72) (ReplayFast.packedGroup 6 0x941f2801080b3009441e8a9d00222b6c34c806d102d015e0c481f280a72c7458c802500a6015c59483c5163a17743e181750549015e591827310c2041a029c02507ca004201ccb19163a00e42fe8cc91b82001c6c180b91a72038c00880251782061443b87c302ea1f6442487470e8a0ac459183e516522c7c1e2829f12fa05ec115404f96520f1458f8b191a72188c12782ef196224740ba84e1163a010c1908b2301b208ac009804e8073014c01c405596522c7c141844b0d7d014e2f48b1c8073014c02a8b1d0fbe00e40128b191092016447e805680b306b40194053963200e401280071b063704659862316521a8458f8d390aa60c8c1738d4b0a6217f402940559b822ca40038b1f0072360c6cb8b191a72154c02c8b19163a1f7c01c802510921d1402a805680b332cc005805d1a96025466385310fee014a02bc7df0a8e2454404860112c900ce591808d060200ca02ac99d056500e601c802505b62c8c258806b1652004427983e505a20c043a583c501a1014e5948011004a0f941e28b1f12fa094a01ec5ff0606214c07940399652004401283e5078a06b416d82d104f62c8a019cb29163e00945918867096200ae1a1827e80531adc58f874b0e7e1f6404d820d0f8612ba007c73d0c1a003c0a3402789622ca42fe82a6804b2c6401287d9163900960148033004e009459485fd002200ac591825d163a135435b874d058a0f0a015cb1d006600945938b290bfa05f40138025164e2ca43a686b715de2bac5e0802a805b3acc5918e9d0dd60812014c02916462c743ec8027004a2c9c594874d0d6e2bbc5758bc10e9600ae0198011058a0f0c567803880532c745e0874b0fb2212400280eb004e2ca43a686b700660234180802b005a39240b984af005203bc0d2402d80563a7c01e843506022c745e0874b035a1f644248cb31b2e37042a9802c807b001c6c1803308062c745e0874b035a1f644248cb303b2101c4778d97004a2c9c5948027035e06c42a98f290bfa00ac0038d831a96100c6e08cb303b20b7402d85cb1a720b9c1dc84350022128c0028eb31dae3a7c18f82051c920324364881105d618240a382c90e7a033412f8059023e0b3a016cf17000e360c07b822702ca0e9c01280051d663b5c69c862300ba101c4778723040a202c0cc88110d9203240164033963e2c740198b230602009c0128b2716521d34002802901b211ac2fe8bc10fb219ec2248b1701de040a014c025164e2a742fe8011005225d2019cb29004e010c58e4027806600440028b1d0efe2c6435b8025164e2ca404e8b23005e009c54e85fd163e1f6431e803d1066014c02482410a8a06da029c7d900de178c442403d802200140198b1d178200945938b29013a2c8c58c8b1f0efe2bbc57580270bfa0f0c3bd8773159e1dac3db803d007101263db803d8a6208540c5403980e6004431e87d90d321adc0178a9d048216c43e58545075e241c4af81b711ba260c31688d08067009c0128b27153a17f40088699006600bc41c8b230a360972019c007000a00cc58b8dc11b0633242a88227163200e40028033162e1edc0138b290bfa00f458c8025164e0044003800500662c5c6e08d8319921544113872b0bfa2ca401382631e2e128c7948ed709622c8c74e802f020e32cc0b6840701f6105c7258269020900f611284d90a622c7a01cc91d080e105c58e8aef014a2bac0128b270d321f6454e86b70b621c8407d872b0bfa2ca401382631e2e397c7598ed7020e32cc13489dd00720b3c40582e905a500ce58e8e4b1b82001c6c18025164e2a742a380c51632041c65980f7044e17f4013800500221a643118407082e03ec6cb85531a7201740398b2904c63c5c2518f291dae00cc6e080071b0600945938a9d0a8e031458c8107196603dc11385fd004e00140aa80110c7a1f9c3118407082e03ec6cb85531a72017402a8073139e2ca41318f1709463ca476b803d002217f40138005004a2c9c58c81e902aa2c7c54e85470d321f9c35b870f00e62ca413181eb120e1d1c2f1895f0462026c29887050c5a135436a86db09b20404338403d910a028c3af818303ce20cc3db84d90fe208942b584b11d3a0412019cb231d3e00cc0828a5f048d00ce59384b1063208941df845a804f2c7c0138025164e1a6458e87d9178206bc594800500222c6401e80d90c7a05d435b87e9162e178c54e8547018a1c3c36c80d2804f009c58c802b860200140468b1d17821d2c07587d9035e06c40128b2716522c7c0398849066e00ac13580330fb200440f384af0bc6028a019c4d9098100ae1808005011a2c745e0874b01d6009459386990fb206c454e8b290bfa004412b84d9005612bc077402d804a2c9c34c8dc1163a2a742fe8011163215ac03981cf02d21fc41c8802990660efc12b4027804a2c9c58e8bc11a72009c58e87d901c60b2c6648cb305de204c3608186804f34e40128b27000e06b434c8b1d0fb22f046cb8dc1035e1d2c54e8b290bfa00140088d830d4e009c58c81850ad6246c58f80731092073c0b486070fe232cc43b812b072220cc29381e9077e095c4e88cc6804f001c6c18d39049e089c20388ef1b8203ec74e818f011200440128b2709463ca476b80271d3a00945938699163a1f645778aeb035e06c454e8e5f0022128c79485fd1d663b5c58f8e4b0b7a))) (q (q (ReplayFast.packedGroup 6 0x14594800f1e2e000c1548b1b000e360c76b853109b2005431e8e9d03c2007c6cb8025163a05fc0a58cb310263322012c40701f6006416f4021962e331c4e7814b080e03ec20b8873004a18f40fa87db01e2078410c853b07da16a46598479017a365c0fb809d0ad63a7401b8cdd023a04bc17f86eb005a0082012ce5f10e62c5c4e78011163a2c9c01784a31e523acc0078f171dae1bcc0828e9d062e202c31e880303ea066407881e10e6a204449e821b1372123a010c97705a9006672f8eb3001e3c5c00182a9000e360c76b840701f61a9c20b856b10e6181c18e807504e20af416a40179c962c7c0088b1d1632004c593802f09463ca40068e5f1b8200147598b29001e3c5c00182a91636001c6c18ed703ce17bc43186bd0a2e005474e8017080e03ec20b810510e600840038d831b822c640088013164e00bc00b8e4b001a2c7c0f380151d3a3ca42518b1d001e3c5c00182a9080e105c76b80fb020a2ca426c86bd10c602a4055800503aa353458d89cf0a82034c25287db1966009458c8541163a1af443184a51966004c5938e5f1c9637040038d8300060aa4008802f002e101c20b8873001a2c7c0f380151d3a3ca4251800f1e2e3b5c07d81050bde145c7598d4d003225dc044880b033220443648ec51d8e0df403a8991038e15ac10781c8804b331c05e80d51b2e02840d682c7038a02bc134867b042e117447c4021962e00644bb80891016066440886c900ea15ac3538d97035a006a00cc0051652000c58d80071b06006418e89010ad61a9c6cb801b813e012200bc0a901562c740bf814b1966096c66440159652136400284b1011a0c041c5821f044a06bc39f8337047a06443134013801a2ca40018b1b078a132410e830b0dfa0a7c58f400d963237040038d8300060aa400287b7198e052c203841701f600440d88b1d16520c341338b2709463ca40f58013001a003c78b8ed715d62bbc00a8011164e00bc58e8653162e273c2f4800f04ba08ac26a83bf0fb604c431e845b03c2034c06a86590eda026a00ace9d002a07ac00881b1163a2ca41868267164e00bc32980031a9a00143db8b17139e37040078b1b0fb618f40f08885028a034c2a084a501aa1be465980bd1b2e04cc266866b0ef60efc1578b26802b0414725400f9652000c58d800f036206bc3fb85bd163d003e2fe82628007000c58b8025163a17a4350400396522c7c01280110006006c16d85310f6e136400f800f09920f92007c00f00362ca4001802505b62c7c29887b709b20d2c2fe821c801f006c0018b191652009416d8b1d00861edc58f8011001e0f9404c8449066e005c00a401f835a085404f85fd015d006e594802500222c8c25883010fee0a441f2400f804a0044101839f0145000e007800300362c8c07c401b965212c416882a6801f009400883e4801303d41304003963a2c7c0018b2301b2023458c80290065000e00185e90fbe00944e580071b06352c20180391652392c58f80110a2a23f402683c5001e2c6435b80091cbe151c32d85fd004e07b474e8dc106160ccc1a58d39049e247420380fb082e23240c782f50b5e248c052807f007a2bac5778cb3010203a4173801b0072392c72f86f31e562ca41e28007163e075476b82c703ba024404381251e2e024c4058609028e0b24443881101ea253417c802105e6019c108401b9b2e006c78b8141045e02ec020815101ca20fc073401b8072392c3798f2b163e001c6c18ed7101605e4304801b028e253416480f50fc500262fe8003003e392c01c80071b06100c00185e9009a013c2038dc1082e232458f807d0e46009402a8f171632152435b800f1e561f7c0088ed7135a268c4d58cb300a6000c0268b19163e06b459480cb050611d4230800f078a0022029cd9703a2151c32d892315de0204128887f113a0aac02f82bf04f9007e012813d165222bc3a681bc80130a4c20f87e90011003e58c8aeb0bfa013459483c500061f7c58f86b7003e09e429c85bf001e151c19787130e2e00440948071004a2bbc2f487df1396268c40e81ff081e2b3438383df0276053c397400f804a00440948b29078a09e4038833d001e23f42f487df13960a944ed84d70a8e04dc1ef404d80062c9c58c81e8803f1f7c35b8539004a2bbc47e85e91396151c1b98239153a20f40b58453067a231c2d58aeb07fe259c0dc88f6801f00943a581ad09e5000e6e080651c9600e40298b190aa6001c6a58d39055a22746c1840319921664203841711920aac58f807d0e46015c59481d51dae000c58e80111632017409486b7153a160402c4003964e3cac58e805f10220bac0078003013a3a7412f882d014a007c0d981090bfa07b200fc007035a00e45948e4b163e3b5c72f859d05f2007c04984ad03e1000e01285151dae32cc58e8f2b1c9600e444e80071b06352c2018599080e105c46482ab164e017c408807d0e46015c175800f0f221adc3958b291b2e1f6402680b3018e000c0c9853d0e2a06943c4815f16522c9c1e28e4b007222742a980071b0613243a680771cbe080409c82e5059901366cb8e4b0072154c659872b1a962ca458f80071b063b5c0138e9d04be20b413682d90c0e25240df804d1cbd019658e8b1f1646023406c8b19005200ca02fcb29078a00e47258b1f01ea097c2648e9d049202341e3802880bb) (ReplayFast.packedGroup 6 0x6bc6e0856b0b96271c41e896705c6169c4428b1f1c96022c00f81e1000200642248b15196223cc161801b12aa048200fc00916462ca40f387f7043d003600285af13962c742f4800916460c040088b19003a18f456d84b1107a259c1b88b1f0866023c0468617001a221433f88750c0900560048b23163a2ca404e8011003a001456d8b17002a00843488231003e18c414a4021963a2c5c2f4800513961f6c00a884300122c8c1808b29013a004400e8adb096200840028b170b5e272c58e88430d9a0024591830100222c6400e863d15b612c41a1801f060a20f44b3815303ca069c58f8433011e185c09f402184fe1d2c3fb81c315d62bbc0e9821f0c5a0efc0f38122803f001458e8b170bd2272c2d787db0822150200ecb27002b2ca40048b230962005200dcb29078a00245918003163617f44be829f02f6044200bcb19002e2c9c5948009164612c42fe82a6802f0024591801b011a002c418800515b620d400e890f0b5a2c7c00b815c803b004458e863d00160014418801d015a27c440784b6803b004458e863d003607840f380091646023400284b116520c0458f8173005610ca00dc00500122c8c2588b29163e006c0d88307010a09fc1a1843280372c7c0088b1d1652002c58c806b0c7a20c46d5800500122c8c2588301007e22142fe801903c2079c0b7821f03760d0c2194019800a0bec0084017800a271a009c02b10cd00160048b23000a004c1c58b1e8027392c00380031636002459184b11652353404e8d971b06002c0098cb301ee03b46e08417055205fc16e8435000a3acc74f800f1e2e3b5c39182051016005c0078f171dae002459184351d663a7c0038d8300060aa46a68013196605fc6e082dd165202746cb800b01ee03b420b8723040a202c58d801b000a036429880190942032400e4017817a032414c8811002d007614c824c8037000c6a6800916462ca4003809d1b2e360c0058013196603dc0768dc1082e3a7c76b8e490032032414c8811001e3c5c76b8009164610d47598e9f000e360c00182a91a9a004c659817f1b820b74594809d1b2e002c07b80ed082e39243918205101606640048b23165212c42fe82a6803300245918b29000e02746cb8d83000635340098cb31b82016a00bc199002b1fdc1534013963e002459184b11652004c2fe82a68027000c58d800916462ca400280190e96004c66385310f6e17f400a401380122c8c002808d09620c041928b2904fe0cec19a8dc10236002c0018b1b002e004c23582831155006658e8b2916321f0c00c8003163600245918b29000a14c43db85fd0029006658b80190fb605c200cc0031636002459184b1163a2ca41808b191b822c9c3e185dd000a023419283710e12092c0078011162e331c3ed87f701362bac577801708d61d7401d8275139e1fd41bc81d710f2162445288e2802f000c6a6800916462ca4003809d1b2e360c005855101da105c0a584351d663a7c0078f1705523b5c07d8205101606644088299031e00647254013800635340048b231652001c04e8d971b06002c2a880ed082e0aa40a582dd0d4e12c4180827f098a00140468325163607540ce836906da10d47598e9f001e3c5c76b860700c6012c2b582090b960ef417984e30d660814110880b05ae392c085400b80122c8c0058005060212c415d8243163d00360048b2309622c740358301007e004431e8845006a0632005c00b16320024591830100222c7403589c70c7a2c7c011801d00122c8c258803f110a044c0048011163a01ac31e8b1f0046007459184b1091e0c14018808f0f51002e0048b2306020024591808d096201ec1c58b1e8013002c5938009162e003458e801100260efc42185af052a03f2009c00300262ca42fe8b1f163604cc185830d0dfa05640058b2700122c5c0068b1d02920042009c01100162c9c0178b1d00122c5c2f4814d0019002e58f8b2900062c6c1e284630bfa19ec137817b04a5002659480031636002c23183c500122c7c07c8531050e1cfc2fe82a28017003458e8b1f165203e40018b1b0a620024143873f10ca06d45c489c711fa0044593883d005e1edc26c86fd163217f456d806d024e276c3c2804701ae244c31686910dca079419e85ad06721db43b388df0ca6026c2c787bb0691002600480f91652000c58d83c5163e14c42fe897d04a5002658c8013163a2ca40018b1b1b8200347258b1f138e397c47e800f1e2e0aa46a68011000e360c76b8b27107a00bc00b8d97010618f403685fd080e03ec3de841710e6002458f8b2901f2000c58d83d107a61122004c62908a2006c18a8747008a16b42a682e319661e4c499800b01fe3a7437980570011006e0068b1d0026392c72f80f9000637040038d830552005c0418407082e21cc0088b27005e2c6431e87bd01f601b46cb883d1a721cac4e388fd001e3c5c6a68ed70ca622140f082b1036a145c659862d05ce002c0c086f310d20384664805703c6202c0cc881100a203d2004c94d0011005e07c8b2900062c6c58f81ad0bfa006a009cb1d00062c6c5948043163100362fe8b1d1652000c58d800d00862c62006cdc1000a3acc58e8b29001e3c5c00182a91a9a2c6c00880071b063b5c72f8b1900262c9c0178b1f1c96005c5e08021002e392c58f8011163a2c640098b27005e128c794800d1b82)) (q (ReplayFast.packedGroup 3 0x2c8c180800509622ca400081b1010a004a000c00500222c7458c801d0c7a000418281e700122c8c18084b116521364006800500022c6458e8011003a18f418280091646023c046899500610036433833f068609fc0d7885f0e7d00060048b230602004458e8b19003a18f400284b11652000400680050002002458e85ed0e8e16b40a18867163d00364e38885091e18540bb8605010a19fc58f81e1032a1fdc0f3873f02dd00060068cc9002a000c15a82a900122c8c58e8b29000e02746cb8917002e2814170830100222c6400e863d000a2b6c251800b09623a7c0078f171a9a2c6c6c18ed706de0dc41a1806104fe) (ReplayFast.packedGroup 1 0x58e8135163e000c000800b000e00246a68d83000a2ca4004809d164500166cb86a71a72093c47882ed053a058a000cb1f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800040008009000008000000000000000000000048000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800040008009000008000000000000000000000048000000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800040008009000008000000000000000000000048000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 87, 90, 183, 204, 207, 219, 234, 251] 0x800040008009000008000000000000000000000048000000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
