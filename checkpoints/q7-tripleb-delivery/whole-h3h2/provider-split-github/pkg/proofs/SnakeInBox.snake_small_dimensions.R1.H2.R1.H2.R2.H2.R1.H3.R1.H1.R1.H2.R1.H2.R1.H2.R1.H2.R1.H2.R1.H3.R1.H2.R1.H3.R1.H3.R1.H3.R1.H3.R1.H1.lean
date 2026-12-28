import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ca1a432825) (leaf 0x1428d4))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xd9dac248)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0xde1ac1782b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ae0e264)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3ec798db)) (.fork (leaf 0xda1ac3284d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf1ddc256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbbd702de)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x125643274)) (leaf 0x1be3746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f63d4798e3)) (.fork (leaf 0xe21a432849) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe45c1380)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3945a8a5)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13683c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x12620c09803)) (.fork (leaf 0x1e61ec39853) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xff5f73ec)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xcad8e240)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x133e604be)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239454869)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x144858))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xdfdb824c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xde1ac33863)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x110e1a268)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x4e01c)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12e82c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc357f2fc)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12c651278)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf61bc3582b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xea5cd252)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb2d5e2ba)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1388c0)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x13e25c0f817)) (.fork (leaf 0xf21dc33857) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1318b2)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd259d338)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1408d0)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1438d6))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xdcdb2362)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xee19c2b847)) (.fork (leaf 0xf61cc3585b) (leaf 0x2b5))) (.fork (.fork (leaf 0xb615429843) (leaf 0x10de14266)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x10ea1b)) (.fork (leaf 0xe21bc3582f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x9611421803) (leaf 0xf5de4258)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xbfd782ee)) (leaf 0x10e195)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x128649276)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e638c69873)) (.fork (leaf 0x102169) (leaf 0x1478de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe75c7250)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8d3)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x13783e)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x13a2340e80d)) (.fork (leaf 0xfa1d439865) (leaf 0x151872))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1025fd3f8)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xced96242)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x136e664ca)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 26 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 19 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 9 1 0 (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e23bc738cf)) (.fork (leaf 0xd219c32829) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xe25bd24e)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3545a895)) (leaf 0x2022043e879)) (.fork (.fork (leaf 0xb215422815) (leaf 0x113e2026a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x73066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xae12423843) (leaf 0xfcdf225c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xc758723e)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13065927a)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb6d66234)) (leaf 0x11718f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12163b272)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x14227c1081f)) (.fork (leaf 0xee19c2b837) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x132834)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd5da4346)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13be704de)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 64 [62, 60, 128] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 6 1 5 (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdbdb035e)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x20230440841)) (.fork (leaf 0xfa1ec3583b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10ce12266)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0xda1ac2682d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf3de0258)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbdd742e6)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x126e46274)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1d21e434865) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe65c5250)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba354668c5)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11762744c)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1322240c809)) (.fork (leaf 0x1e61cc29833) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x130830)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x121892)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x134e624c2)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 26 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da394668ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe0dba24c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023f44087d)) (leaf 0x1021fc3785f)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x111e1c436)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x5a034)) (.fork (leaf 0x10116f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef3dc)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x11f80e)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13d84a)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61ac2582b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x10813d) (leaf 0x12a8a4)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb4d62234)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11f637270)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13a26c0e81b)) (.fork (leaf 0xee1cc33837) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x106605262)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd45a1246)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13ae6e4da)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 63 [64, 55, 47] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 3 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23a473869)) (.fork (leaf 0xce18c23827) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12689c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb215c2a853)) (.fork (leaf 0xf61ac2d83b) (leaf 0x2bd))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1348b8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x5)) (.fork (leaf 0xde1ac3382f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf7de825a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x11e80c)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12a64d276)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf61b43582b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x129822)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb0d5a2b2)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x11b62f26e)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xba1540e815)) (.fork (leaf 0x1ea1e43a865) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1035ff3fc)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd0d9a244)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xce19431843) (leaf 0x137e684ce)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 20 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [60, 50, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1181ef)) (.fork (leaf 0xf21a433849) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe35bf37c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c4f89b)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x114e2226a)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1e61d439833) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfe5f525e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x120810)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x132e5e27c)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23dc798e7)) (.fork (leaf 0xe21b435865) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12b8a6)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb8d6a236)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12363f272)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0xde19c17827)) (.fork (leaf 0x1021e43a839) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd7da8248)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x13e675282)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 4 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdb5af24a)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1622b41882d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15787e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1338b6)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da1b435865) (leaf 0x14b866))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12c828)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbcd722e2)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x125e44274)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf21a432849) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1288a0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc5a8b3)) (leaf 0x15224444809)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x116e2626c)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x18620c21803)) (.fork (leaf 0x1e61cc31853) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xffdf83ee)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xcbd9031e)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1346614c0)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 3 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x148689288))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xe05b924c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023c440871)) (leaf 0x1021fc3d85f)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11161b268)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x5602c)) (.fork (leaf 0x1de1bc3382f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfadee25c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc4581300)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12d653278)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xf61ac3182b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xeb5cf252)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11a804)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11e635270)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x4207c0e81b)) (.fork (leaf 0xf21dc2b837) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x105e04262)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x123816)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13a66d4d8)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 63 [64, 61, 47] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23a473869)) (.fork (leaf 0xd219c23827) (leaf 0x145683286))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdd5b3364)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xf61ac2d84b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x2b9))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10e615428)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1bc35867) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12d8aa)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc0d7a2f2)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12964b276)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xde1b43584b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe7dc8250)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c728e3)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11a62d26e)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0xbe13c0f80f)) (.fork (leaf 0xea1cc32855) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd613425843) (leaf 0x102dfe3fa)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x122814)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1376674cc)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de39c6786f)) (.fork (leaf 0xe21a433849) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xe2dbe37a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c4e89b)) (leaf 0x2022043c841)) (.fork (.fork (leaf 0xba15422815) (leaf 0x11462126a)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x610a212422843084)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12f82e)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xc7d8830e)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13165b27a)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3945a875)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb7d68236)) (leaf 0x16224447889)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12263d272)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15a29416825)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x10960b264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x124818)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1418d2)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 64 [60, 32, 128] (by decide))⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 6 6 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c728c9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0xdc5b1360)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xea1942a845)) (.fork (leaf 0xfe1ec3585b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x10d613266)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0xda1942682d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xf4de2258)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11d88a)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13b846)) (leaf 0x1be36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d21a432829) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe6dc6250)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de39c678c7)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x11862926c)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19222424809)) (.fork (leaf 0xf21d439865) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x101dfc260)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xcdd94242)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x13666527e)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 26 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 19 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21a433865) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x12781e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3345688d)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1358ba)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x6a054)) (.fork (leaf 0x1021c437869) (leaf 0x168eca592))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfbdf03de)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc658523e)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12f65727a)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xed5d3254)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb5d64234)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x139842)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x13e26c0f81b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x107607262)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd55a3246)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13b66f4dc)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 10 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d239c54869)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x146685286))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdf5b724c)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd219c32863)) (.fork (leaf 0x1f61ec3583b) (leaf 0x63e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x110619268)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf8dea25a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc2d7e23c)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13c8c8)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xde1ac3184b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xe95cb252)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb1d5c2b6)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11c63126e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea1d432855) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x103e003fe)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd1d9c244)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1386694d0)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 5 3 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 30 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 38 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1d21a433849) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe3dc037e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17a2d4568a5)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11562326a)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xee1cc31833) (leaf 0x14f86e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xfedf63ea)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xc9d8c240)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13365f4bc)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21b43582d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf0dda256)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb9d6c236)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13a8c4)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1021e42c839) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10a60d264)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xd8daa248)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13f677282)) (leaf 0x1ee3bc738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 2 6 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee39c63867)) (.fork (leaf 0xda19422825) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12581a)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xf61ac1d82b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ae0e41a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xda1ac3282d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf25dd256)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbc5712e0)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x125643484)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d21c434865) (leaf 0x14685c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x128820)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17a2ec568ab)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1368bc)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14620c11803)) (.fork (leaf 0x1e61ec39833) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xffdf825e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcb58f240)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13466127c)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 37 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1448d8))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xdfdb836e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xf61cc35863)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x110e1a432)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x4f01e)) (.fork (leaf 0xde19c2782f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12e8ac)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc3d802fe)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12ce52278)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac3184b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xeadce252)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb355f2bc)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11de34270)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xee15c1b817)) (.fork (leaf 0xf21dc33837) (leaf 0x153876))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x105603262)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd2d9e33a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13a66d280)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 13 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23a4738c9)) (.fork (leaf 0xde1a433847) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xdd5b324a)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xda1ac2684b)) (.fork (leaf 0xf61cc3583b) (leaf 0x2b7))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10de14426)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x110a1f)) (.fork (leaf 0xe21bc3382f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x12d82a)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc05792f0)) (leaf 0x10f195)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x128e4a276)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e638c59873)) (.fork (leaf 0xf61bc3686b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe75c738c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63cc6d8d3)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1378be)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xfa1d439855) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x102dfe260)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xcf597242)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13766727e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d21a433865) (leaf 0x14585a))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xe2dbe24e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x14227c4e89b)) (leaf 0x2022043c871)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x113e2043e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2102202402803004)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14e86c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfcdf23e2)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc758730c)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x130e5a27a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14a864))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xee5d53a8)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11b806)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x121e3c272)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xda19416825)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15587a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x108e0a264)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd65a5348)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x141852)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 64 [60, 56, 128] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23a4738e5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x720dc19827) (leaf 0xdc5b124a)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xba15426845)) (.fork (leaf 0xfe1ec3986b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10ce12422)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfa1b43282d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xf45e1258)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x11d80a)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x126e4648a)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d21a432849) (leaf 0x15069928c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe65c5388)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da394668c5)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x117e2826c)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x15222414809)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1308b0)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xcd593242)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x13f84e)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 12 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 26 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 33 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3946686d)) (.fork (leaf 0xe21a433865) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe0dba372)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023fc4087f)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13583a)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x5d03a)) (.fork (leaf 0x108a0f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfbdf025c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11f88e)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13d8ca)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x159eac292))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xecdd2254)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb5563234)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11fe38270)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0xee1cc2b837) (leaf 0x154878))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x106e06262)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd4da2246)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13b66f280)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 28 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 4 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce19c31847) (leaf 0x145e84506))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdedb624c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x20238440861)) (.fork (leaf 0x1f61ec3585b) (leaf 0x2bf))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x10fe18268)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x85)) (.fork (leaf 0x1de1bc35867) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf85e925a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x11e88c)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61bc35863) (leaf 0x148860))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1298a2)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb155b2b4)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11be3026e)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x13a2540e815)) (.fork (leaf 0xfa1d432855) (leaf 0x152874))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x103e00260)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd159b244)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13866927e)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21a433829) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe3dc024e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f636c5d89b)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x114e22442)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e61ec3b873) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfedf625e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x120890)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13365f27c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xe21b43584d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf05d9256)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb956b236)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13a844)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x620bc1682b)) (.fork (leaf 0x1021e434859) (leaf 0x185703604))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x109e0c416)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd85a9248)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x13ee76282)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdbdb024a)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x7e0ec1b833)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x10c611266)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3ec798db)) (.fork (leaf 0xfa1b43582d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12c8a8)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbd5732e4)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x126645274)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21a432829) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe5dc4250)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc5d8b3)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11762726c)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x12222408809)) (.fork (leaf 0x1e61cc31833) (leaf 0x150870))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1005f93f0)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x121812)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x134e6227c)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 26 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe05b9370)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023e440879)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11161b434)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x5702e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfb5ef25c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc4d82302)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12de54278)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xd618c2582b) (leaf 0x149862))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x12a824)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb4561234)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11ee36270)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xee1cc33857) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x105e04406)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x123896)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13ae6e280)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x145683504))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12681c)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f61ec3983b) (leaf 0x2bb))) (.fork (.fork (leaf 0xe615429843) (leaf 0x134838)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023fc778bf)) (.fork (leaf 0xde1ac3384f) (leaf 0x14c868))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xf75e725a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc157b2f4)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x129e4c276)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61b43584b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe7dc838e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3cc738e3)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11ae2e26e)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xde13c1780f)) (.fork (leaf 0xf21d432855) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1035ff260)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x122894)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x137e6827e)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0xe21a433829) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xe35bf24e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x17e2ec4f89b)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x114621440)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2402803004003004)) (.fork (leaf 0x1e61d439863) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12f8ae)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xc8589310)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13e84c)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12b826)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb8569236)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x122e3e272)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1021e43a869) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x10960b414)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x124898)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13de74282)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239c728a9)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xdcdb224a)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xbe15c27847)) (.fork (leaf 0xfe1ec3583b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10d613424)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f636c5d87b)) (.fork (leaf 0xe21bc3584f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xf55e3258)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xbf57723a)) (leaf 0x3283504e09812a24842014)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13b8c6)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x14785e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe6dc638a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c668cb)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x118e2a26c)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x7a0b40e80d)) (.fork (leaf 0xf21d439855) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1025fd260)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xce595242)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x136e6627e)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 26 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 4 3 (by decide))⟩,(low h 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 8 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3345686d)) (.fork (leaf 0xd219c32849) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x12789e)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be33c4f88f)) (leaf 0x2022043f879)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11361f26a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x72064)) (.fork (leaf 0x1021c434851) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xfc5f13e0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xc6d8623e)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12fe5827a)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xeddd4254)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb6565234)) (leaf 0x11218f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1398c2)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1422741081d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10760740c)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd5da4246)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13be70280)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 64 [63, 60, 128] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 6 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 6 1 2 (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 10 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239464869)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x146685508))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xda1ac32863)) (leaf 0x102a03)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x110619430)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x87)) (.fork (leaf 0xde1ac2782f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf95eb25a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc357f23c)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12be50278)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61bc3584b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xe9dcc252)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xb255d2b8)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x138840)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xbe15c0f817)) (.fork (leaf 0xf21dc39837) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x131832)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd1d9c336)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd619431843) (leaf 0x140850)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(conC h 0 (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d21a433829) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe45c124e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da394568a5)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x115623444)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x11620c05803)) (.fork (leaf 0x1e61dc39863) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xff5f725e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xca58d240)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x133e6027c)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x112a23)) (.fork (leaf 0xfa1b435865) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf15db256)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xba56d236)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x124e42274)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xda1ac1682b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd95ab248)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x142854)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 2 7 (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfd432085f10bdd16ce43588568b5f05642d1c36d06d20fb22d0c8350b3f076c453459d9102219441688948b37218c43c85948b3319542c745978e122534386459590ba254c42c45918fa61f541e8458f8e321c4c1f745838eda160a2c5c7a30f3a22f21e6c3cd0eba160e3b783ee8b030b541e7457f8232046c1f64325864a0c8c1e7457b87c622ba1e6c8ad0eb20f343ae431786320c5c1e745799a1a3472292c52516f115de2928b768aeb14945ba45738a4a2dca2b8c52516e110fe21f8a908adb10fc547456b887e2a322adc43f1515155e21f8a88890f121c5414555890e2a022a9c48714fd15462438a7c8a9f121c53d44ad895a29922a6c4ad14c5152e2568a608a9312b452f4547895a29722a2c00b14a9150e26789fe8a83133c4fe453f899e27ea29ec4cf13f114ee16089dc897b12f44e64539897a272a25fc4bf137d13de25f89bc88fb26bc27b847d134114de27b899c8a6b226c2c74533913e15aa0aec89902b914c6458887d0d722012297c8a3011e14ae1e2810a863f0c7c1e74529821e228a293cb8d0d762e3a292cb6d00022dba291ca670bfe29a228dc1d7114d1416451810b00ae044227ec3f30e6a1d3445684fb80ee01c2273c30906d20ac41b144c593aa275c257c58b115112b652c83f514b5121e53b8a7902e305c4453447794ce23d4534446595262a540d2c1a5114d10fe54283ff150d031e2d780c7115504165228a43142e23bc50c40fb945a03ec517400b801628fc5168a2f087a002c24784cf147e04144f789ff141e002c26782c1147e04145208a25144e285c50c8a0b13fa13ec4f6443d91da280a082ca2f145a279447089e6801713f408284cf1402123c4f984c513c612f44e98465087e11dc24384ad087a002c68d8d1912c5002e0058970887b10f44bf44ad895a2622243c487132d11de23b89a6887f10fc4db4465895e2712082c4cf091e0b0425e84bf1426285450189ff13de27c44f289e713be27344df810508fa11944cf89a11336263c161898c820b26bc4d489ab020a139a27ec4cf091e0b045148a2b142e286427c8a0f13fe27c427dc9dd13aa236c4eb44f99432285c4748a0289ef13dc4c583f1131913de232898e89cf173445144cf93ea0fec4fb448f858213144f042c1899e139c247847d08ca26c44d989ab133e26844cd898f05822632273c4bf1381133e25e89ce898b131425f84af1385131625e89d0897f26e400189ba897b271c1f989c8895f10fc24789b4887f11dc21f89a488ef121c23b8994890f12b42438986895b12b42578d191a2e2582257c00b12dd12b621e897c891f10fc23e89a2887f11dc21f899288ef121c23b8984890f121c2478d171a2a257a247c00b12d9121e21e897a88fb10fc2328990887f11dc21f898288ef11dc23e8d151a26257223ec00b12d511de21e897888cb10fc4c0846508ee3444687895888ef002c4b34465887a25d221fc43f08ca344c688895a88cb002c4b4443f92ee10f644e8972801722644b24009801224ac005441b801224a400544198012249c00544158012249400544018012246c0054007801224240054005800a233400343ff800a232c00343fb800a23240034003800a231c00340018002231400143f58002230c00143f38002230400143f1800222fc00143ef913e226c45c43ed913a226445b43d19136227c45a43cf9132227445943cd8d86001a1e5c6bf000d0f0e35e8006877f1a5400143b98d26002a1dac613000d0e8e3078006866b183400343338c16001a193c609000d0c862f68002862717a400143058bce000a180c5a1000d0bfe2cf800685fb167400342ed8b36001a175c597000d0b862bf800285b315ec00342cb8aee001a164c55500050b1e2a98002858b154400142c38a9e000a160c54d00050afe003854b00090aa6003854900090a6e003854500090a66001854100010a5e001853f00010a56001853d00010a4e001853b00010a46001853900010a3e004853500150a36004853300150a2e004853100150a26004852f00150a1e295800884df14a400442598a4e0022121c5250011083e2918008841713f400441fd89f600220fbc4f7001106fe2578008836312b400441ab87a200220d4c3cf001106161e6800883070f2c0044181859600120bfc2c7000905f6162800482f70b0c0024179857e00120bbc29b000105d614c800082e70a5c0004167852600020a9c2910001053e1468008829b0a2c004414b850e00220a4c1850009051e0c18004828b0604002414382fe00120a0c17d000904fe0bd8004820f05e400240e782ee0012065c175000903260b98004816f053c00040b3829a0002051c14b000102860a48000813f0514000409d8286000204dc0a3000902660508004812f027c0024095813a0012049c09b0009020604c800480f3025c002406f812a0012036c093000901ae037800080cf01b4000406580d60002031c06700090186031800480bf0184002405d80be001202dc05d0009016602d800480af0164002402d80ae0012015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x14166440f881e22ba202c405115d102e20588ae88131024457440d881a22ba20fc41f1161109621288b08847108c4584415882a12c20ecc1d9114d07260e488a48387070c4524069800601a20e2c1c51149071e0e388a48bdf0fd42f745638c3e22922a5c627114914b631088a4897f19c445544398c9222a2086c10d1145042e08588a28497092c455424d849a22aa004c0090a5910d621a8439117501060208563114910f62a5843d149a293c5228a43020a1cdc21e8a4d020a290c5228a4f0ba2228c5178a33143a12fc0638a028e6f228409088a3145a28cc50e84bf0a7f16fc501443d8e6e14fc5178a2d087a14fc516878b0e6e1e1425f8a1f140a14f404884650a7213dc3ac8537133223444cd478b8a7e28b439b88a1143228743c284be887b285c50e843d097d1e160578a028d7f308435f8c228efb0d842d1836b06ce07d40fc88ba8383070445242e385ba0b8c1e74775916213c4458816f087d02fe06180bf079d1dce453819f02d2146a3b8c8a702c607940f0476d914609fc026810a8ecb1ef4366870c8c030f841e740638012143c296405b80c6016c30041118222228a3b1c473122a11c23acc759135914fe29f8a368c3b187467047618c3a337a39bc53f1471119623289d8812302444f44729811e09fc10a430397be0c0c5f0470798421dc4611468b8a0a0fb22e5c00507d9171e5a9827916a115a65938b05161915165ef871b17c114ee45080eb11ca03a224dc835093622c227cc16f0849015602a85691145133e1f584c5893211da256c8ad0b4622b4183839d0681123e2c7872907dd077e0ef88a6890f219443188bc88ef11cc489846a850b13c410a427984f211dc14288a688ef1a2c451427984f222aa1c0c3810ee222b221fc4a30e0d0b06457842d0c1103ee39b873307a103de451852911be0452066c36b06ce22ea005c4770ec210fc24384bd14ea12b429d84c500160b0424784cf14aa290c52b8a0309f203dc5018a45148627544eb80cd0b8e228207bc9dd13e203ec5018a45148627944f380f70b96228a07dc9ff13da27f45088a2501f628ea262c4c5141615140828a208a771514082853b144a28f40058a568ec3066c54f447795662ac43b08aa108ee2a8a3b0c4bd14e215542b6854d83362a7225ec54d0ec214fc51e84bd0a76289a3b0ca530a7e28dc5168a2f14a229144788a428a7f12f45118a2109f212fe23e8a06897b11f42628a0c88fb14fc3b08763097a12fc3ac847c8ec711944ed4761812227aa3acc759114626a42b489aa8eb326a402a89aa800f2d7c0038b608eaf2e6c0028b9c8e9b2ea436c8baa8e8f1d1c4518c510792313a3a3cc4f0f823142312c8af1966121465a461d8c4a22ba2a1ccfd083633fa2a0cd050012341a29dc4c51422150c048848f13dd13162a084c508ca14ea262c09113d911964ea88a913ae13142c688a083372a4c0cd8a9308ca22ac30e8a94833722940cd8a948a4f2e3c29388b1057a2e323a2c8a70932176c2d1873f82ca07940ef45db914e07a4023859e8123279404889e683b7290c52285e10bb60fba0ebc8a703ae032c0ed472f87f60fb2395c2b705ba0a72394c6a10dfd1c8e32788a88887325c2218c988e2f1c8c1f7465f915221ac32546578cb6195c307465b8cb6197c2c7431f9842308c1b7877d11590c6e18d831e82f70d6c0bd83608e0f0aec20e46238c4622920d2c1a50c3a22aa02ac055114d1bd6457848307be101a379c42f08620fb2378c0b1016a0f3a375c75911591ba626a83dd09951b963bd877f07dd1b8649d879a855f137415784088dbf056430446db915e10c40ac840c884f22c415a842f0843109c47c84208af715ec23646c9962e08bc58c46338bc6179445e462f8c6618bc45e46378c6218dc45e45f38e9617ca363c87d0b9a22c2362c6d107a11b0e67184f519c9189666d8cdd0c4a1b0643688ac8d7f1dd43b983ee8943229c2d084a10d7b23dc0ee46bb9026205c45e46ad959e2b92089c11311451aae3b088ac8d4f126423542ff91420bfc17685c8848f091c45546a5889222ea351c8a703c223e42cf469f914609ec08a465388d6247c2374031998e10546644025920e091a011c6530062017401180251142229c2d286948d3b22ac13a861086df30841b78c228d2f325c64c881b103a0fba34ac8a304fe0452349c11511451a461f786a10ec11a1e2d288a2821f228c46e810e8cff2ff4606467998b6100462e466599ce1992339c8a304f6043a329c05d0062009445080230ca6169445188dd021d19ae2d688aa8c2f185c67846658c2e33ba19fc33f1159194e32980310b4a228232ac2af115d0e8e452862307461882329c8df11450cfe19e890d067d191e453849f0b3d18ee64b84331931189666d84dd19b9185e675841919d9185638b88250df1183630688a08c271b342fa46119156080c12241e183c2229a307c7150e2e22f2306c9330b91182e35d88b08c13102c486840c844b2c5c1128b188c0305bc24c81e28bfb1c1c4a787048493092445543cd879a22b22fdc8b10b2214c2122c245115517e62118911084917d63a087b90f3517ce3a483d089ff106427f424f915609ec12745ed849e22aa2f5c3e30a6117a62d688a08bcf0f5423845cf87de163c356870c8b1b01f42c688ac8b9b229c0b784990a35160616d85808b6f)) (q (ReplayFast.packedGroup 6 0xb6637b82d90dfd0f3645683cd0b06161c348446b834611aa43bc1a3093e11aa43ac4f102de1ca226ec87709ba22b2439c43905da1c8a252c59709491c9624d846e8e2f1c5c32e86610e491c5e32c86610cc6197438b88bc8e4b1c941f748718936127c382486f843223dc10d486d8412081c341482789aa209a0e4c8a5038623cc0e44869915a0aac1b4834090cf2094453419383260f3a432c3bd015a0e6230dc61b0c320f421edc3db07b20f3a431c16b0c3d1296458816f09e21dd43868709057a129420e453587de163c357870e80fb22b403e8534907722b42c3864d0602188241cc481104920de34d8698906b137426a885a905f017c03080f083eb13ac27a885483df07bc0fa85a2905b07fc0a8482b87aa22ba25bc4b7104d01f603e84af895e2282256c8ad115e0ab4203840f028612b2414c21d11c6087a35ec8a70d7a167a413c4dd10ad2096236890108e918061ef860090470a9414e482185720a7240fc159038d205e1048207079d204e153829c902307940f485a2901f05a430f480d83ca07a41f647d1818a0ef41cc47c984ea095c0c482508843108445844dd89ba22ba01ec8a5007a07a40e2457b8af6120445747b5806a069c01747a7875e1ed4456468385ca0b9c1e7459d985630b41b78c1517fe301220dc7a708361a0c2ce40f3914203cc46c80ec8f8f120416884708f8b01ec077456b98d6311c2b547c3984a30d23e0cc03182d1efe6018c128eb32f8c5fb475797762f3a2e3cbbb17a915c62b885c68d1f2c745984625963a2cda30ecaf51611181e57a8b0e8a9f153c572419b83362b022bccaa7158115260cd8aba8a6f2a9c55d4527800e1f245f24007800e1d5c5e840078a4e14dc2a480071705149e2938bbc8a6f15e429b87c7169115e62ab87c51665155e2ab87c3163d155e2ab87c11615155e2ab87bf15ed155e2a7875915cd153e27d855715a113ee0cd854f15790c5e1f98013062e13ea0cdc54703362aa2038c3f3016201dc10080708a3f21fc30344ab91261a3a0afc4ab02bd114628f845088fb11f43e8446588fa28cc23286251495151e23e85470af228d2018c0310c391f3601887cc8f971f2c3e6480b992a3292404cc931949201e64a8ca2900b324c651480398e2320a3ffcc7119011fde61f85748feb307c61847f3983a30c23f7cc1f185d1fb660e8c2e8fd72ff460747e797b62fba3f2cbdd17dd1f8e5ee8bf08fc3156c5e3474d8e9a2f22292cb3d0a491f7e59f85248fbb2c5459447db95da2c023eccaef1605002e0058adc8faf002c56d47d19466151a23ec7d108fa28223e8ca05143d150667a85408adb33cc2a0455599ea33e22a6ccf319f110f621e8ac489ef10f4561400b887a002c56344bd89ee2aaa21ec7d10a9a15b42aa843d097a29ca3e8c4f7155d1f3e27b8aac8a8333dc2a0461799d2185a30eccd90c391f3666b861c8ec3334c3b04031996200c23e5ccaf006115de65685768e8f32ac2bb4575989a15d22b9cc4b0ae519e662486790e8e315233cc67918c11f265e687578a4e2ee22adcb890ab51d365c5855a8aa72e1c2a94551970a15422e3cb810a91149e00385c70e9a2dfc2938b908e9b1d5c5cf45c78e9a2eb2292cb4f0a4914f65a6853c8a732d2c29c4571968e14da003c7c70ae2001c5a285c716a9001e0038b628f8f2cbc3e2cb1b0f872c1c3e0caf30f7f2b8c3accacd0aaf2ae42a7c19b1549151e5248464833718940cd85570a9e29ac52385468337066c54b4625946215e65028a1a8123266c0484543933202422a0c5790a82150c68145418a82342a2bcc5790c4a150c68046258a823422018c031198a189465d40318062333a2bbc5771986189465c4577806233322bac5750e8e31622bac67918c915ce2b9874718ad15ce33c8c628ad715ac3a38c528ad719e462f455b8ab615ac2938b988ad71d5c5d3455b8e9a2ed22a9c5530ab6149c5cb455b8eae2e922a9c74d176515462a885530a4e2e522a9c757174515463a68bb08a9315242a88527172515463ab8ba08a931d345d745258a4a15242e38b5c8a93001c5b5453d8aee14f42e38b5a8a7b001c5b445398aea14e42e38b588a73001c5b345378ae614dc2e38b568a6f001c5b244f789ee15ac21e8a6f0aa513de0cd8a9a88cb11942ad85510a9229b2232c19b1531024629e809108ca14e427b85370eb10f8e1f188ae8f6332f424d8cbe87931f041e488a282a30fd40cf816902a11a6600086d50d661a62395c0010e551eb61fa83db02ae05423bbc3f3014e022403846df915e10c436f440188021ddc3e1479d87e601dc18680708bd70f542f5468d84f21a323c5c36112220d8a08ac8a300c2016408a478580de02641af475f86ca237c1af465192721e6a327c8a90ca224c4327410f821e044a304c609115d02961fd80a4883b1074458464d8c9a22a2325c64b11511d7632888a88c5318a44524339867222b23adc0010d311cde40388b08ce32014458452188361482077c0ef114117262e488a08c931d7c45646278eb622b2302c171113e181214ec001053918863ae88ac8afb000c2be4407880e22ba30fc3f502a10cde19b88ac86770cec456433d867a22b21a0c34111590f4e20083d289630fcc03840e981d22282079c0f3114103ae07588a081db03b445040f181e22282017c3f1005d07760ee88a6859b) (q (ReplayFast.packedGroup 6 0x182c58c41c3914a095c0e145ff8b2225a20adc15b0bfe229246ec08b0961029e05380a9079d10ce219844b11620fb440d88dc92ef21ac4bb498f9856327c61d8c8f0ae6263624a8c7c9317127c28d490b92160cf24c4c8b1093210724c3c8b1093210924c2c5c30b820f424c1c8ad05560d02472c59111621bcc206410d821623940864863833e218a4c0c7ab0f420cf24bfc5c3115525f615e875e8d6b1b543ad86b10d6a1d7a1a0c8ad0682236419d497b85560fb24bcc169042925de4568977055a22ba4bbc8ad07560d024b2c08f06c116360bf8964895f163425741c1914a12240e048618c7a21ac430496d92da229a4bac00306ea0fb20e0c03f038125ce28988ab0976130c2dd88a312e61ca4453497382d2229a4b8c86b0871237600183ee8433087446e821883bb229c0ee88d303bd17162e288c1117125be1e885910d6e1b443ad409d813a05424b6c04704fe146a4b5c5bb114525a643e8860918316b42dd88c11141259e452815b038919ee33a867b038525960c0840e92c7023c08649618a5201bc085415b82b622ba4afc5c30be525764ac850502f60fb2057c0af0b7e228a4adc54517cd25664518119010a04424aac0eb012603b24a8c2ad115d252608e811f117524ee18482b9104524ae0c083ec921302343ce48ed832a07021d7c3a1075e1b3437048d1820a151c48f8a2c910722b419b891906710e163d583c9070a1e6a0a6cc2b0d5230ec40285730f96125430b8c7d1256323c3328c9f0e8e1d820a5c14d0296167a401c3ff07dd1fde49d84be8f9f22b443589088d9f0f04367875a8f6322bc3d888ec8a47148c46847a78f62220a2b5c7a70fed150e2a187a70ad519e63d386788ae3148c3e745578f6e15c22a8c7b70aa1024629180910aae2cda2a9c7b70aa51f863db87e089ef148c27b44bd8a4612f20cdc0910a46066a21ec5230879001e29187b70122001a293c0910a461edc2938bf68a93024429185488fff024429185571661153e29180910a9d13ee291809109f5151e29180910a8d0416291809102091f6e00587da8fb3002c3ec47cb8f621f2a018c7b100611f363d887cc8aef1ec42bb47478f621d1a39ec54310051aa62a187fe8ae71e9c2b945758f4e31042ba46558a8631b224ac54318dd0f06354865511590686276849507820a0c2868008833b06740d083ce8dd722b41e8873d0d361baa23ac471120611d232ec56915e22be2305c6610cba0fba15ec2bd0c1522e607888cf01dd189e35988b88c43189c4a486208e7b1cec39e83d0929f228c05681109203076448081e08dff22b418385a3067d0dde3d286fe86e30dc41bb88ba8b1b1634454494d915a0e8419f45d1948a1744521464b915a30041b7864a929713c40b78216928722ac0d18275049925060488523156e153a490c489032e11b4490846e927f22ac12b81970bd924f64538275127305bc0ef49298c7a0814466c2750bd90c0e1818bd3176e2efa405c7b1192223a440587cd0e8e227e30b87610cca24aa367c6cb0d9e0f423ebc6751151002e29187d7113e2ad443f89290015227e27b800a90ff07b4550454398ce0f8c6344523915e299c53485430a4622a22a1c15b1149024604888cd114215842a147b790fe227c45647a7988a310c3d387b7114124ae67d8540925312f421e4927915602ac13d88b2903f01bc03680ee839f22ac0d088a504ae073c459443f887e22c20d5c1e5103d060e0d5818306c12496464886907d9247e52281211485246e02687bd114524561d08398922716d42dc83d0839f22944868033039e072216cc7a105b1243e06f80d906712436019802e921322b435486ff8b121baa022c023008a00ba37ec6fd0dfe15840e08485890a22ba348c8ab0d121a041248189114918be45486810d2100de01b802e8afb18bc2be48ff8de617e247ec4cd099523ee4558257032e092247cc19711ef120c23648f584f6228a350c58f0d41097e12f86fe91e313a426548ef88f222ea446c8ab04ea2232476cc911016220c474cc9f194218ec6428c8a83f72b240fd8aca91c322c40b284310bf1237e55b853691b7135c27f464d89b61482325cc0508fb305461344659152192c49e864c820b11f4082846491a32adc27b88a715ae2b640f68abf154212f2466c54300820242465cbbf17a518b6564862d15951e164528189118d017607780eb0f0a01741f648c9915a01ec1b6833e83db2b240f68aca86f730841bd8c22918f22941f6880d00720722462cc791915230e451808f0215197e45488ad05da161c32f48c18236228a372c27b04910c0661086e518450bb618082ed0c4122fe15c841c91731a6c3ad42d98d520b6245bc1ff04020f3a45ac083014922ce45582570312092244fcb7b0caa2df23d3cc430f4e311243fcb7b0d522df2216c42d10fd227658b865d1631226e0b3841c9133097412a88ba8d430fbc24786a104bf24b437e413d9152097c12b87230bee229209bca45148604dc09e83ec912f3064615407380e612c244acc2b1875224e16f8876912322ac13d888d83460912308c2770c2122260d888ba910b323c64f438187020fb2441c7cb0e8e185c3b0854d0cca15b243fc42b1175124e24988b08df72be458646f78df2252437d446b893211aa193c3270c9d1a462fb8438892710ac2498424849722ac12288fd0495) (ReplayFast.packedGroup 6 0x30444568c0119ca0c3c1b78bf3024605340de8bcb00d616441f188a70246164443a88b080d7228c516853f020a15c455f8ad315d22bfc0e08af115f22c4c2b487dd16721f7c29e85530e9a01ac16a86f10b4a22820e0c8ab114e16944508275127d06f63ba88a6835f228450c88d0829b2d0c12d8b40824722c445384991156068c457848308e611d44558239114e22c424c88ab024600a445888b702de13c444d4123914e22ac0d185cc80d72edc5e1854517ae1f9c5f5867f17f61fb4604856b18320532033c02b06420fd445585911162229c24c81a307c622bc24184730a3a144c3b184750db206f40338239046601ac2c888b1114e126445581a307c622bc241847300ce08e40de802b06420fd428e85130ec611d436c89a705820f24091815911520efc0d741238b2222c445384991156068c1f188af09061d8c23a86d908e6147416083c900ce08e44d388a30bb606f42878509047e02140888123038101ae270806b0b2222c4453849903460f8c457848308e608e427088a1046606f428e851309e6228445888a7093222bc241815911520f4c3de84d889e71b0433987bd09b101ae3cd87ab00d613cc1e988a889e7228445383ed101a00e427986a280d71eac3d0806a89e7015c076406b915a22844aa807b006622e404c806b067d138639f88a689b30f2445185db12b20fb21e9c8af11620efe21784f3135106be45384991146176c36c83ed12c206cc0148085022202643c5806b82e601ac1e740678b2222c445783e3114e22ac0de802b06420fd424c81a3090611cc287851d0a121d8c23a86d900ce22ac45888a70932068c1df81af12790efe45588a7034609d42f64067877e164445888af07c622ac0de84990346120c239851d0a261d8c23a86d904ae093c36088a30ce619444d387ab11c2019c1f643bf9142269c451824f04a60b040e0c8a71156228c13d88b10932068c2ed86d9115e120c1e481b313560efc0428173038204421dfc3c9114e22ac451827b0bb622bc45889ab010a136408883c1024a10b420541c181321e2a0dec5b1015e22820d9c9350be9019e40f895500661e8445688c90f3a05cc1e7402b9156164445888a70932068c1f188af090611cc28e876308ea1b641e885f300020efc0e0802b00ce269c45083d3115e0f8c2c888b1114e12640d184830ec611d436c84730a3a269c45086510f5600ac2878509047208cc0d986c10f7a06f21e9c275127d019e2c888b1115e0f8c45388ab0932068c24187630be60f44000802b077e0704239850f0a3a142423a88a304f6176c1e988a104ae24fc0de83c909c2055c0ac8067003e26aa270c59111620f8c45384991156068c45784830ec611d423985090a3a143c2f983d100020efc0e0802b114609ec2ed83d3114224fc0de83c9040a095c28986c903ca07ac0f3867307da019c0b583c91162228c0428111024a10b445d84e1130d1b264558205114e228c2c888b10932068c1f184730a3a144c23a88af03ba05ac0b28067003e13cc45488e509ba216a360c03903d2072a339c59111620f8c457801f085e13cc47286090d82216a0dec8a104ae1b64457879b0f5620d437981b30c121e8445641b382ae06f40d980eb0d46019401483ce87a7164445888a7093222ac0d183e3115e120c3b185f308e6147423a86d90582229c45588a304f6164445884990346176c45783e3090617cc1e8800100560efc239850f0a1211d426c89aa858324d43cd423f915e164445886f309060f8c304840b115a1e943e788a8805712640d1848308e614743b184750db200ac11f89a51142269c45180bd10c5070645588b1114e12640d188af090611cc287851d0a121d8c23a86d9135a26bc1e488ab116212640d188af090611cc287851d0a121d8c23a86d90d9226940e08673114609ec4ac41c1803e22ac0d188af0906095c0d583c90db222b40e081570f7a019a0e0c07b115e120c0e081c7058207ac0f388bb026a0df41d388b907a61ea438d86fc8d9322ac0d188af0906095c0d5851d11621e1421784f30d9222ac12b851d134202ec45581a30f42093c4d146c9915a1b2430481570de126be45089a7114626bc05e80c1047e218a4d7c8a31162229c24c88ab034609ec2ed88af09b226aa4d6c8af0906229c0d188b10f3624d445080af04ae06ac41a878509e61b243d088ac90c7218c1e749ab915e22c447083ed09e2109a4d4c85b10d6137445682ab081d136645388ab114609ec1e4896100521ee40428111012e048c04c81250f1610b44d584e109fe135c26c89a9115126ae45d81eb03ba05ac1e7830d115a22a41bbc86b06ed26a61bb88ac934f1ea432846738f421942033c8ab114615fc127827b0ce604440148067079d2696378823f10c7055c43149a38ca2228a4d0c51d0a26081442d886b115120d645082570f5625543d08033115a2284457807b117204d40998099085a0cfc3048157061a0f3a279c8b109e6109a364c1a3115e1e14155842f081e22a44948834844b1b2411288ba916b15fc45a4425883a05f4212499f835a003416d8035132910d608e811f086a15fa477c47f11dd267618584eb0dd1266e12688e704892666101820510a9265e15b8309102520861f48820854b0a941774995879e1bc4017499387921ef42824991817a2372352cc971932110c3524969962e)))) (q (q (ReplayFast.packedGroup 6 0x3084611837b12ea0c021f7c3fb07dd206643588a88caf195c1f744df89be23f2405c02313611ec640a881911791d860ad81c68d0f0134343426b84d60922332c7610cc9133626684d111751b0e36187b08f4f1b0c40540af934202bc4a047598d861e9a2eac5d50eb1024605789a101211fae2ea87ea8cff175433f419b815e066a2a4c0af0a911ffe05789a10ffd153e05789a10a9d13ee05784fa820b02bc08246ad93421ab23edc9a10fb5002e4d0800b15da2c0a30bc6c30c2d19963618664936b17545fc49b393422baa497c9a115d11abe2ea8bfa8caf1abc29a892f0e15183e35c87368b33195c2cc860e9363010c01749af82ae187a444c15b0871149e2058889080e07dc20540079342175405780070eb215a4293489f8d861f3444f4837861620da4d6c4f1107526ae4d080af0a921ab443f854e8c4b189429c49a98f7a224a4d3c2b906bd26960c0814907d9268e02b80610d451bf639a86fc8ad308fc5e541f1962615a20f7c1ef03e20332413c4d5029a209c4ab885a901f055c40749a195be0814570499b8912209232ecb05162219724cbc4ef0011262e4c68c8e93131b5436b83d0832706640c9468f8d1e155a038c08d061a01c24bdc8ab04ee031c1254977820e052441448e38f7e08ca1b2c36311c60d9229fc8ab0a3214fa4b0cb1704522c624a3c205128e22ac28e889c92ab22ac28c889c912b02bc4518a2f123e13ea2a3c4eb0e5114fe45580c5111906be0578547035d02be501853f015e228a21fcafb161a2252102c205087e22aa424c08f109123b633c8bd68ba30f3c046835a8a8f151c08285d1145d200e452803311d91dee1ba877b1005250e450811b122124ee4bd85a307da1bcc16649358a722c8459a491b86120f3a48cc14507d90d761ad891906b9217e42f88548f5b192c1e9437786ee22b231fc157080d05b60b687ac8a7318fc29c45578c7e155a29ec63f0a791f7e31f87de8a4b18fc29240078c7e001a293c63f0a4d217e4a2885e9007200c1f64121914602ac090811085630ac414e470980aa014448d870882570edc09581168f6319543d88c7918e91cf645485890e79247645582750489030e061804d005d134e2698520922f22ac289889c9223228401c80f28e730c3c39c88ac92030f54478c48308e123ae0b7842891cf21ac398885891cb0b7c46ac49f0ca523462f889668b671cd42d948cd91161d0442a448f8b1e123c2ae86f69173182c45448b58912065c236489d9156250c473888c8c6b2b2431a8aca91372274454472797be1c9c5f0489596462bc430e48938f421b3437045d3992e326440e85d282b7056c4544863915216143218438843709dc10d80e7042921860a1840e90bb099421c484984ee085241dc8b102de262241cc6410c860f4241bc24d10a91f760a684d510b91ede4538275034617322eec08f077a0d6a200c5d90801175e2eb85dd0d2d18fe5a18265168110f621e8ab7157d17565fa8bf3061e1ce445645d3992e10cc64c44b38ba617541f744a3829a12cc42e417f8f421eac4c0817f06710c5e0538316887f18fc45441e783d6079c45d441f91460ef428242bb916210fc25182bb123a107a39ec8a910d61a0432086c48c2322ac05c8257004b22ac01282488aef184445540fb8d3603ec3ad424d861e1cd445641f9993615da0f8c1f103f2168a123c8ab048e23ac12646a98a32224a345c7dd160a2c42344c8ab034623322bac8a306360ef40bd868a892b15d424a45518aea1aa229cc5390aa113de27b8ad6887b10f456c4495892a1cf232ac49518fd156e32a8c251871154e2a987b70ab62f22342c553178919e62a98bc28cab19e432a4573987a15ca2d3c0af0b4e228a2dfc0af0b7e228a132c68511521a2413288a08d0b229434288a88b7b02bc2de88a2906b007c45a481f9142046c05380f08fef0b8c1e78601132d1f6641d88a88d931cd436446cb8fee22aa050c14d12ed0276050809c835706ac45246278d96189a348c6770d211cce39988368f6b0b6c3da43d987b20ae440944f985ae20e2274c8b109d213e218bc00d062d138602684e08f9f0b541f4893a88671134219472b87be0c24153872a8f8b266c45546218c4222b23e1c901114d1e7631c85f10c3217ba2bcc5710af11e163e288a08eeb147442d474d9146020c088473f90fa217a37ec86b10b50fae1f483eb079d1b4e31e88568d93222c43046c58be210e2360c6e1049216c405d88a08ce71604240846c8ad730ec2b9454380a200ba10fc27502d2087a291c20311e103a607888e701d1145e451804d0d3d031e05e80c1079d02be05780c71141044e451811111a6044a279c56b0d511386054818b12191376451811111aa1a4a26ccc2707a7195461b8678877f2b2431b8aca86af0d5c6084353803e00745228a43026e049c45085d111450c8644a857284b718ec34b88b084b32f7c38d8be0848709641218110847f2f7c48b8be084671f0c2a141c186a630420dec6d30d89065645381a31315064628b888f1155053626e88a88277228c13b8110826b06440ca83ce824722e4450406b885a04d409d86f280cf22c424c84231222261a015c8a71156068c5968591116212642918ab7115e18ec1f18c75190e329c24181ed0ec611d42398c330a261474668802b07ea0c845708aeb0fb2019c3a087351092) (ReplayFast.packedGroup 6 0xb6616c831691e316ec49b85e88d8b09fc2e64639831a23c20d2c1a50ca5160e477840c879b18e43624317879a160c18b419f834e067a4d6c107028e07724d2c1710a3525d633a88a8885310b421449679166259643f89d2926f228c029827f1029237e6538746918f05944c348b38af2237c32d485d9146075c4fb48198f4206f44e6481591460f142ea4777902a325a0cfc19f079d149e31e86750a4d1d363e986268d3b216c4ab88568aab228c08c874c8a83228c05688a304fe023c1de895c8a4f24dc25f40bf914602fc4fa44d1964214f2253ca45148604b41a989f3025d10ce33c8432881701542fe43f791161bf21e5c8a1143222521adc019002e006c463432597d61aba18ec1c912ce21720e8c0ab11f5071e5e58545079506c617283df08d9055e2aa8540826306c445288a7031a04c445081570b5a22820abc5a70d3904c60d888a5114e0fdc4538157133e06c445783dd114a120c098882483870154438415783622294457848307ba229c412835b02e60c740ab889307921ef445183e5011e0c94053876c82af22940c6848311561ddc12b81d10386071c019815686b706c445288a707ee13ac0d888af07ba229424188a910d6229c1f288250db2127c24d813111260f243de88a304fe129c04785d506b601340b380a7079e134410489090a4d055e0ab832487ef22ac13a877682630e2c1ca85bb115e22941d2849d0922063424183dd114604c4089808b0d06055c203840b07ee074c0e880f68eef16fc459476f8412081c339472780f60292200c715080104be0978a448cbf2c1404845dd857a1ae42ee46578b1e195a2c3c5870edd18ce2c785350aca165a308cc270ae5094605582508c1f22ac0cb86108adb1a145eb454d84121dda269c26309a512a652286331485129e275896488b722c443e860e88a315342b6425184ae0624128444f820a14da219cbd708272fac3674371811212c2138c9d9193d083e4e889b50e4e1d5c4b4868e8363229410784530936116c2898501115622bc45487a112ea12ec25a84c30982206431e870b080e06c40ad815904e2064428887a10c2509c6138849f114d09c636685bf0b76273445181d50262023c0bd836106b604440fe841304e222c425389a506e212a432f843308a2113a4bac9751141269618580cd06c1267e3dc8892826304c445749758b5a22aa498cc1b185524be02386f2906b0ef436847eb857a1082368c08f0225192605f876c862f24c432440138026005418b40fb8da20a6407d47df8022003c4cf45538fbe154a292c5250aa51f863ef87e08c2f14943f045558c2e15522a6c6170a991abe35787ea8f5f1abc60546cf8d5e302227bc4f7136510f621e89b28a7b2cec29e465b95aa24ba176c2ed1159149e29388ac8bf318f44ba45778b7e15da2e2c9ad116116662d685c51141140e00e8834852f0a5c14c86ce896f0f8c25b426784ca099a1f2c3e50b310e9628183a488031ebc20040a38bf222c204ec0a301390f6618483d882bb056c0ae455781362692266c9ef0aad12ce45189490cb622ea098c11d023e252409884cd088a1c2a199ca45148612cc09b432786660c9a3d8c7b1193127de2bf852893eb228c1de808f13ea1db440b49f591460ef40eac8a304fe023c0ea85468fff1ffc2ab49f3888e11141f649c99392325a40ac8151931087610a8079043914e659086248643306c190443f960a10fa048c0910a7127c62d485ab07a11d6640287588d5b1ab430349ef95e21ffa4f6c23b0482085223ec47d0ae5233e4a185a2800f286400343f7914a0fdc1fe81c5838e233c0e249b597d226d24f5c57f022523ce1028874901f29140968a428e1722bc20788f308111346451808f0baa015426845278b0e1dfc31044d186b6257415e83ff0b1e1c2a1d2c48b09a20e92128c27b04a10e961d282630a41061e0c3880e826322bc08e811f0a4e15fa097ca43025e04c24f4c029116d273e4e788a2910b01dc46e472f992e326434b844d08961cba178c2f1110912ce00284b28bab175445149e7962e1c5c58c49e5962e2c6447ec22911f916660c3859893c70ef44b249e184fe042a086c08f04fe04324efcb17163225a411682290b9527763d38c7918e9276e32a8c8e8a67015429949d9991e15cc4c6452782b2149a219c81d0865256e4ad89b486f32f4c4e843739842308c1b983791175275e09c806a84db09b42f649d5967214f24e9cad3125d174618d85d093a32f9c4da49cf84fe14ba4e6c3c9071a1b824e5c7a10ca127264108c98938f1ab457d49c58d5a18723bdcc2118460dec3bd49c397822f4a3bdc77f0ef527065f389b5180926fe00281da937b305426c49bb966a14e24dcc08f043526de41c85b2826304c445d49b1811e1db2442c2b705391d6644287589043112c22683ec86470c8c41047b5810a044a355c04d01521ed232dc2730a511666103880e850f196c2cc426f9146023c14380f704de2522143c8a3021e0a1c08645d5811e0432143c28712910f2e3ab85d487870f2c1e186aa85db22a42c382ed08c91dbe3b786208da721ac36949a1962e08b458c49759156081413b82449113103c205814d111125063f684f28aef16b42d28577114507560ea810a83f320144c681f891fb08b41f6437586f60fb46108375184507e66478c79193e322c0fc889e8603)) (q (ReplayFast.packedGroup 6 0x130c491897303020fb44058013079d2146450807b0a2622ac1a184c1096a0ebc1b6833c83031d2c1a08181081d1d2e15588ae8cd7004c33547298a2622ac2d688a10b7e117c23084c3097612d426086db05320c8c06483c90f72290400989730cd70f3c40585a307da19ac1a047018b7622aa191c513115616ec45140c98a2622ac19184bb0192130c0a08218864716ec45142998a2622ac14c863d11510a6636d85130e9622843948851110a144c45583430a2206442dd88a30daa0a6401388a50ea61d54506875b0e020c8c12f86ab114d2346257888592e222a2428c5131156009c3eb88a4908b144c45585bb0646228a3a5c5ad11551ca601388a50976130c28988ab0b7617044c288a30c3617bc0b888a90cea1b2c13c808f04291b6e4538027114a000425d84c30a2622ac36d85bb0b822614451861b0bde05c439443498692044a36dc63d1151149e15384068687229c28988ab004e22943a4874b0c36214425d84c3032222a44bf85270be6228c3ce81710e510cbe39a88ad0556286a0f5c8a3014e0f3c02680f6804f009c454416b88a60772013c0270986144c45585bb114621d4453413f914e20341f6816503b9009e2888027078205ac1bb88a1115a1cd409f85131156130425d84c30b7e16ec45389f70792224a0dfc3b7117505ae28988ab02d616ec451418380aa1c120bcc5c30b820f420b5c5131156170c261813f0db622840b588a7004e144c0df84c109761404285817906620cbc19189730066207c50e85a282f30f04455875f02f2170445883d11142229c1fa80a70686117c13f88a1114e06342cf880d03d62114042807b0306088a1e8c59107a217cc34c46db8a2616b4455466b82f21d7a0b5c8a7009a144c0b585ad115505ae0df84c31142004c4b983ce827f009c1e08513115606fc26084c30a2206443a085c3114e06342dd88a30b5a16fc2e088a1133e184c45687ab115e120c155813f004e14443a085131156064449184c3096a06fc45385bb114616b42df899f115a063445782ab0906184c3d588a1093205ac36d857f024601dc03d83cf101a013435e413f916219ac2c883f5108a04fc1fa845f068504fe0ee86bd02e20134023879d079e0714039813f07d9211645081e5101a15fc33dc07b024519ae3a0896e8c7f0e9c2164377915a1cd41bb407380fe01ca281c8af090618fc45743238986004c191434f915e1c2c24184070286168a013c4c10976130c28988ab0a22229c01387350b5a22843d085bf0b761b344cf89cd13ed0d2e3d0899f139a27da009c08b0025009e28988ab0b5a064428984bb096a1304453834b0a06117c22b88ad031a22ac31e81bf098622841a0881112e60d3c422866b067212bc03b83cf07e2009c2f9867b11a210e21a7c8a7031a1b641a78341115a16ec45180a7110a229c408818d00ee0f3c01486bc910b0ce41c289f68cd7228445688ab11b219ac45080a711ba0f3c01486bc8cd716ec451434f914e0d0445688110e821ee41a783470b760ebc2df811311460ce4487857f01ae04fc0e54503915a140c2d688aa8a0722841b483408697144c1a5866b11410d2e45688a70a2622ac0df84c1098625cc1a185bb11450d0e05384e1110a0f3a191c973079d06fe28181bf11620c8c0df89230976059c41d88a6837f248c289850b0a0212d42608a491152140c455834308ae117c23480010b5a22841a088a7115a07bc1b485c10b76228c2e185bf130a07742c881710f3a071406485a3119e15fc01c804704c201a406681bf0e150d0e4918513096a13045248503098612ec455829d069616fc2d685bb11420d041a18a4686970d2c1a085ad1141292e24f86388a0729244568a4a8447140c111822b1175292e15388ae8c9b229c0c6849f0c9929262888735098212ec2618513115616b445087a1140226a436689cd0b7e291e45389f79146023c13f8a1d12b9150e453849f00a627da245c3ad091506760ce8542921722b4485833a92cf15c44538ab7157e259a520c01d002e02142d1836083e707cc4534a3f914222640794a3d86120ae43af4a3b86da021408c80a482d705ac4d74a0f8f6a283a51cc8b102ca07740a38422946f06bc2b88abf13a610fa51ac8b105720fa42e24a33993e227e3a3889e9463063424181b08c4312bc03b8620945712442374a29887e14f23dac8a302321ed2513cb050ffd1ec63d88c9693c3228c04489e0838b07144524a2587c60f7442c40c3879e1a0c0614a23914628bc48f854894430f5424c847292032edc0e3489f8f9a227c332888f08a107ee5648acb114e07ec4804a1f8292041c10b4a1d82c61ca209fc0c9027e07720bdc4f5011e05ea466c87d1199286e1268369068128562d183409427081448e40cb8196051410b464d83d2012c35e448b89161932508c8ab04ee22dc1254a0f91461bcc216804704e604a42944a0d8f361b544c24a0b8e6a27ba504c8a10f66157c2e4428582de0a12397c6350e5d037606e89fe940f1e840de8650940b1a6c12f4a03888211144a4486190c2101a500c72d133d269613c89a493ff02a401741e380be078a4fec67f0fd927ee0b183ec93f3063440681e293ef09fc3b949f5915217dc2a583b50c9d27ce31e888b0b6527be31e89d990d61a724c3c8b102de261a4d9c19f079e01442e6490183e60fb218bc18d1201) (q (ReplayFast.packedGroup 6 0x80c2ca405d857a1ae41af40439146047c1db81108027004c45185130b7622aa013c7071801004e00988a6804728dc4dd40138686130425d84c30a2622ac2888013115a16b44508893135228042df83c913ed004e01184c30a2622ac2d680131141008e4b98343098212ec26185131156144401188930b5a16fc2dd878d06962282011c513115617a4289804300ba22ac011849911621f4c3ea89848047144c45589230a16140425a84c1004e2294039804300ba214c0c0884302ba02a44578023014e0e9c2df85c30b8216444588a0f09d1029e19c886902a609fc05340238a220644491850b0a02144c45584bb096a130401388a5068601cc021805d10a60604421815d015222bc06485ad115e1ee430985c3075e17040bf85bf067216441538471014e100c13980228193130425a84bb0986144c4558923148216fc2e185c10b2222c447083d90cd502a6457845908d2067c1348813054e0cec20780a907c61632054c1430afe16fc1a4404382b612d428988ab1246170c2e0804304d20c4c2c88985116200041e7804d0d89008e45888af130205fc011807901320204089407991620fb437988c680e70d0c28988ab0a220f2444988ad0086144428988ab004e22941a183c9112601cc32285ad1142130425a8843062622bc0ae80a9079e0134288851311560d0c1e485c10b86164445881a7004e229403983130b5a22844218645112622b40ae84990c3216fc26084b50a02142c1d7833d019209e408080790d9503260f7859e815322b415383af067101e613280ee80e7144c455898500020f3c0cf804d00e61f4c36288b080e7144c45583430b822064456804380e6009c45280430be222a2021c3430a2622ac2d688a1096a130425d8109028a0db42888513115612d42608343020e0f3c491807302b609a402185ad114201e44c240438a2622ac2d688a101520d0c28988ab0b5a2284039815b098212d425d89230022039c20384090192114c02189ad130a1a6c2d186b4828b099c35a41098a262614455410780022612073c343098212ec28988ab0782041c457804d0686144c45584bb0a02142c491836703de26141e082970d320af4458842101ce1a8a083c6b51309039e139842c819325cc26084b50976130c49184070812115c22989ad0cd501e645380790d62115c14b8406814f029c1e7804d10b901e650085bf130a000435883cf052e011420384090682114c4d6892a80e7144c455805d0b76228a02ec8a70a26009c45588a500ba032445088a90c7a057441f807b12e601dc03c84c1096a12ec49185bf00e609a4457849b08be114c24c8407081a0cc415383cf1016208422d897d0e6d01ce49184b500f20324450805d00ee144c1348181115e25cc25d85010a16041c0738073124612d403c80c91142017403b826901ce12ec2618145021221ba0a2c3430d9a248c25a80790192228402e80770a2622ac4548027114a09a431e815d115e1f5c260850b028a075c4c28273028e0af43598a38828f1d6c14b8267055e101c0c281fd11dd01ce4d68409081a0cc4153847909fe0f3c4a4804d00e5041e49184bb096a130401388a506860324450805d0a2622ac3eb88a90c7a2344230807900ee09a403d897307da011c0a2898500020f3c021840707820cc435a407384fe14a202ec0c911420d0c26084bb0986144c4558511114e06042df86cd00ba1e8450089cd13ed01763668513096a01e406488a1115e017423c845308b216fc0c883430302229c26085010a16248c08384b50982009c452805d08a622a428988ab0c7a032445084610d9a121422c85c10b7e06042618975115e229c15383f900e60f0428988ab0b820d0c01388a50976248c0c8827911a612fc0a2861b02f21fac14b40738292011c026815f0c3626142a583f50bde0f3c0b88073028e07720a4c45308b216fc25a88a706861304280850b032221742cf838503de0cf2083c40906820ce40fe83a7070a12cc02381ef0b46041c0ee414783e60fb20a2c8ab0c3217bc4d286ca80bb130425a814513021eac28988ab00f2032445088af1246101c15382ab078210342df88a7068612ec280850b00ba130425a814513021e043d087ab0a2622ac2618027114a01e40648975115e248c20382ab081a16fc454863d114e12ec30c85ef0d9605c413c8147008e155c10c41478f86051c417885107d901764c28179052e22c415e815f0d62211424c842b086201740d3814b0199051628988ab0986032445085110b7e06441a18181114e130425d86cd0c2627344fb40e782920514073816b081909a645784590a4e067a105c20b115e046c08f85570b05099e1e0869b068106062dd88aa82bf00040268844804722bc45083cf0046010c40f863f0819010e011804308b2115c4ff415d895e1f5c21c40c98a2616b445540798a2622ac03c85ad114101e628988ab0b5a144c01384c3096a130436d8299064601e4064818108c20fb42bf8973014e05740af82690a02004c45383cf033e013401180f30296099a230c74b06d20d0203cc513096a13041a1829906461c04394809b00f2025c04a833d08c2228445588a70b7e044c1e483ae8e53144c394807b14751ca645085ad115511862d688aa8303144c14c88ab0b5a1ca44288513115616b445085bf08a6117c230832301920a6436d84c1096a) (ReplayFast.packedGroup 6 0x2adc4b381a30d12247448b8aff127e14742878cd10d1622942dc879b0cba156451782c505921e844ea89ab1802154c21f89bb0d0a1f9433f88af0f423004456825d04aa09944538ca7093609dc04780ab0d721ee40778937114d03be38686e30a5a056c63a890900861804352815101de0f3c642816f09e20ae421440e786c2170c4558741052216ac50c81af0ae210f4450891f18662cb42a286d70f7221f41f88205040207fc45b820311522bc466888af18ea1f6c653860101ce240c28e87750b721e6c4cc86fd145e0b1416482c30f3e22b46008afd0d16259c32e89d50aa6042c24d883110661fe43f488a7156e121c6428c99135610fc4dd86850fca19fc077859705c6014c525847109422294242863105d5042e35c87b90e561c12073c5c311560d8405582f703e6170c1b088ab04ee074405583f1040222bc30088a9116e07fc3a0808f0dae1ae43dc8265046219cc07385c311560fc445b86d70d721ee416e82c50e09039e32980e7021622942ac83a3058e0b7a085c10b0b1e0b64184829285b30fc430086d70f720b1438287f705e20f04456872d0f420b62085c7110e1e01542b3810a85ef00940d188a685d719f431140ef8a8a1c0c3738bcb176e2f5c5df8beb17a61b3c4e88c0501dd0a4e456886b0435042e17b810a83e7170c455836104ee0744452855901560fc410088af0c0222dc0ff808f0dae1ee424d883110660a4c45382dd0b0205cc0a981a3049211cc242847905fa097412a88a9114a106c10286b90f7221f43a08715050e0d9c2c782eb029a21ac1a088ad068e07ca175c2eb08c90bf62cb86f70df201542b387ab02161a7c06c8347067d0bae17e82eb0ed50d9e13288a50bee04f42b1862b090d0d862dc88a286bf0f4c1b78c26869722ac45b889c85231e6414842df8d721c1424f88a6852722ac45381a30936194c45742918b8622ac28c86d707e20a4c14885bf12260b1445182df0936229c0d188af0ca60b9405942df8f7216fc45586b90e0a0b7c1f186a9114d0b7e16f88ab0a3221f43a088a70346224443b8a130693131c42a43398b7e19a42f6413385821e6c2df87ab0645034e45783ed0de604ca067c0cf01a60ce21a1c5d70f610cf624c83e708e50cee0b88546866322bc24186de864722842bf867b07d90c5e28683168633229c24c8938862f0eec00441c5914a05640f281c48627163c2cb42af80261ba214fc4f7159210f425e8aa315422414565404b8096229a07cc9b3114d024614c8090814f03e4053414b829622aa14cc54f146d0676008819c8187067c06140238a9e008a13cc9f5114905ee43e817a84e71b14453426989320c5a131c3ad09a5086e2c388ac82130c64084421980f628ea105c263091507d639d874c81f70a4c07d4103820630820bac01b002e07ea05bc021003a07ea04fc16702ea1072046c9b11145019636888a280af229c1c9839505ca0b9c05988a7070e222c02b886d115202340b7816902c622c43418065016e229c1ca85bb013d02de50586ff115d02ce45588b7111902364538395011a16ec04fc8a304fe086a046c5bb00ae22a443682051116229c1c58387071e0e54451808f0226027c3418065115e02cc451838b072a229c047811305ce0b9402b88b71152081444585e90042007404f868300ca0fcc10a886d070e0e4c1c7808d07c6119c22e8147042e1e540fa408d92fe02343ca811d0b2227cc19f88ad011e222c10a81f5104e085c0a08219041502ce37f87350da617a41f18268813f0b9c1728057116e0e2c1ca88a71146023c089888b040a22a410a897f10da0e1c1c783f5016602dc04f85f30bd222bc3da8269011a27bc4568273040a222c4bf85f303ea1f4c4c242738042085c50f814708aa1822134c57f02ba27bc34e814d1249057645884f1084d05563c1825e811b008400e88b109e201e202bc8a7070e0e3c1ca8057011a22bc1f08151030e22a40ad8155114a18f410a815d0b4a086c134415d914e22a431e8215114205742dd821a84d305742f4421584fe25aa0aec6ff124a05340ae408d8b76228c047827f115205a4445863d04d2085202bc88b05ce0b9416f88a707160e3c1ca86d90d060fcc04684b10b76228c08989e104fe024c02a80570532242427e88ad115222bc31e886b0c4209a42e1879104e617fc3b38769116221c437e8a2504f109ce2e8857506c20af41ff877f04e50a662d688a084f31bcc27442738b1e1c32134c4f509d61bf2133c4ef09ca079a10dc8a3011e107a10cc49d001107f6240847483e7265c06641b98d3a215c45883e30d4d06161ff86be828f077c0a38918830309d44bc417f87be19ca0b5c29f0561026e02389f8812b22ac28c860e80db025403682168103026c040821682670aac385410398460dec1c04101915e12bc03d86f3111103fe453827b0bb501ae03589d702661bca07ec0410a5903ae0dc81b701d5029e08c80ff0206040407e80a682bf04643c24077915a0e8403b8338829709dc45b824482930a9c204404b8d7a077c02589fa828f077c02c851a828b05c428d414380ee264208ac0c71121042603b854c820f223c45540ef98361fd427988050f96055c3328747193e323c4c6856b06de30aa073c48508d9032645488ad10d622842c4873d0b5616a437540a984360fb2053c1d70b3e04541f64073840a))))) (q (q (q (ReplayFast.packedGroup 6 0x5640c58153082103ae4ae84af031e0e14075418f90fa228c047895709ea1324454895d0f3a0f240b88801038505ce16e81b082630fd4425884710fa13d40e2813082730fd430c88a5114e063c241801307ba07142398867017e04c636c88a70922127400988a50906228c2d681d5114a054c0b9816702621d7c4568263027107560ea830b099206c20eac8a7114609fc047895d07920e1444982c7115a006c084818a836322b40ea83c9112502fe1ee8473036202fa210c8ad0616285220fc483031a1d8a179c68f0ffe226c17942cb85961c1220ec1ed114d105e009899c848b16fc2d68244881b27444da85690ead102615388ae8387229c0f081c303bd101e15e86b30b89100e0298646827f0634010801d0032126409f43f793e6255c1fb416d916e05b41e743f988a214740ab426185ae098215fc2bf11710dc6610877918450656453805303290a0e45b837084a32634128400985060022024c11b0092045a1f9ca4b115d0fbe4558519124d061639c8735030a0d921ecc65d13a90796453818903c90f5e27a84bb10a90bee02a82fb0bf90f36451842f086215fc1de80f712b224ba0c2c369115905de15b817706c9040e0c2810282470f241c282c102450e4e3f187e50ad22f5a150c8ad05420e4a1ddc1af0a6d0e9e2448470872b046404281168727008400d8a1511590e2e55f89d2870f22b40668340853b0b5414e438180ae21921bcc3d70a450d9e2d288a086c304140d7834f945e169450c42618a32248209cc0cd0b46098409c8910869302e42de88aa868f2c44592433d979615141bc420b8c6a082a196c3e30936105c39b430f856e208a0f2c16303ca025a0a1c56502850b2e165870e860b22a431e872285fb015424d851a85ef13d42514147828e20a2179c96106650bc64b085cb12d10bae24d847285bf0d4c31689bf03f5012e0f7804a85bb135418584eb09950b662c8810a812302bc578861d035e22cc21f88a90c4a02444d08969000a07ea158c3cd11510a8e15182b0859b10d421b843b12910b260d185ad11550b1e45684d512490b0e45f88b08573004c19e4293915a05344a888828523233445840ef97a627440778be084e70b4446a422193420882128cc8f100e28ca11dc4810bcd069e51686ab142d066645381a7009a09ca069c6df01a6007c191403783320b6c01b423183462392114c2290c9d08be45086810b1224cc504422192d2000c4b083ec841f0134453419d816a00d40ce4097914e077c46b81e080df01bc04b8216841718b41f781fa83e71d0408541d184ba14820e6c8ad07421bfa0e5c8af055610bc4444033806603ca03fc3a1064501d603a807f0961034e36f80d2835722c41ea849911c2228c21380790afe027602380f680c70f1c031405b813a065c02d8241116222bc034c4831441016e04e88b10b7621d4451403983d2011c08d803900b601a204ec5bd032e027428982030f9215dc450417b8922127445d41438e32165a054c4f502f62904054411f879e18044d7409d9152027424188ae813b19a42e085c30b2223342dd88a3013a16b4450825104ae09ec33385bd0cda19bc0cb89f3115a250c457820b039622bc4508257114622b44a1827b0e721e242f9879307ea07341fa88af115a228412b88a304f6065c27a883d011e24dc03880430286180c18288010ffa21cc08f41438bde16dc0e8815b0356200c408895d0c020f3c1e38609054e050c0f341cd8fba0cbc038818b054e0f7c0e641cb90aa209c047807103fe010c0f981eb079e046408e804d011a00cc1e483c7075e14ec25781f7119e24941f6820f065a056c45781cb080a11140f3420f89ea1d7410781e7117612442cf420f888a08bc27f41f783ca05640e541f3915e22b418482a702f216bc1a041cd869e0d020c5c8a303d60f3c0c5857e82f322bc15386f4828707dc1a0411f8b1e1c3a04ec09d090622ba04ec5190cd217042e185ad0b76090411d850f0a1208dc2de866d0cde065c0a188a90b82170c2c889f3115a16b445085bb114616f40e680f70232047c0bc880d03ce204404e830f115e135c4c1409d915a1a740a688af013a24241558983088a0c2420783cf08c613820bcc5c10b8616444f988ad039a05c42d688a10b7607444af8985126e17541e485a102f2262435981f31419050e45085911146143c284820f0e6a22b44a188ad032e050c45181e5105207740478221044e124414941438b4617cc1fa88af114622b4187814304620cbc1a0857f05210a4e02188ba841f1644107885485230a9c0f542318fba083e27a884883e71b7438741cd82e217042e185910b5a22842dd88a30b7a01340e681d1130a000404e8909079d07462f785b70ec1062e453818b04fe01343b8416191620f5447f4151840a0d22085c87d0e7e251442a40ef93a2083c3908bde81cf170c1b08741052216ac45080e701de22bc4558277011e02ac36b86b90f720fc449f88a50ab20744481851d0a1e17b42dc879b04ca095416282c90f421c4438288ad0e361b8c26e852d023e046c0ad881502160bec17a82f307c2187c238816111de168c2bf844502a107462d588a10b860d8445580ab01ce2234453415185560b32085c9090fed03be07383610b8622ac13b8741052216ac50c81af0ae210f400588a10156247c6198b2d0a8a1b5c3dc83f1114e) (ReplayFast.packedGroup 6 0x5a406544d38d5a10d20a4c1d70291133655f842889570f9434184aa8997126c24f870e89472c14251446f856221fc4e3432d865a11ba264c3c90f7a230a0d3c3b9034e06ba25ac9c70969131e58684be898b27441c244c38a66181428f856e898312fc1588b0c896b2c1458684b506090c0e2b68302897f24d40d88434897705d439744b3960a12ca0eccbbf03b10b7e4e382df0561128e4e384a28673271c35641d986720762259caf10df612ca25ccb05161a134418281b1096b2bc44e244b3886a06c449a44b195e22be2160c3c9077a0b021cec2d7073a1f421f3c3e7098912ae1ee88f6845b201420984aa814b0f743b7899c80df021c116806f01490e4e0008cd0812328bc1dc8af115f22c3445488a3012214e440789de8107228c04181190d2501f63d583a10f35006e00d8019114615fc056807c84b7175c12d85df0f610c0e2098303072512ae60c898f113d128e586843484a330643f78c2b09e615ac128429187c60f5414844a180021a720e2c8a50906071224bc8b109320582246c35303f50c3e5df830e8917228c1de89ea890f121451044698d1e06c426644679782171a13ec3ab04f9118e186891a88c322ac05586e480c713bc031445f914225240558a3e88b312644754457889e271222ac20b13890766209839300bf15a45e9402d80be00b40ec44539146023c282422789ca089a027c8a3009e14ba223c8f1114d089e113844711b5105e054885e83ab22c427881d5114d0b46101841683fb0f5424b82d103f9016645381a3127a01643db443f8d0623e204ec8a3023602721f9c3e307e510f642b820510e910ee2b0860c8463146411841af835e196c55b83ba886b2bc421a44378d5a10d617d8b05138910b630586590cc61c7445e404b8096229a215c3d306d1075e453805304f6075a214c9d310fe0ee21b4c65513ba22ba025c36d06d2012a20ec9c510fe0aea208c8a304fe258a204c8ad060e2492201caf1144d0f6645381ef03b90656453827b03290e1e2df8a1085970b4c32e428f87762712004c3c700110a36029852a83bf07bc0ef859f02ca011c2d1428b8f721d0c3b542898db20b443dc82ca808b22b4146828905160a3c1b58387054e0f3c0228925088e089c27f41d583aa22c21dcc1050cb62adc22743b58562271c20e8aa0842f1f6c10b4263857e0b4c345865d04c502a643e80a88337081c0cd439397da1b3a1c2cbed0f5d0e065f686ae86c32fac3d7433b8d0a0e4a19cc68517b10cde33c8392861f19e45ec4305964614f217dcb2313750a7e14f8afc85e30a7c57f400b853e002a16ec43d15f90b4e21e8afe857f10f400540af815e181a15dc0af0c390ac60578afa835f06bc2bc416d835e15c2082c1050af1054e1f18152826b04d40b64283801a0a0a14cc2990cbd0a4e20188a6830b1d040c240bf860e02fa13ec86b0525057e0af88a080c709f4031429b840a0ce20cec2d3033903a607488a0835b030416d81ad10150a5e24d82fa827f04fc453415187c605420fbc29b057d064e59581af0ae210f44b381930a4a275414b81f6855f068c2bd42a1855e2adc14f82a106c2259c0c985ad14320a5c0fb8a290aa50abe2dd82a185420d844b342a1965a2adc14f819315fe149432e89d4852f2adc45388a3145e247c4d54295957e06c44e9410d877a043210bc68b042d026604c833684c727542924229857a264c387421787b21492103c1050ae107de57f8afb03e107560b782ba81eb046403d80f4836326840ba863505e1064e0058aff0d15063e24681f68317228c517891f033505ce184830e82c722a42c4888482b32f2c5e9895a82a70f542f5833508b5052603a83ec828322a445286750bee193c1da8628800300042dd88a282730d4c40785cb03b5047e08f88ac826307142bf411f86d2260a075c62d0c6a1a82065c193023d000600088a6817f0e841c04001800217042e18591019602fc275830b055e22ba065c8ad0d9222a205fc5ad1142170c2e085910b7609fc04784eb000216f426384b9099222a436488ad017e0a842048131143e058c10b814101d502fe00085c30b82164445486c9115a082410384c9097209fc04785bd0b7616b445084eb102e07ac0cf876d009a23041e486cd017e09fc04786b912fa168c06581630f8502fe05f80cb02c6070a098c08f0afe1a54023842081d7052445740bf915a168c2bf8983115d01f60238694800300042d688a08043228c02989ce800300844c280011096255c03e40018412081c26484b9098e00842dd884b12ae26140008817114e261400088a3011e16f413f81eb011a010c460811d077a0f1c35980bf052e22b42108341115e21841b588ee80fb189c45784171159008645785bd10fa16ec4518021114a13d4423884b027216b403e80eb099222a44ab879d0676229a075c84b109a20fc45386cd10fa24dc451827f011e255c43d887909ea22a42f8879d0cea0c140b887fd1002085c11486590a8225741e486e10e1e1e8c2c5871f0e2d01f60098295108e213441f887b09ea22b418586e9040622a42f88675087221cc18284bf00fa0ee42c984ab0d1902fe04683c911250086453848307ba004c1fa887d0b76228c047884b108e20fc27a85bd04fe063441280bf08e61b642d6813102e612e42648209115219d415880eb114609fc0478021143e)) (q (ReplayFast.packedGroup 6 0x16ec45782ad1146023c4a5809d020223f413e8723087a17c42f9405d8b7601dc052821518662edc04d88ad06de300400d88af18ea14bc5958c11114628bc49b80d7123e081c5e58429057e151436682d30d16185c3f3867f0fda13cc0008cd10b7a16b450c80d51146023c021809d115e033c1ea816f09e2063419880690afe048c2d183ed0646090c126878900ba086411583ad03ce070a06acaa109fe0ac40f889d504663064615856b0a7a0f4c325833d177e12fc5828b0c814b026c4568077003618f429785bb060e22bc1ea84f10932228c49b810d014a09fc04781a1015a0ef42ee80bf00aa10c44a780430f161e543668507023a0dac41380cd03de23bc20784150e360f040aa870c813718f400083f680ef22bc00d88a5031a14ac457801b0c7a14bc03b80d5093205bc45780cf013616ec45140d58b7622bc452818d003601a40098cd1115e01dc456836f18022edc29788a5031a071455184bd03da006c63a84f116563044517893707722f2c57882d30a8a085c32e8af90fce275433f82330fda30646158551014a30cc27f856b09a626345df833d0c960f4c63c8ca70f4d026e45788ad055a0eac452818d038a09fc35582671192026c1f640cf87aa13c415a842f08b10296183854080ef22940c6801b00d218f400983f6803716ec00d403d863e0dc43bd855d0e3215f200dc63d1162035445780cf0a5e0a8463a8a2f01ae10a401e888b0c7a081c451827f123e24dc64288b1165630441b783ab00ee2a8427f800119a20fdc60084b1160a0b2c57884b309720cec245867f18321fb46158551003630cc2b580a5049a23242de85ad013a286455b89c9057611a40ac40a586de222c31e8077154213fc01e8a2f040e14bc06b8429115e033c45880010596228c1fb84b1097224dc6008b2b0966006c61982a118ea334413f869d04fa01ec05240d5915a00041fb40a5990a30446538251139216f404e401b860e006a03bc52f019e0eac45782ad06de228c35582a118ea28bc06b8429007a222c31e8937040e09fc48f8c8511622cac608818d04ce029466883f71802232458282cb13aa006c61985bd0b5a027450c8ab7139211bc6538250803722bc156848111461aac047801b0f2a209c25680770c01029600980a4819f22c4084836f182214bc49b854517962cac5db8a2f040e0afc06b842905a61a2c30b87e71162228c0678c010cfe1fb463a81cd186613cc06a8cd1007a329c445891f0b5a286458282cb13aa08cc60c8c2b0ad60da41e9864b067a2efc55b846e8213042445641cd8f2a14bc451808f015a22bc1de87b500362724183836f182224dc2a28bcb16562edc5178207057e035c21482d30d16185c3f388b1019e300433f87ed01aa33446538c751116321431e8827023e279458282cb15e2275457c8233161a306449a8c2b177e15440fc40d7945e081c55b8abe81ab000445840cf8c7a00041fb403d916209c45958a2f040e2a8c1dc82d3115e14bc06b8af10cba275415088a503da2be4445863d09fe134c45186ab0906063463a893704fe32144588c1106de0eac156810918020354668803d039a228a01ecc3304ce0c7446488a5192e272401e809d03d20ff4067431d994e0942138c1091159099e28188ae81af22c4133852f15e20dbc5958a2f040e0afc55183b905a61a2c5db8617126e2f2c2a287e7114a31d40f68c1109fe271c0f889d511da0c943f684d3177e0cf41b0855111623044138864b0ae614bc45788b104e2035466888a3063a14bc458827101aa3344445863d01ae329c619842a863b02fc61983d3194e1b0a133c1091159073606b80be821318f400083f681af2294241818d038a228c047827f07420c1c1c683970036141c0e684090a82019402184af01ae0534133831c81ab229445183e502120352138c63d00020fda119cbb71796151421941f9900a0cf4138415982b207e2098c131046514f64c68c79194e1e9a29dc8a3123e28bc511841c8a730a1c12f445588aa1a3a29bcbbf067913fe5178ab7089d108602a85cc81ab228c13f80d482631a3c27f40d5915a0c2c45188a5031a120c0e284d5023e04c40f582a708420d6c0f4809d01aa033a263cab7004511be0b68abf0a0a152423784c682b32f040ac87ac8a67082c011452f8b5a2282295c88f00d1140e1268463104e0f842814529926a1524293c80f070b148c4ef43619822167402f8c1883b330443f987ed18320dbc5ff81d880bf0d8402f838480ff007c00e8017114202b403f4523948a178452142518676122c33f825081df2c145e58c11094627145df80ef17a60e1460c859c84e3227c32582708a43228c04783bd0c91113658b8b1901a2198432b430187a6325c64c8c27103a1134180450b808e1a8a245cbcb0ada142a1edc8a3015a122a161c3db0585048e45088a30afe148408988d90245148645088a3013a0c8a28fc8b710e9146e02389a301ed07de5e08bd312b50726513890081a32c640fb8b16819f220c06780d103910b36458885b105613d4212410f9146043c0d082cc8a1b23240b0450b8a8a104a282c965035d140603d822289ff24043df44fd915a30041b788e285131ae414444f7816e0cca179ca19077622844e282f2865b0cb44124457914a2a84316845689d721f447344e1914609ec2de80f6821b043445144dd916e) (q (ReplayFast.packedGroup 6 0x137c4a441e7912e079a0f7c01108a100c60188809034218ec642419d98f206720f5cbcb0a8a1f9a08fc8e1023d079e402856b0306262c0ab8c9f03a10786279856b100a262c0c181dd993e11440e8c747002107363a987550a7105064528279125a05020e2cc270ab5070e32a8806837f195464841a1931a201a0cec98d1921066e60c87f2831730646164185857e1a2a005c00b0d15060e66887ca805f33443e6401199a21992006c011001a067c3928709005d052605e8148812f1a74166404d812e013204dc4ef013505f6008852080d30634034417387720b7a0afc4b3115105761ee829082b302f414141118a120442057c11b015d05561678172828b00340ce41278606122a08dc1af056103ce5178aa10772229450c83cb098100b6016811b12da08d407941239146046c02380f6823f228c047815d07b5047645183bd022504260cd89d2820b19fc3f740dd86fa1c9a053cbb70a6d02362cb82fd0e1d00e60c6827f0071022e3dc86cd0625019631b809680bb18b410582a90b9d01360ee81e10936060a022c3430bb2096a004c065105622c431e8009115a21ac39a888b0941002645785bb116218f403283dd07ee30041f1859b1116042400485bd07be01c457887db088e2f2c300827519a20f84082836f190a30444518a2f013a14840f5808d0d56081c619811907922edc16e841b0d9a16b43458ca71432062c282865d008a093441b879b10f6016c3cf83bf15420f2c25a808a808b0194084800900e21804451804d0b7a02341f083df04ea07ac458863d07ba0fdc1f8805d022204140d180a708ba037430088a3009a0f84248845d04de135c02240a7911618f41f1811d0be612dc08f80a6823b05143ce404589ca0112084c5ad1141017645886cd194e0172082c00900b62292048c523012100de0268036820311e42488472815312bc0bd84d7121501f60ff818680cb16ec0048275115e16f42d688a1013a228c031808f00ca22bc00486cd0b5a228402d88a50b7618f400083f7194e22b402e81110201019645885c502ba1264278816f00f22384249855502320f6c1e480650e6a224a02ec5ad1142002431e800107ee22b4038836f180217042e18591072616ec5178207057e016c550810508520b4c3458a191146247c15881f104ea22bc2de809d09f6023c452888b088e31d46088519048230cc02e82410b82170c2c880010b7609d42d688a1013a228c047888b07921e24046885507ae27b408e80a880bb01f4126895f07ea1e7443a8ab702e232144f682f700ba0cbc08c810880fb002428c8c33048208dc31e83f7115a0dbc6008591011e228444588af088e2f2c2de8c1100fa209c1eb815f10ea12e44f689b9190a05a40458925176e1aac231411d82d2118a045cc750fc20cdc476867f1282022a031c49d00c5044623f84db075a0742080c8af0012111c653854505a218f41fb8c011146068c5788a2f040e28640c5850515f20b7432e82bf0d1602fc6198cd106de09d404785bd0086247c4458bcb18ea30440808c85093205bc06780691442018c23b8aa108f22edc1e587e109721f9c119867f18321fb461584f30ad626343d38c7907a6192c19e8bbf156e0f6414c850103f504064578009088e329c2a282d10c7a0fdc60088a303462bc451782071432062c2828af905ba19746688275011e16f4021809d18ea304408884730922127406b88af0012111c0d18c1118ea16f413a809d05a233444518af1145e081c16e8a190316141432e8af90c7a0fdc6008545194e04442398491011e010c24e8225057e1a2c05f8c3300e20dbc48f89c9020222bc0048447194e15140d18af1145e081c0c5850515f20b7432e82bf0d162f2c2de8c75182207b43e481ff0ce62edc3f087e70cfe1fb42798759131a15ac6158c19046613443568ab71445040655083cb0972154c1288ab705322b240fd81d309c209bc26b8100822328bc10382bf05ba1a2c45180bf18660dbc0478043179612042418479176e2a843f083cb0fce12e433f82330fda30642798c2b0ad626343ac89c90aaa01ec1b683c704450426517820705a607c451189c9057e1a2c451891f03f62bc425a82990aa60942080c8af0556280c20740d780f60db411140d5888a05f422081bf0309022e63a88af0a8a27241164085878a014c1ca407781160a3202ec8ad03d60a9c1a08345069a044a00dc8a3010a049c0884009803600241ea88ae8013006c24c80d709e216ec451800900ba05bc212883b042a14bc45788e1092615fc080852f0b76228c02e801b02de12642788425115e23842bf80770e6a0352080c5bd00cb22b4451808f0356010c032836d00f60d44080833e81af006c06b83d5115d035e2dd801b09e205bc02e88af0926126447084250a5e228c2bf80d70a5e006c24c805d115e23840b784f1084a228c2bf883b06a216f403240d781ae085402e801b09e214bc2de88a3011e22b40d58043048623241b6807b02030eb411140d78b76017431e801b02de21ac03b888b0026126439a82cd0a5e20ac45788e1114615fc06ac893079216f403240a5860e015c48a4077803601dc1ea88ae80ef017400d84f1130e14bc45783490b7601da04dc281062d01de451827f0799017644580770cea006c45780cf07aa18f4297809b115a0174240800112fe08542de85c10b22) (ReplayFast.packedGroup 6 0x228445585a5114609dc0ba8107048a068c4534175914205d43d486cd0bea1694451853f114d05d60ba81071156089445182771142229c0d1824482eb08742a28bcb165a2edc50b816d046a2a840d782d3030a185c3f38225145e22944508ab7077605cc0f889d511da0c940c8822b1146229c29f8c331156018c0d18c11115e16ac0cf81c1044208dc284836f18021fb411988970ad6125463a817510ea229a0bacc85194e00c401687ad192e326422181d0828328bc45181750281047e4518277023d08d64558225114622840c8821d0456229c29f823506de2f2c2a28b2d176e285c0b68ab700ba0b4c0c286170fce30cc0f68a2f18222bc432e8af913aa23b419287ed0482086c5828b0c848316ac0cf823718222edc5df80a706c21eb46538222846f07d44db4235833e08b62d582208457089445188b110ea229a112c5a5114108764508021114d051e278816f019e08740a342238ad612540184221915a0ddc34d89b68437285c450852909a507ee08d8b0c8383169447a8244804f136401381dc8323064444581c0832322840e08191114e169c44641f983f222aa0e0c8a9114207ec3d486cd0bea070400488a68383228400985a51146070445341fb914216b40fd42198d1e085648081dc83f7229c4558515111a169c45040d38312034a0fcc0c704f6092a0f4cc1106de11f2010c5a70b4a00820f3c009114d078e0ed856a83c316a445041dd8f820d7a0edc36f126107661b787ee8137127404d41239542285c4508457024506961d981a483a3112c253881b0a66029a0dfc353015d041e28e8106817b127c0d181be80ef228c13d80bd00ed07062d88890809f0304027412d85ba061208cca451486076c2f1811881ef04b407b41bf85c6194a0cfc5ab033d06961cd8398833f16a42c841938d1e119a0b0c1f71809057663a88af18220d840cd8c150ad613cc0f08301006105064078a2682770c1c28c839c824b31ec0df412383b60aea018cc75115e31e40df88e90e8e004401883f8823f023c35283b70276114c09289c88233179435d410f86de0772086c56b092a070c4ed8183193e07441fc40ed980222b40f580ec812f025c1f640fd879e118c4d340f191620b0c1e740ed891619fc01640d383d2034a074c3b9069e06ba069c27b0a1502b61dd834f089d00b6608836f0059028e0b6834f040d01fe5e58bb711da029c03f40818ea21a62037c01107f101b6036808100dd025e15a893a8117088422a408984aa09aa041c8ab03fe247203fcbbf03b20d840f0402d8fda00b203dc47b14550106000804080bb03c40d7405b960a0b2c14a834680af2714246841c808322ac101891680733084611837f07062262000c5bb0001000e216871f0c15000600480010e5a000c01c8009000222bc02080090f720004457872d11261444001808911e219d435c88a3021a015c31e80bf10d6015414b821b011606940a04041914a02245004039911627ba001c0090002000c500402d89e6079a001c8af116212641ea811e8003000c00480e70001000e2dd88b1115e0f5400188a31162229401680391146222c00487410f72000c45285bf115a0ebc31e85ad066222bc241849901a60c8c0a6816f012d007e00e801f00fe04ca016c8b100062294457818d09060ae2001c5bb000500063a0888b0b820002001c93700121d04445800301ce03f2001c05d034618f433a821500121ee445187410d9a16f42d688ad075e22bc0ae88b10006005c00e801f07f601ec08c878501060c8c074823700aa0104243866d0a5a0e8c2f8858f130a101c3864003916205bc24c88ad00ba068c10a80090f72228c3a085bd0b5a0ebc001823701da22c40b7849902c222ba001ca2f040e228c48f80090b5a286408482d300ba1d043dc88af0c7a05742de88ad022200b4051805b1542046c0f888950cda30cc45884990382000c45888ad002613540fd8378800718ec64381a3030a0ebc6008c75090e12e42a981eb0cfe043c46080030fda329c23b80ac821f22c40b7849902c222ba07ec5c10003000416c40a39162228c1c480a3021e1bca051c8b102de1264051402d80ba00243a087b9115e22b41d785ad114616f410a88b102de126401688b102de126428640ed9182011c0f180ec80bb00243a0888b12fe017400085c105b101760fc8c011796151400485ad1432222c0c987e70cfe2cac31e8215145e081c451891f02120b4c3dc87410d9a16f445683af115e057463a88b1190e18ec24c81c103f6067c6198ca70246005c00e801f06f6020c19187ed00aa2a84279811b100a07c40c189d502ae00443a38c9f131615ac44b848b00ba03f2091c8b1115e12640b7812302c1017631a805c833f22c424c88af06220e3c1c88315033e194a0fdc30b115907e6445897f00121d040fc81fb0b820b62104c7f9081617320fdc009116222bc456816f09321ee43a083af0a1a048e10a85bd0245043e023810e83f3002431e82150f721d042de88ad075e22bc0ae800111621264274843102460b1a0e0c8a306ae07041aa842711c227aa0eec7ef1262078207ecb2b098d03c643f838a8007000c33a8c210d7e0cac2fb859901fa03c2084c3b910fe042208ec2a7068102b62798233100a225c0c1856b13160772044c51107ba228c056818d09560e9420f810101120ca4104811d093a)))) (q (q (ReplayFast.packedGroup 6 0xb5c4558519116211ac41540378212229a00ec0c1006d006600e80191162059424b401b914e006c00488a88037006c454402b8932068c1ea8476803722c445384990042006c08388ab034611dc1f484cf0056045445085a5114500ae455817b114216944514023914e22c40bd88748037229c45888a10036081443a85a51145006e450801b114a16a402f801b114a22842d480230b5600aa011c01b114a01e445388ab1162008413088a10b4a28bc069813f06ea2cb450b816d156e0174169818503da2a8c1dd89c703e227542928c33194e304464385b3180222bc31d81fd04d22f2c0f582e90cfe025c3f683530046049c115810d0f5a100c0fb405f80be08b203cc8a10b4a228a00dc8a10f52032445888a71156029c4508021165a068c05b85a5145e1b3413d81e118661a0424c8ca7142e05b455b805d05a6061464380c307c611dc284850f01ee2a841dd817303e2275429288af0c7607f42408c7500362adc50b83bb114e22c459684f102de12fc4c3849315e2129c057401b81da162450487350dfa169c0e582c109ea01fc00d8078818722c445388ab014e22840108b2d0b4a28bc6198499194e285c0b68ab700ba0b4c0c28c870b66030c55083bb02e607c44ea8525115e18ec1ea81fd18ea03b42788059097e033c03c8af1037d03de45085ab005503160ef88a6818722c445388ab014e16cc4508021165a02dc2d28a2f1866329c50b816d156e01741698185190e07b409f80d3115e18ec13481fd05d2025c1a98549076a07c44ea852518ea03b45788436816f22842d288a2814f008416b851908d620aa04dc8a3008e03da03fc8a30a36229a026c72502a611b2010c8a10b5a05d445582030041011607385fa8063229c55b8220800b048c0028056804322ac4508045020e008428c802d8f52184a010c045020e05d44548205004221ac01687350d3900b64558175114216940bd88a2804322b41b78c11180200842a28bcb165a2edc50b816d11562bc409686170fce19fc3f682dd114201142d28a2f1146146461988a9114e2adc02e865d15f2275411988970ad6125403f8c11115a0dbc0108c01165a285c0b688ab02ea2bc416e88a7156e017432e89d50466225c2a28bcb176e04b430b87e70cfe1fb40228519186615ac24a8af9040207fc45085a5145e228c2878509020e08f411c81a503da32144578c75194e00b40188c9708861eb4253804d014d01fe4528aa10776329c05b404d8a92134a022c8a9009a21ac45085890f6605d41028045114a157c340873d0c5e119417f858f0d9a28144f84045809a011445388a1115622a40ba82050312241c10085bf0b5216ac012802b11ce13ac36388b10d0e0c6424c83eb036a11ca02fc5ab00550116454804d114222ac0ba810f004215145e58b2d176e285c0b688a7156e017416981850c2e1f9c455817515e219744ea88ed064a2be410081ff120e22a4026886b114216243d9820503da026c65388af00d2321409c80451142031421f8a310d221804061843b02f9011661985a50e6a28bc34e88871102011410d8b051619011663a88af176e00845e588ed115222840268589165a22ac50b8bbf014e01fc02f815d192e32640228c07103a04644808a2715461a04504413991421694451410f914a08bc39e88a302f607d44f8409b915605d4450817b0b4a228a026c175040a22a404d80210d9a22843d481390b5206440738c750b22166c65386131102221c2d28a2f186630044568b2d115615145e58a1702da229c55b805d15e20b4c32e821713aa1f9c119867f03b213cc1128c01004215145e58a1702da229c55b805d05a6228404d81390b4a228c5788b2d042e1f9c33f88ad0cba275411981d915f222ac3a081a30f721ea4366827b0d82064443e8175040a16a407385910b2a05344548c75115e166c65386131102221c5178c3303da01a4642810f114e068c13d86b90f721b340db81bb009a05e40b888b70a62083c2d0410f95460eec26980a7180a076c08782230eee077425481c8844b2294550855f0c2a0eec25480af097e029c60281db0ad600c40ee8901144e06c43478b05083904e6456836f18223004010854517962cb45db8a1702da22ac578812d0c2e1f9c33f87ed05ba228404d85a5145e228c61988a9114e2adc02e865d15f22754119822b0ad612546538139194e22b40108c01165a285c0b688ab15e20b744538ab700ba19744ea823304562be41b78c110a8a2f2c5db812d0c2e1f9c33f87ed1142026c2d28a2f114630cc45481ed04461eb4053821b160a2c3209cc8a515420eec05bc0310f5a029c25f84d3015e02dc3168138834b13c404781990e8a03f20c8c175115622842d288a302f7229c45881ff0402066451a83ce8137026c0bd88b1115222840f0822482f705ec4558175114e07fc10081990d0606420bdc3671145026e4558235018a22b41838175040207fc45388af0d06026c0d187d1034a194c012839f092205ec2d288a082f720d40a780cd02f613944f1423591421694451404f809e228a0f3c1e7115500864508021114d08ae608836f112d08963a085ab0f320b6210ec68f12020872110c1ed051d087660884fc82eb22842d6817483a3285c0d78af9161a228426883050a4e0aea048ca2f160a285c1dd8af1138a2284048829883230fac23541759152) (ReplayFast.packedGroup 6 0xe0018021115e024445340318c22013a00ec10901fd000e01088af0902004c00286b910fa22a445080c101921ee4073808f01f6229c0d1801d0db20b5c16d82d5036622dc44588871102224405481bf018e0bac1fa882d043e0a24382870f02b6000c083884f10821c8a00ec8a7034603ec51780c900ee0014009808f01823214582805d004222bc15684810d722f2c43e80311802285c0b68af105ba22a44508825065a0abc329804d07be0f840f9849d018e222c443888101aa2244012814b165a04646198073003a06b428b876d006e05344528aa10352053c32e86fb042e31d40e882bb03d60bec245856d156e11a403086a513920ea40498098820f19c422d8335098503fe27989c103c600ba07dc5a51141035609d80208193228c2d288a081830084457802b114d01865e5815d1386076c084806081372f2c25f88cb013501de45388a10406068c0e040319152001400988a10062144c28e8735033e042a018c8a1115201dc0028013115e00c4452873d033e27c435b80fa8167076c030403190d6001439688a10b5a00c2054c2650cee091a03bc8a30b4a2282030c4f30011017600288ad00ee1cc4454886b002621f403080a900ba27cc03985bf1122229a054c013000a21f445081070a321dd40c881b28063004c002887d004202a40cb8031144a03042fc40a9916a0b6c16a838680ef080c03088a704f6068c28982451141018645185a51141013e2a8802f93160684017401b86de3044262822b0ad612544e080a8802b2f2c2b681588013201400d4005915200240028015009e1694450404f9146229c13d81a30526127c0eb805300ee0f14010804f0a8610441e7806102aa168c0bb4015802a229445088ad0f4a0322048c1a304e501e60ce8096800b22a40028009915600244534075900a08ac00dc11b0ad6060c1fc400580ea0dbc5e58a1702da2bc416e8015154206bc32e88a5115206146088021160a229c55b800907762cb40af89d5003615b40ba80b3114628bc09d8091000a30cc64280791142005445280130e7a067c0b840799802122c115856b092a01e40ae80a9982a13640544079915205cc03c40b38b4a2282054c127020e0042048c8a700421f3c048409b8a8a2702037c1c3005f048c017806e812f049c0c48c850c7622ba048c1990a3d01d600a88ad114222943d280c880bb22840cf801280630f841ef81b6802b02cc45688a91142061c00a88a7001222ac28785090b4a05244514015915e061c08380b3180222b44548013004222844538ab700120634455850f0a32142413a8c330f521b342d288a3145e023c00e80310d02157c2d585bf033e04bc00a804701fe026c095869f0922172409480cd0151005645488a10d020024455819b190a023c13a818d00420ab45828489002a22a400488ab03fe080402e4015812e17b40dd80910e9217cc41c83f50be2017400a8075095e10e40a6840512ee03541f6412f86120c3426e84628123061400988a10582105a02ec02111520024455801d0c0230441b78a1702da2bc416e805d0cba2cb400d89fd13aa1bec0c283cf0b0205ac31c89e5092224d4097848b0a9208ac05b856b0d1e12540b08010806302cc45688a9114e0024455818711421694451819b190a14646198c0118220dbc50b816d15e20b7455b805d0cba2cb400d89fd13aa07b40c28107160a2a8c0188091091608ac2b5849500f2057460a84d9002101e65178af11152285c03c88a082af2f2c58288a908de055a0cdc021003a066a0abc8cb039100464ed8809023600440ab41c984b227020a4c8a704ea079432685a3093e0634010808f052606542a1801d078a118c3be8363042205220cdc0210f9e147a0c3c8a9114e002445081e7115e00842d28187114504be1a9880f025e066c1f641b585de1c6c0064187803a06fc4cd82d5030d066e1b58226830f22dc0c381f88313070c0c440b3836a066c08388a10b5a22bc45388ab004200740df899b05aa16fc05941bf91560f841ef80c7016506de45b897a836b22842d288a2824f276c404811b08a20046008812718ea23120cdc8a9030a004c45085ab033e08da0c1c1830021064636b86d51071062608d812303dd06164548185114e002410188aa830b228445388a9001222ac0d185130381060e4c5812280170a7c005417d82720bc20bcc339086905d6608836f02b104b6578812c82e706c43474149856e0acc0a483ce809f09dc0274153898a054a002cab7142e2a841dd8005114d05c600988a10e6627c20acc545021d05065e589c302b101e6513814100f105960ae8c1482c326f40aecbcb02c105662a284c482130dbc0844153845615aa02ec16d00ba229a09cc8a7040e1332093cca111bd00be64f802e8247327c46f411b994e060a08ac67f0335043e19287ec821b0c943f7410987021fba07bc11b03e103b62068c0681a72744603401f8ff6082200bc017003d011602288b0812f025c45540c3906a228a05bc41d114d02be007817c802b00540ac40a78aa607aa00dc21703d5004e00d80211162004c45088a705920f9a009c0130035025e129826c803722842d6801a80bf0f5427c401b80be006c08388b1004222ac45381a30932133c23b83e9018e06640a5405f91421694451401b8036228402f802c80ff08043444079870a1a3a02fc021114e)) (q (ReplayFast.packedGroup 6 0x400f851d0b6a08fc6198a2d040e04b45968617160a09d40d1836f00e21cac17187f70de20fc4028890d0b2208dc57888a5154207cc60082dd0772304432e89d5066e27f455b80f9004e113c01d8c850c5a06c400b802c804f081c57882dd077219744ea85a5047e30cc5828ab701f200ec1798c85004d00b618781930035009e18784670035007e24f81a3003d008e37880350369008617c82f506c9007e44e865303fe08041714017945a228c4e284f7016d002e45780210e8202ac13d80010046249c1f7893f0a3a080402680ab000209ec011893f040207fc493851d0346010412b892909060fbc0f68af100421d04596887d008e07cc0a88c75180202843dc86b90016160423886cd0c261b9c265400b8f722f2c3ea87d31866095c55b800b053e1d040558bb701461514366802d003e244c30b838b0fce28644a18017190a197451189c913aa05e4013404d916212640cc805902de0f5409f8269026a1b640b387b9026610bc21140278466013a011c0230002009c021851d09020ab402080210e8207cc1f187d301ce023c41c82d90d3a011c413886107560084055827b0b6a02742d1892501320d540ff818080871aac055827b03461f141008090804f008c0298ab700022bc40058b2d176e185c55084bd114a044414f8041004202ac13d81a303e61f4c3ea8c7500b6275419b805d17961ee42a2804d01ce023c4f888ed003e20e450c8c85008e0eec600815f0826232c01385190a1e30cc489801d013a010c030402780a60174020802103e61f4c0738839008e300463a81a304f61ee400f8c85004d01760298041004207cc3ea809280a7044413d81a3000214743e2846104aa014c63a805d00820004596827b00422bc428e8887128e068c3e280ab01062c1455b829f114a2a8425e805b13aa0124642886b1802009a02ec041004202ac00081a30a3a020c13d87c501ce21f43a0894710b216445968af1110e2c1455b829f114a2a8425e805b13aa012464286b90d9a106c0138c010f421614170846505160a1c3a7825e80a722c424c819900b205bc1ea8a2108d622dc080809f02ce084c27684e3041a108c4a488ef01ba1bca013c0ab0002068c041827b0f8a080405e8b2d156e2bc414f88a5154212f402d89d504662edc5e588ed160a002c30b85450fce0084020836f00ee041461980ad01d200ec27986fb1196026c00e81db010a15ac48080790f82009a024c201017a1ae455b800b176e185c2a28bcb0fce1b343dc88a508362a840d1849900b205bc1ea801f08d60234275859b0d061c6438a8c01077e30cc05680e913be040c1198c750672041404d84f303b60122026c139035e28bc2d28a18809315145db8bcb097a0e2c37d89351196270461980ad0ad6271410c8078804322bc02081a30156008412b89290002249c28e827b127e05ec0238c0103fe01240478071090601341d586ab007e063c2c0812f116e180407a82a508ea1b3415188130e36126c11483ec809b2adc01081ed00820004024807701460e2c5788b050df6002c5968bb70c2e2f2c2a287e718220dbc14f865d13aa23b408781a304f601c4055893f03fe0694642817b186608cc00d822b119615ac49a8495162e2c644d086610ba600bc63a40478e6a2762010c021115d00262798008807702b4074815e804300843558aa1097a2294000804917962adc578800b053e01dc619808f00c601c41b78c110156247c0d18041165a0444048851d00ea22c46428b0500b62754053803b18021cd4435869d0c82190c494898904aa01340608a190776057c00a856d008e28bc29d811f08d20504115856b092a00bc63a403b804200ea023c9890e6a244c32887d3010100ee608836f156e0004578800b165a0a7c4528aa1097a016c4ea8049014e27f458280410d5601d464288b100ee30cc047806318ea151405680e902be02fc4d081b1186630441b7800b053e12f41c5865d13aa029c4fe84f3022202b402980ab04f6325c64c84431392112401d809d008e1694095845e80a705e402e40219542229455b80ad01d222bc00080490a8a2f2c55b8af100162cb45db86170fce30441b7829f0cba2754476810f0d9a01dc619808f00c602ac13d80410222022c60087350f420084582815f11961314115856b092a02a4031827b0346014a054cc85018a1474328809d0086018405440c5808215145db8001165a049c26c8c1501a6071c042802f18e90086055827b116205ec278888d0a3a0082045c54517962adc578800b165a2edc30b87e718220dbc14f865d13aa23b4087806304f6068c0af88cb0036014c6424085992e3264225881b0115014e24c819909e2031451e851e8093023c03880ab04f6068c24f8053010a0f140eb8543032a01241f6811705c60acc273835d132a084406d824e818304e40d78a2f0b4a286205fc4f3179615b400d848b138608ac347856b138a12ec01740a998ea00ba050c2e307e502663558463014102463008090812701040388937012607cc3e98912812702ac0d180010a3a020c05e88ae8123020c33940778a3202fa03ac7cf0a3d018622180d7139101762458074809f232c476801c809b03842d282c1022500260778008806f00bc465815280431b34009c6510f3606ac1e48958800b1e8430940038026000c289851d000a22a40f9819f1141) (q (ReplayFast.packedGroup 6 0x11c320804a8027001c45687a100821cd413a86cd0b7e194445184f1002623cc0234017915e0f5424c8007115a1e8439a827510d6068c000889d0d9a11cc03482050b7e1214452824905da123c1ff813d02de126413a84f1019e01b402c83ec8023062c018400b9146272435283b712b1001e000800b0a32001c4588499034622bc32982e505ce0d2a005c007116205bc24c800b11460004457811107aa004412b804f00d2005c28785a5146a13c403380f10de201ac0194011800e22c4457863b07aa31d413a8499190e002c51688a3034601040008b2d114a2a840088007116222bc1ea82750932068c00d823b05b60b5445b801c802301c40ea80cf0032171409b82bd0f7a1084011802b0476147436c8581094a0fd40084023840e04b41dc82d30cba27540538bcb06de30446198bb70b4a15143b288ed1432043c38984fb09e6082c2518036803b22c42e283590509006e00080410346002c4518af1165a28b41038aa107720b4c32e89d504c62edc19b88a5000e22c4457863b07aa31d458282751866321c0ea80cf003217145e58137057a10842d288ed0eca286438c871309f60aec4b4815f0d1e232c4808141021203b40594017816201fa008c6e712261d24328400f834622741a581ff040205fa003c001000e003c457895504020b5c05c85190756068c15684810ca6024424d80350fbe1b34177871b0e11003e45780070756002c45181a3055a120403880110f7a1b34007803f009e1604177871b0b2e01543ef89950c0204bc14e83a7057a132a007c00b145a081c02088a30002001c1d582ad001e00b403880110d9a009c57882dd06de15141508bcb0fce304460089fd0b4a12046198b0504ea068c59688a515420ee432e89d5156e00ec2b680171386006c642849907aa1f3c3db801d13d211d200bca2d089e286445182f30c5a06c400b868e803b12640a340118346127c3e381450c01003e24081a30a3a22740ff82010d9a19cc2c083df00461802003c8af001628b4103812d00022cb45db8617160a228c0d180410222003c5e587bd0d9a15140a187e7003a00a428c80b9012a2554012808314262a841008af104aa1a0c02383b905ba194c600865d0df6126c24e8499092227542268c85007223b41198935021a232c02689c1182208ac0f48c15060e03340248495002225340e981c501b203945648ab70f7e290c0034029803a1b3400588a3004e3004020800b11462edc00786cd003a00b42d28a1918661ef40a18051001628b41038001009e2bc416e8c11179604b45968bb70c2e15143f3836f13fa2adc09c865d13aa08cc115856b092a2f2c0008b2d001628b455b817d027219744ea88ed04ae3044103812d0c2e15143f3836f13fa01c458288a30346010457886fb00a6068c24c84f1019e1edc49e8269101a2044014808701f9014e6428011003613644658c15126a03444b089df0666055c1ad40518082002c4518bb7001e1b3400e8027005a002c45180410b4a28645168001165a2a8455b844f040e0ee4169865d13aa08cc1158c11179604b45db86170a8a1f9c1b789fd186615ac24a88ed114a2c14578803b0df6232c04d801b182a321426c84990c76033c02c806f024a279402b821c809f0f8403e40278e6a272a00ecbb7001e2f2c0058a2d040e04b40008b2d0c2e15143f388a30f7a1b340a18111160a068c020851d1102221c4a3889d03fe080457882dd003a02e404a8683004a2a8432982550772126c24e84990922197437d844d190a00e44ea893511da232c262810d009a08ac05283b111321a9420c8c750aa200bc0f489c101a63004480868f156e2a8445288a3028628b42278457138a14d400b83bf0802286200ec0010a3a251c443888112a61b3400588a30f7a09d40d1801d18021e840fa85bf0d8223ec4898265114a17c432781cd11090076013800b114601044a380e7004230041b78bb7001e2f2c0008b2d001628b4103851d113a2bc416e8ab7027219744ea8c75186601044a38887025a185c2a287e704ea08cc08284f3003a16fc47d4027801614745db800f11461ef43668143004d01360d18001113a08040ff86830ca6127405c80250922002c45187bd00821ae407382970042012612a8683017204440528307019a0ec44a6889901c6135c08e8994804f30445e5800b145a081c0968001165a2edc30b85450fce0dbc4fe88a30082169450c8c33113a2bc416e8201160a09d40d18ab70272197437d89d511da009c034848311f6321405a801b0c02232c175844d1269009e1038af105ba2adc09c865d13aa08cc1158c11179604b45db86170a8a1f9c1b789fd186615ac24a88ed160a1bec4528aa1089e00ec04d88cb182a006c26c8c85012e12640678059024a279402b8130804321f447385b50b2100761038af105ba2adc09c865d13aa08cc5e58bb711da2c1437d8c3303fe04b430b85450fce09d44528aa10092113c01d8c850136232c0ed801d0ad6021410a8078801f0444005800104ea228c0d180410462007c28e850f00e21cac013800f07c207fc41681690196056c010404b808e190c503402182d20fd4016849f009a09343b9804b0041013636685b5114a106c32885bf0b721e7c34483d10b22099437686ef10be158c43d887900c900b62dc87410b6a0b62013c2310016228c02085a51432) (ReplayFast.packedGroup 5 0x8a90002000c45585ad1141000600288ab0002229a002c8a7000201040d18007115a21ac002851901722554509808304021a0c00487350371002602080050a3200040d180b901062554100868300160abc03d800915e2025455084bd05ba04b413a824904ba22945098089160a001c456886b17fe2cb44578c750902017c00780430ca622c464280350fbe069c516849d09d601540e9865d18222adc56489d5014e0dcc4fe844f0e6a220444387870f1e1e5c039800d02be2714438848b07861fc44f38c990d1e0594008400b800e22b439a80050a3200040d180b9012a22945098007115a21ac3c3878f0f2e0bb400285190002068c05c808312aa080434188af0ca6124424c849d093631d40048bcb012a2a8425e812d165a2edc30b85450fce09d4124825d04ca22940208a1301122c140038bff115a0dcc00988b1190a2edc57884bd05ba21ac0a186330d2e11342fb8327068e218c0b189d5008a28641198c11156e06bc08a801107761bec0054013914602bc06183bd0636037c1cc400b81363052004c005046222ba002c8af00820a8400388ad0e6a30cc13a8b0517fe000459687a10012147400280090a3a001c00c88ac800b2f2c05186cd0a8a004c00287e70ca202ec3cd88b1190a30444518a2f013a0f2426487bb008e07d448f808f15e2155402a82050c8227c409082dd139224fc50c88a5154203cc0fd82bb083603dc182803d0916005444b856b18ea13cc0174009800e22b43d080090902010439a827510d6068c000889d003e003c021802b040a02d416d8035114622c402386cd0f7a09240e78725001a220444382ed0c660a1c09e4009802e32144588007115a1e845db80410e6a09d45828bff0346000459688af18ea002428e850f0a12011c10286410c8606f402580bb0f360a6c4518a2f127e0f2412a820715e22294550812d05ba106c1dc86170cba1bec4ea83370016002428e8007115a0064457400b846600140fa87bb011e304441c89f11326048408f8115058a0f2c01e809b182a0042004c04100022cb400388ad17fe2edc00b88b1190a31d4457801f113a081457882750e6a1b343d085bf11f62294550886b0346092413287d901d6028c16e80e90cba2754119800b1796028c16e80e90cba27544768545025a185c3f386cd18661ef40a185b90d2e00846088ab7022a02b4004400b945e228c5e588ed0a8a04b430b87e704ba02246198b05013a018c005801d01d21bec619870709d604140cf84f30796006c017401d98220454279802f0ad603bc55b844e8037026c1904017915e005c28e80128033010439a81d5126e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804100800a000004040000800000000000800008000000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804100800a000004040000800000000000800008000000090000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804100800a000004040000800000000000800008000000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 87, 107, 155, 174, 182, 205, 207, 219, 228, 234, 243] 0x804100800a000004040000800000000000800008000000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
