import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d432835) (leaf 0x14785e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1298a2)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb1d5c2b6)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11c63126e)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x13a2540e815)) (.fork (leaf 0x15e27c4888f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x103e003fe)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd1d9c244)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1386694d0)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x7)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf8dea25a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc2d7e23c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12be50278)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xa213c2684b)) (.fork (leaf 0x1aa2744a815) (leaf 0x2b9))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x110619268)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xdedb624c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x144681286)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf05d9256)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb9d6c236)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13a8c4)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1a22c448889) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10a60d418)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xd8daa248)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13de744e6)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15226444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfedf63ea)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc9d8c240)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x133e6027c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2dc4f897)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x11562326a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xe3dc024e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14968b514)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 40 4 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 37 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21dc39857) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xca15422843) (leaf 0xecdd2254)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb5d64234)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x139842)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x19e27c4780f) (leaf 0x153876))) (.fork (.fork (leaf 0xc214427811) (leaf 0x107607262)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xd55a3246)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13b66f280)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x6d05a)) (.fork (leaf 0x14622c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xfbdf03de)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc658523e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12fe5827a)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023c440871)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1358ba)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe0dba372)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x146685508)) (leaf 0x1fe3bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 39 6 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 36 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3ec798db)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf45e1258)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11d88a)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13b8c6)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2644a893) (leaf 0x15787e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10d613424)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdc5b124a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x14167b4f4)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19222424809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x101dfc260)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcdd94242)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13666527e)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc5b8b3)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11862926c)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe65c5388)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x14d69328a)) (leaf 0x1ee3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xeadce252)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11a804)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11e635270)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xee15c1b817)) (.fork (leaf 0x19e27c4788b) (leaf 0x152874))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x105e04262)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x123816)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13a66d280)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x5602c)) (.fork (leaf 0x2022043f879) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd613425843) (leaf 0xfadee25c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc4581300)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12de54278)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e27c4c897) (leaf 0x63e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11161b268)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xdfdb836e)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x145683504)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(finish h)⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x112a23)) (.fork (leaf 0x1021e43a869) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf25dd256)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xbcd722e2)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x125e44274)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1622b41882d)) (.fork (leaf 0x13625c49883) (leaf 0x15687c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10c611266)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12589a)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x142854)) (leaf 0x1ea394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18620c21803)) (.fork (leaf 0x13623445883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xffdf83ee)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xcbd9031e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x134e6227c)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da394568a5)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x116e2626c)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x128820)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14be9028a)) (leaf 0x1f63d4798b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [122, 125, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3cc72875)) (.fork (leaf 0xee1cc33857) (leaf 0x149862))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee5d53a8)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xb7d68236)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12263d272)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15a29416825)) (.fork (leaf 0x14224446889) (leaf 0x154878))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x10960b414)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x124818)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x141852)) (leaf 0x1da3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x610a212422843084)) (.fork (leaf 0x18628c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12f82e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xc7d8830e)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x13e8cc)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2b44e88d)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x11462126a)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe2dbe24e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x148689510)) (leaf 0x1161ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 25 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf61cc3583b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12d8aa)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc0d7a2f2)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe619431843) (leaf 0x129e4c276)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xda19426845)) (.fork (leaf 0x16a2744c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x10e615428)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdd5b324a)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14267d4f8)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2744680d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x102dfe3fa)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x122814)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1376674cc)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63cc6d8d3)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11a62d26e)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe75c738c)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x14f69728c)) (leaf 0x1f63cc718b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 23 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe9dcc252)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb2d5e2ba)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1388c0)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xbe15c0f817)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1318b2)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd259d338)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1408d0)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x4e01c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c868))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12e82c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc357f2fc)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12ce52278)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c2884f)) (.fork (leaf 0x13e2644b893) (leaf 0x2bd))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x110e1a268)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xdf5b736c)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x144e82502)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(filled h 13 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14a864))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf15db256)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xbbd702de)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x125643274)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xde1ac1782b)) (.fork (leaf 0x13625449883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x10ae0e41a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xd9dac248)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13ee76282)) (leaf 0x1ca38c62865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x12620c09803)) (.fork (leaf 0x1922a444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xff5f73ec)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xcad8e240)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13466127c)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c4e89b)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13683c)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xe45c124e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x149e8c516)) (leaf 0x1ee3d4798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 33 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 37 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xca13424845) (leaf 0xeddd4254)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xb6d66234)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12163b272)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1422741081d)) (.fork (leaf 0x14224447889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc214426849) (leaf 0x108e0a264)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd5da4346)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13be70280)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x79072)) (.fork (leaf 0x14624c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xfcdf225c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc758723e)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x130e5a27a)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023f44087d)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x113e2026a)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x12789e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1448d8)) (leaf 0x3dc3f8780ef1d43986706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 1 7 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfe1ec3983b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf55e3258)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbfd782ee)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x128e4a276)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x20230440841)) (.fork (leaf 0x1aa2744a893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10de14426)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xdcdb224a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x141e7c4f6)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2744688b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1025fd3f8)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xced96242)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x136e664ca)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c678cb)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13783e)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe6dc638a)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x14685c)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 4 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10c175) (leaf 0x148860))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12a824)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb4d62234)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11f637270)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x106605262)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd45a1246)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13ae6e280)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x6704e)) (.fork (leaf 0x2022043f841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xfb5ef3dc)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x11f80e)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x13d8ca)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xd219c32863)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe05b9370)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x145e84506)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 1 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 39 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1021e434859) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0xbdd742e6)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x126e46274)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x720dc1a833)) (.fork (leaf 0x13a2644a893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xae15429813) (leaf 0x10ce12422)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xdbdb024a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x140e7a284)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1322240c809)) (.fork (leaf 0x19623c45883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x130830)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x121892)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13f84e)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1622bc568ab)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11762744c)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe5dc4250)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x14c691520)) (leaf 0x1f63dc798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 41 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xee1cc2b837) (leaf 0x159eac292))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12b826)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb8d6a236)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12363f272)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xde19c17827)) (.fork (leaf 0x16228448889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x109e0c416)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd7da8248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x102169) (leaf 0x13d673282)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x640a813024043084)) (.fork (leaf 0x15224444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xda17426845) (leaf 0xfe5f525e)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x120810)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13365f27c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de33c5788f)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x114e2226a)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xe35bf24e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148e8a512)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 40 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x5)) (.fork (leaf 0x102a03) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf7de825a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11e80c)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13c848)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b5))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1348b8)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x12681c)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x142e7e4fa)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2444788b) (leaf 0x151872))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1035ff3fc)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd0d9a244)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x137e684ce)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb0d5a2b2)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11b62f26e)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xe7dc838e)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x15069928c)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(forced h 1 0 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfa1d42a835) (leaf 0x1478de))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe95cb252)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xb255d2b8)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x138840)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xea1541a815)) (.fork (leaf 0x19e27c4888f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x131832)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd1d9c336)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x140850)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x87)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf95eb25a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc357f23c)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12c651278)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x2bb))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x110619430)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xdf5b724c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x144e82286)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23dc798b7)) (.fork (leaf 0xee19c2b837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf0dda256)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xba56d236)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x124e42274)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x340580a012223846010) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ae0e264)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xd95ab248)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x13e675282)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x11620c05803)) (.fork (leaf 0x19226444809) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xff5f725e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xca58d240)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x133e604be)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x14227c4e89b)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x115623444)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe3dc037e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x149e8c288)) (leaf 0x1f63dc7a8f3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xf21dc33857) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xed5d3254)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb6565234)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1398c2)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1328b4)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd5da4246)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13b66f4dc)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x72064)) (.fork (leaf 0x18622c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc6d8623e)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x13065927a)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x2023e440879)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11361f26a)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x12781e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x144858)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 1 6 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 39 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 28 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3ec798db)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf4de2258)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbf57723a)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x128649276)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2744a893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10de14266)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdc5b1360)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x141e7c284)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2444688b) (leaf 0x150870))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1025fd260)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xce595242)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x136e6627e)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3946a8c5)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x118e2a26c)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe6dc6250)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14d693524)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xeb5cf252)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xb4561234)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11ee36270)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x4207c0e81b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x105e04406)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x123896)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13a66d4d8)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x5702e)) (.fork (leaf 0x2022043f861) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xfb5ef25c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc4d82302)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13d84a)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x20238440861)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11161b434)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe05b924c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x145e84286)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1021e43a839) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12c828)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xbd5732e4)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x126645274)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10ce12266)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xdb5af24a)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1428d4)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x12222408809)) (.fork (leaf 0x19623445883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1005f93f0)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x121812)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x134e624c2)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x17e2dc578a7)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11762726c)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1288a0)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14c69128a)) (leaf 0x1f63dc798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xee1cc33837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xeedd63aa)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xb8569236)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x122e3e272)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xea1941a825)) (.fork (leaf 0x16224446889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc214426811) (leaf 0x109e0c264)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x124898)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1418d2)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2402803004003004)) (.fork (leaf 0x13224444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x12f8ae)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xc8589310)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x132e5e27c)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2bc4f88f)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x114621440)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe2dbe37a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148e8a288)) (leaf 0x2023c4778ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 25 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 37 3 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf75e725a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc157b2f4)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x12a64d276)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa2744c895) (leaf 0x2b3))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x134838)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xdd5b3364)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x142e7e284)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x420740c815)) (.fork (leaf 0x13e2444788b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1035ff260)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x122894)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x137e6827e)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728e3)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11ae2e26e)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xe7dc8250)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14fe9828c)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 4 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 23 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea5cd252)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xb355f2bc)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11de34270)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e27c4788b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x105603262)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd2d9e33a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x139e6c280)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x4f01e)) (.fork (leaf 0x2022043f87d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12e8ac)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc3d802fe)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12d653278)) (leaf 0x1be3746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2644b893) (leaf 0x2bf))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x110e1a432)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xdfdb824c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x145683286)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x106a0b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xf1ddc256)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xbc5712e0)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x125643484)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16625449883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x102151) (leaf 0x133836)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12581a)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x13f677282)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x14620c11803)) (.fork (leaf 0x11e23445883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xffdf825e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xcb58f240)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1346614c0)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c4f89b)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1368bc)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe45c1380)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14585a)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 37 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1dc39857) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee5d5254)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x11b806)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x121e3c272)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14227c1081f)) (.fork (leaf 0x1a224447889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe214426849) (leaf 0x10960b264)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd65a5348)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13be704de)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2102202402803004)) (.fork (leaf 0x18624c41803) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xfcdf23e2)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc758730c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x13165b27a)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023fc4087f)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x113e2043e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe25bd24e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x148689288)) (leaf 0x1121ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 25 4 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩,(bitC h 54 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf5de4258)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc05792f0)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12964b276)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44a893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x10e615266)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xdcdb2362)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x14267d284)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2744888d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x102dfe260)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xcf597242)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13766727e)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6a8d3)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1378be)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe75c7250)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1468dc)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 23 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21dc39867) (leaf 0x1488e0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12a8a4)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb5563234)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11fe38270)) (leaf 0x1ea3746a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e27c4780f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe214427849) (leaf 0x106e06262)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xd4da2246)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13ae6e4da)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x6a054)) (.fork (leaf 0x12622c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f88e)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12f65727a)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xee1cc33863)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x111e1c436)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xe0dba24c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x146685286)) (leaf 0x1e23bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 39 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 36 3 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xf3de0258)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11d80a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13b846)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2644a893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10d613266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdbdb035e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x14167b284)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x15222414809)) (.fork (leaf 0x1962ac45883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1308b0)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcd593242)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13f8ce)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1722dc5a8b3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x117e2826c)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe65c5250)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14ce9228a)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 26 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1dc33857) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12b8a6)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb956b236)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13a844)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xee19c1b827)) (.fork (leaf 0x1a228448889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10a60d264)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd85a9248)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x13de74282)) (leaf 0x1d239471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19224444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xfedf625e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x120890)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13365f4bc)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3544e895)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x114e22442)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xe35bf37c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14968b288)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 40 4 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x85)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf85e925a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11e88c)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13c8c8)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee19c2b847)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b7))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x10fe18268)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x12689c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1438d6)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xba1540e815)) (.fork (leaf 0x19e2444788b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x103e00260)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xd159b244)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13866927e)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb155b2b4)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11be3026e)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x129822)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x150e9a28c)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39ee65c8cc89c4b389458e4e799c4a2c6a73bce25163139d67128b169ce7389458a4e079c0e28da738ce07146939be7038a329cdb381c5184e6b9c0e28ba6fbcdf7145139a66fb8a269ccf37dc5124e659bee288a731cdf7144137d66fa8a0a9cc337d45044e5f9bea281a72ecdf51409396e6fa8a029cb338644fd4e579c06268a72ace031341394e701899e9ca3380c4ce4e4f9c1e2602704ce0912e13936704896e9c17382c4b14dff9c162582709c9531c2637fc4a24e4b9c262502724c8430d2d391e42081289c8b20f408b4e439082010a720c76f10a138fe10e868d10a538f6428875f11ea1d8a71dc81b097e17fa71cc84700fe0c6c06a4e37848a0e9271ac8510dea38ce3bd875c9c63212c2e288dd0b8538be28088350c9538b642683c3045e09d2715c5c70af216d2714c5590ab62182685cd0b1ba1389e06c88469c4b2c446ef8b129c47211c06a8ce501b538866ed86e90e02213c70fc06300b5387642485b511b216ca70dc97912f637ee2608071109d37d64ff8ddd140137de50e8a1f1c0b1614093884a9c03283444c8a0e9bfb28e46fcc14b02a221242cd884a9c0f28ac6f28a2c9c2f27ac4f489bd112a26fa6b1c9d3017e275270cce1913ca274c4ea8e0d1c32384470189e51ac6264c4d189b51c32380c70789e51ac6279c4e589cd137a26fc4d889a11c2e2642706c9a7112626a26b1c9d513a62624443898a9c3338646b18e03134a38444cb8e0d130e38244bb8e071bf237f47008e051bee37d46638cc5120d37d66fa89149bef37dc4914e059c0a24b2700ce01127537f66fe894a9bf337e44ad4e079c0e25a26b1ce031c22383c7048e0b137226ec4d389a91346264c4ca89891316260c4b889631ac637fc6fd8943128a24fc4998d651261358e4a9894d129e032c6b14e199c06384470789cf13a226f44df8e15136a268c4ca8e17930225e4440897a9c2b26fc4de89a7111e26a2709ce13125e37644984e139bf624ca6b1c539108d380e4cc8de3133538467078e0d1309383e7078e111c0637fc6fd895512ae253c4a18945127e24cc6b189309c23382c4b24e0f9c1225ca706ce0d1c16381c4b34e0d9c1225d2705c95d1bc2257a704c96b1bb625b2703cdf91c0625626fccdfd1bf225226fece011bfa24e2700ce051c0224aa702ce051c0e331466189049c0f37d44894e059bee2482701cdf91bfe251a6fccdfd1bf224da6fece011bfa24a2700ce011c06330c66089029c0737d44884e019bee247a6ffcdf91bf624d26fccdfd1bf2249a6fecdfd1bfe330465f89009bff37d44874dfd9bee24726fdcdf9124a37ec6fe8cbd197623f26fecdf5121537ee6fb89189bf337e46fd8cbf197a23fa6fdcdf5121937e648d8df79082245a6fac83d121137ce00488d7001537c600488d5001537be00488d3001537b600488d1001537ae00488cb001537a600488b50015379e0028871000d3796002886f000d378e002886d000d3786002886b000d377e00088690005377600088670005376e00088650005376600088630005375e421883f10b93756420883d10b5374e41f884310b1374641e884110ad373e416800a9b9b20ac0054dcb8fbe002a6e4c7dd0015371e3ed800a9b8b1e440054dc38f1e002a6e0c6ad000d36fe35580069b7b1aa40034dbb8d4e001a6dcc6a5000d36de35180069b6b1a840034db38d3e001a6d8c69d000d36be34080029b5b19fc0014dab8cfa000a6d4c67b0005369e33c80029b4b19dc0014da38b22001a6d0c58f000d367e2c680069b3b162c0034d9b8b12001a6ccc587000d365e2b680029b2b15ac0014d9389d6001a6c8c4e9000d363e27380069b1b13940034d8b89c6001a6c4c4e1000d361e26f80069b0b13740034d8389b6001a6c0c4d9000d35fe25480029afb129c0014d7b894a000a6bcc4a1000d35de24f80069aeb12740034d738936001a6b8c499000d35be24b80069adb12540034d6b88de000a6b4c46d0005359e23580029acb11a40014d6388ce000a6b0c00708ca00126afc00708c600126aec00708c200126adc00708be00126acc00708ba00126abc00708b600126aac00308b200026a9c00308ae00026a8c00308aa00026a7c00308a600026a6c00308a200026a5c003089e00026a4c009089a002a6a3c0090896002a6a2c0090892002a6a1c009088e002a6a0c443001134fe22080089a7b10b40044d3b8856002269cc429001134de1e780089a6b0f340044d33864e0022698c23f000934be11e80049a5b08ec0024d2b84720012694c2370009349e11a80049a4b08cc0024d23840a0002690c2030001347e0ff80089a3b07f40044d1b827a001268cc13b0009345e09c80049a2b04dc0024d13826a0012688c1330009343e09880049a1b04bc0024d0b820a0002684c1030001341e08080009a0b02540024d0381260012680c091000933fe047800499fb02340024cfb8116001267cc089000933de043800499eb02140024cf381060012678c059000133be02a800499db014c0024ceb80a20012674c04f0009339e026800499cb012c0024ce380920012670c0230001337e0028021000d3376002801f000d336e002801d000d3366002801b000d335e0028019000d33560028017000d334e00080150005334600080130005333e000801100053336000800f0005332e000800d0005) (ReplayFast.packedGroup 6 0x377c1548f989f9b08bc1bd4fcb84d621cc1334fc99e4e12444234fc790a23a5479d4fc590a6086420283629f871cb439488609f83214c10a838106cd384e25f84c31cb3211405c887301693aae26a8eaa9ac707dc33988469c2b06240c38dd09c07135429d4eef9dde2152708c3050e62213a707c48d091e386613d884c9cab214c19983ad06c5395e1e58f749beb37642384eb182263ac44244df78dd61b9c6e94e07908e389c44280de9c0321443b088f70eb93eee7dd8e011c0e37dc7308a1b1bea395c72a8e191c1e384470189fb13d227f44d38e151ac626a44d389eb13d225e44bd80a90a1a21126b1c981132a358c4d489a713d627a44c4898b017a14dc4234d63934626444d089b71396358c4f04e559caa26c472c8e17138d395e72c8e171cae272c4f18e1913f938066fe8a429f77295c52a8fbb148a38045234fbb9cc2285c7348e711c1737f45204e619cc2382c70489e31f76395c4e64e0b93f238244ee89d313aa27dc4f5889713d138267dd89c9138e38547dfce5313593eee7298e551365394e7298fbb1f7e38247058fbd1c253efe70d897e9f773e944c74fbd9f7a3eec423894d0922253a7dec84d1f7a3eec423894f091e25327dec84b129e01044a64fbb929a3c9c4a74fb9960637a45824fb7967a379c59f4fb590a22d2c7a38b4c9ef73dec4238c03064230027bdcc011de6300a7d9cfb31ef6214c62f87cd18c13ece4248c5f077631827bdcc5f0762318276dcedb19163dac6444edb90a63b6c6458f7b19113b6e76d88549c9f32a46f88caa9f6332c46f98cb29caf39544db8e571f4a38444c94e559caa3ec470d8e4e9f633e944c84e1b92f2386c422806f12f53ebe5988231165d3eb60358067109e1db44224fab90a23aec6e986b10eb93ea6429832b1d593e9e55d81cd15793e964c48eff13153e8e4f489eb0aca158c6eb4fa180ca016a7cfc84f055208341674f9d90aa202c40686fd1d9d3e6e6eb8de31ba93e66114824d040d3e5e42886b31d8d3e56345871c9f2711dc2db4db190a636dc6d887aa9b731b546dc4f91897217fa6dcc6db1bad36fe4298dbf1b721eba7c7c4f108ea11c27c6c78d0d353e2e42384c90a7a363c3154d79988a0e2c6234d99909616fc6cc8d791bad3e2642987b111e61eca7c3c8471b0e364429e4f858e26213a6ccc84b1e5e36642df4f8385460a646ea4f81909619b42c18f2e9eff01e46ea4f7d97a62f547828743109d38de1e18e369ef70fcc7bccf6b10a53dde1f088549d73213473e8dd500623ae27bac22f06e13dce2d888489ee3213418d8f6f806e09d27b6c6ed10a13dae40c83f710a93da6423853f1b063d9e2a58dd69ecb06d40db81bb1baa0a547ab885e9ec720544294f6187520ecc42f4f5f8a6621127aec0b50176194401588489eb73a2c6ea802701753d661fe81bb03353d5e1d4829704d53d560db816f020e067a793cf27007a212a7a9c853075e0cd41b14f5187020e0c6ea4f4f813e02846e84f4d86960d246e84f4b909a09ec13f88771de6211a7a4c8151e7d3d1e35a825110993d16427871911e61c6a6c1c8470a7e360c29d4f439a22346c1bb4f419cfa099279fc715109d3cf63d688529e771d8c4284f398372375279bc6510ca621141868f3580da02c2799c73f0e8a375a798c19910fa0672797c5bb10953cb611383811e570dec44e83749e531ddc3c088609e4f00fc249884c9e4b2ea43838baa9e47159c2b488609d771bfc75d4edb9912322c76d881d109d3c86320863d10c13c561e18f149e3f1cd43998dd69e3b10141634f1b84f2213278cca7315113c5e55d81bd15793c5611782809e2703744234f118e3a213a6becd7d1b2a374a768c8231da13c3e2568ec09e1b1674785c5750add3c266398ded18e93c1e6c08d890a8d3c165e982f717a93c0e06f88469e0319b43388e269dff020426b88469dfb2e9c5dd4efb981a37ac6074ef5992a3bd277cc33d07b53bde47c8ec69daf3b5c64f4ef59dae3272779c78b063a2132778c4f50a5d3bbe1f288af07b53bb62a088db0a853bae42683c304f53ba627784aa9dcf0ccc4294ee59092171c2b885b69dc717242e14ee18b9217344304edd9bda3b7276fcc45070a311a76ec3a706fa0ef41e84edb9912101c6454ed98da223743674ed7993237bc64d4ed39da6211a76ac5fb0bf2374a765c6fb1d953b4e29d88e30a79373e76486251b9e3b4641288609d9f17dc2fa8dd29d9b13dc2964ecb8df2374a764c62f11e2189a763c85109ea1e0c3b04ec58b7623b42de4ec39b82375a749ce93109d3b0637f85f709ee12aa75fc377117e0de275ec8510dea1dec3b34ebb8dfa374a75cc84d1d6e22f413c4eb784fa213275ac5f310a93ace6f7842e9d6304542bf88529d5f091c1218dd09d5b214c1b1836b1a2e0e046ea4e8d84963a32755c8270c493aa642a85eb1d4f206c4024ea5908a077c03080b49d47077c0bc81da9d430bd41798dd49d3f215440588f9100d3a76422806d03be02d274dc32d07cd3a6629888449d2f1dd43be88609d231cac7484e958ed61da44304e939b761c64748c72f1bad3a3e29a88449d1b09246e84e8b81c2038c6ea4e8987b63a1e15b82b51ba136ee42787151b761c62742c845061a018c0584e8385660ac46e84e3390a21b8c7194e81864a214473fc6e30ec539f614182891ba9)) (q (ReplayFast.packedGroup 6 0x2f8a87ccba7177943de5bf8b94a1eb2e045ca50f396fe2e5a878cb81172d43be72e8b689c4b2b8471250ed95c63892875cab9159943a655b8acca1cf2ae456750e595222a8a7ddcfbb1501438e7dd8a7e9ca727647354e619cc2394c4d74e619356271273dcca31cf5397e6508e7a9cd3328c6534e719942329a870d0e114d1382e8708a669f7743847dd8a6a9cdb39b452750e1a1c2382c7388e691cbe398450c50e19cda294a86fce6d14a139ee6528e7a9daf325c76b4edb990e3b6a86ecc851db53fae6418feaa1b732047f54f0998ba3c227bdcc5b1e113ef662c8fbc9c97315c7254dff97fe37fa726cbfd1c993bee5fd8efb1ef6301a77dcefb182543665e090d7975a43565ce90d3970e3f665b88faf9f6a2d6a72ecb2d1cb939965958e649ccf2ca47334fb7964a39ba7dace731f6a3edc5918faf16653ede7db8b409f6b3ed45a74e2595e6389273ccaf11cf139de5778e769f732bac73a4e73a1a239cc7dc8ae91fb22be27dccfb9160d434656990cf957e433655490cb952a432654390c794e2396e52e8e639bfa2922735c9ef1f4937f67d98dfd1cd6398c50889ed1cb537f66fe8a3a9f67275c727c9ab1381394649f8e509f6324f47284e7b9cf63ec47278cae9f633ec465b4e7b9cf63ecc7278cac9f673ec465a4f099e1231c47d98c669e133c2463d4fbd9f7a31bc7d98c649f7b3c2463c4e4b9c9631b47d98c629c973c2463b4dff9bfe3dec6054dff9df6305a726ce4d1ef63022726cefb1829386e70d8f7b1809386e77d8c109cbb397470d8faf1675386e7db8b489cbb3ed45ab4e659cca39747d78b389cbb3edc5a34e659f6a2d52733ce671cca3ebc59b4e659f6e2d12733cfb516a539be7378e671f5e2cd2733cfb7168539be7da8b509c4b38947378fd9160139be7dc8b0e9cf339e47378fd915fd39be7dc8b0c9cef39dc7378fd915f939be7dc8b0a9ceb39d47378fd915f539be7dc8b089cdb39b47378e5f142a399a736cdfd147d3e967d28e6d1cca39745094fa59bfa28f2728ce511f4a386c7268dff1c963ef2862c479005a2112861cc69078e31aa860c7970aee17ac81c50bf97ee2fd485f8bf5061e2fda85fce41109d3bce7798321108d42f6422802b016602c4130887b1f053a2642a84191d11342e41b83a502aa342a7eacbd317aa3df47ea50bb9bb612c425550b9909e1cdc7ca50b79bb6018402d50b588323f327cccddf1f313e4e42485cb1f253e3e6ec8f8e9ec708344278e3f041e3d8c38b4f0b9bba3c2a859cddb00fa016a858cddf041e0cbc10350af9bb6018c156805a9dd3376c7744ec19bb63b02715ce2b109142b642a88170f2a20127d0c0a31bb601ec15681771f4142ae67a8d0305cd42a6176888505cd3a3e422852f11be3a3a853c8510ebe239c3b350a59146076a6f9c6751be61f443c4883aa14721541f288b107bd3b6676c884ca143378c04b509f8b7e212a84ec5c51095426e1f18854a1330f6c42a50978b82212a84ac5c31095424e2db8848a1230b1c427508f9bbe1a0a6f6cded0fc142363d788529bdf37bc417508b9bce1aba844c6c9109937c66f8843ea10f02d442250858a5a2112841c52f108942066f184eca0ff1c5c4274e479c0a391a83ecddf040d41ee38c884ea0f3378425150779bd61e4a83ac6cb109941ce366884ca0e31d9c428506f8ebe2142836c76110a141ae1b18852a0d30b1442750678592213a832c2cb109d418e167884ea0c337ac194505f859a213a82ecde50b25416e6ed805aa0b302bc42250578172211282ac0b11089414e0598844a0a302dc422504f8eca2142826cde70481412e1b58852a0930d84429504786ce214a822c36510a5410e1b48852a083379409f503f9bda0f4281ecde100ad40ee0ab8848a07337742b750379bd2080281ac75d10a140ce13b884ca0631ecc429502f8b662122816c5ad109140ae2da8848a05316bc42450278f6a214a812cdf11071408e13f884ca04309d4426501f900e215280ec80b10a9406e4018854a0331eac4295017901a215280ac80910a9404e4028854a023035c423500f81aa211a806c3dd10a9402e2a08846a013376c25550078a8a211a802c53b108d40062a18846a00714f44234fbf8a7e211a706cdf308893fa61c3838d10bd397e72f8fe913e627d44f589e91c2e38347f489f31c2e27a44f589f50aa2211c4ea89d913863efc4d380a71351383642280e9108e274c4ec89c31f7e38264d389a90a0a21427f4cfe91c1227544e98e0d1c12274c8018fe920023efc4e289ab1ca23e9470d8e4d1bfe3ef4725893d10ea24fa801ce0913a63fa442289bf138640047df4e0d937a270c7068fbea003269c04e89a89e3f2f4c78f8bd49fff21443b684fb1c793ff6126824f1ba13fee21181251cad3fe653685cf14dd3fde75082d09feb0cdc6e84ff39be610dc2224ff181b6211a7f7c7390e8221827f6ccef1ba93ef67de89509c1338244ee4edb9db6323a7f5cedb19193fa670489de9c37386c4be4fa59f4a26327b2c1b9036e375410a8f6504d53f9e0cd889b033d3f961e483bf10bd3f8e5c1828b17093f8655d863b15793f7e5e9873117a93f7655d863f1579349e1318d2704c93f6e2ed81671bae379c6ea4fd995ee358c57a4fd795922aec4598abc9fab1cec4304fd39dfe01f43124fd1908a02c444580ae9f9f) (ReplayFast.packedGroup 6 0x2e12932c02520a948263b69208a4c72aec0e58abca4c30a240138268a4bf213c036840520d1497642a85f3104e406a92dc1df214949664f5855113d13e964278bab1e0a3e9292bceb10afa067a92ac0f301e23d82929d13d1ba61a243db525188763cea927d13d2462374a926cc4f186e30ea925c84908ea19648145249988a487c623524783e2026c0ed4e97988a311c3de87c31d2d49169168e511cc63c6472d8ff914b5490e3b684f920dd490689b904ea47f0a14143885ea47b39f41129022a47701b40378f3ea4732114829887d20a148de23d84731be948d66238799188a311c3ce921f1aea40ba79ac84500560c3479a52339fc62e327ddc62711de1892915cef30f064082918c853102a1a2479e50e39ca2438c9188a59245e48ac7dd52319c163eea917d1d114893ec660c8343183539465068eb1141d48b69168e51218a3ec2916c8491f6200bc728522b9cda4382914c4fd099e4022913ccf519e6421a912cff9148d488e117922187860dc290fc7c70f8a375a90eceff09aa0b9a90dcef30efe0bb290cc4ff090e37d290bc22705e642a290ac9eb01d227a2909c0350072211c3c1884ca42313f427f8dd2a41f0afc1619086a41b402c6b69004a31713248c5520b908e15242649006a41312fc79f520791be3c42902c8471bae120c7b45203908e1524264900a9dd3133c77452018762214a8ffc22b20f947f61878773109d47ee42384d51da53b16762884aa3f33d4475f519d80ea46728fbc5550aa621828d5d1e5235547d642585c70b0242728f9c84b0b8e160471851f19c0a38c28f7c3c720e547b620d83e69b1f36146c79002a3d7171c6eb51e98b92427a8f3c685211d47966c48d812005478e536816314dd478655d86431579477e7fc8a5b21a93e965d98bc717b5385e26786249cc3398470b8fa4a3bb3ec40168e50a3b72e348eccb6116ed475e53685dd14dd47562bc8e3b8cb238ea8e9cc450f8e311a674d08719d241528e8ca6d02be29ba8e7cbd306062f528e6cc2b1875472e55791c995262a6a6d0c84b0b0218b46d09094a38f0fc41f351c581c6211a8e1cabb0c8a2af2799cbd31e662f528e0cd871b0241ea8dfcd931b1641ea8dec1112085366e3158d9b0c4936367888d8d1e7d46ee1168370a37307b40fa8d76a36f104c1bf8374a36b060c0c28dd0a36705d40bb8dd0a36329b42ea8a6e9aef0dfc6bb51af904e13547558d9b0c55468631991a0a35b123442351ab9f0e41ea8d4c9eb13d2469e07a80fb1ba9469681c8dd2a347375c74886930e4d468631c8860a33f2f2c5ef519d80ba416a8cdcbdf17dd466658f8e3f1641465e1e183a4a32b40a46b9902a9c2338446ea4d7786fa217a6b7cd6f1aee400a8c9c6371bad4646718918f8b2a16646e9518d95362aba8c5c6370c55461e4238787230d46266ef8dd2a30f211c26a848d2009461625990089b3f3cf46cf9026a307160431a862ca303211c2a484cb201545fe42284bf0cb242128bec65122e13de62048f78a2f71b7c36e8860a2f3214c1da88490afa1f348184e3f9c7e086c4275177876a00ac13151759dfe01ec80251738c9e45c62cb864a9b9b3734430516f9dfe030c802516d878e0f0c844516b8d1640628b4c0ff01fa217a8b3c4c91e0e151c6c88f44a2cb13242a48546a2c7168c2d08dd2a2c305146e8515f8d0e1a3c847515d90961f3c2e6909e9b3342248398db31b31456e2cf859d1ba54566198832f1ba1455e13288b904d1455642284bb0a923a626ded0311b7a3cf27b5cf6b07de40528a9c34306560cf44298817202537ee6fd8844a2a3220c82f514f87ea3dac809514d914a0e927fac3351fe93cd642281e31e6941264298111077208647e288cd2091452e106907ca29308b483e514780c241528a2c21120f9450e1a383451ba145060369090a27f08641dc82629ed73dac2038852a27b1e543cb8dd2a2771e5434a908ea27305fc0848196a26f1dbc187884ea26b2f7c5f08f05178e44ce5d48bb2a263072c0ca512f875a0cac71b512d86fe104c1bd512b908a415c43f9052a253108c0918370a24f30a461c4e1b983a2fe470d512597ae2fa2891cbaf179144865d78bc2a23f2e245cf511d9f6a2dca88dcb5d16e53ede5ae8b789f733ee47db511995822b5270fcac115b543268638aaaa1a32a5c5554e73952e2ac272dce5b151137f66fe8a649cdf292c5324e759bfa297a86aca4b14bd436686b90d917b1435e86990d71789434e86990d51761434e7ec90d317413f667d78fd917153ebe7da8faf16e93ed67da8e751cde39cc5934fb59f6a2d7a73ad0cf1cea434457650cfa19a433c56b50cda196433456150cba18e432c55650c7a18e432454c50c79cb6431c5454e5b9cc6396c53a4e639bfa398c5304ccf9bb6333c7418e1e9bfb39ac6fe8a4ca22f376c04f8063030a016a7cdc2a30db21b8414c8f9a9fb717540b28fda9e1f376c2638f0e9e1b37743cb85f91e1944564148698a22707ec08d5111884e04b276dc43d0739393e21e82a69f6710f40b54e53887a0462730ce611ca53e9673089d91f4a3ecc4f84e6b9cc239ac72789da9e133c2476d4f7b9ef63b6a86ecf0921b9443e7bd90dca21b310c629510b9882314a884cc4318a1441e6208c50a20b308c61a5103984630ca880cbf11bfd43fe5e78be4a1fb2f445f150fb979e))) (q (q (ReplayFast.packedGroup 6 0x205c74f8f3d211a372c6e650bfa17e49e26ffcdff24f1440e6ff91029cef39dc7334e0b9c1629ea882d0e114f949e693c9104a6df49e46184e5d9df62f5c5f64e659cca466472e8b6aa6db39945b3527b9cca2d9277dcefb24f54dae782884f1e6617642eb8fd4a6d3029c2828846a6cf079442481e90cbe21129b2c0a70a06211a929c81524a547fe66891fea6c7077c8d981daa5cf3ff46e88ff525cd493e9278852a6c33bcc18d9357108d45064278405228140a61da90289cb7396c4284f699ab23da29afc7d306560e92921d24310a145e61d69178a2771be489d5145865e08b48a24ccf9996333a9aecf7908154bbe1a292eea6b7092419f92869f1f121c7c752dd8db23e0c3708e749af331146238d7925b939be86f8e6ea6b312d42698ec0a6af21443b684f51e754d5621d9014a6a71a2438f5011908e3c4c4489010a6a3214c40a8dbca69f206c80a534d904e40529a5c33f068237429a4cf4d20f94d1e40a8854a68b44f480f534389f64d0633385f322f939365f78e4ca67f123479751ffa28647fa99ec6e510a935b62e590969aeb35d46b6909ca677077c0cd5051a0a2223482c533986720cec6e84e7f90a21db473f5337814602946e85335a17e440a999cb5916c14c6e98b931b10bd4cc6731927d1e32474452c4fc99f92123c4254cf399e633dc0cd532f908a019c72c532d97b64cae93d8beb1df54ca63de8c46a64f341c0d94d0185be2efa67fccff1a0a066a67dccfb1a02066a992c8451d3223647af51eb8b9647aa991c5f10bde374a990c70d0e223cf298fcda31bad4c7666e8cdb13d627a48d480ed108a4964423524da49a3ef2812c81f2049466e8cd8e4ca6372e0c1508b84a6331a248475317970a0a745c15315970623145c25125a24a3ec2989c2d9177d4c4637682ab109d4c3e42a900d1192426a986c14f10954c2e423878320094c26074856310894c1e31588eb0c514bce27b84b30bca4bca982c143028e3742981cd7701e603e47a84d2d9a5a375267ec19719fa0672980caa71fc24bfe5578ac4a20321144df9100a5fb4bf44284ebd8f06211a71ac8511c6a239475e52fda0e2239481a52099036482297dd209109d3ce60db8f38a5f30fd41f352f790a615ec79e52f58de61bdc6e952f38dee134c80452f195762af47ee864710c14bbe158820d048647fa976c02504c53ea64298405042e3ea27f4c0e501ce3fa47454fd795963f5c5538aaea5d721341228e2ca5d3213470c88bb1e353bb67768846a5cf08a41549144a5cb122c971c59925c311d46fa4e239de61e0c71152dfa3c2470c6eb52dd8722217a96dc8510dd24b663b6906ea5af44dc8344f8f8b323e3a968c0a325a14a8e42892a320694b5613388b704c93ace1808eb2a5a70eb47a04f65875a3d92968c07b20b54b3e184885ea59b49e461752cb828a2122964c2131ba9419645b9064a58f12ec6eb52c5878a0de2961c5090a0e374a807d00f11164042960c5f3257f209c40752bd896a1a246e952bb85d222ec17352b9842e3752959d2b310a537ee0378dfaa56f487c6f08dd49ecb455c0138f64a56b3cec71e8f4aa56742344749026a563378417f8dd4a55f009c7a0c2451e814ab60908370a557009c91c52a98216065a953c84f0d12205478852a38d663eaa8e2c4fb0a16471495152a58212078c0cb5177861a45da951c845004e0c348285291804e0c3494852a18526217a94fc02704c94a760138dd4a06f039481b51c589f614048e28844a53741948318065041a3742713ce2719ea403a94cc5091d754a5e5b68b8f16b2446a94ac84701c201dc7f85293a0aa33ec82951e9909619948f44f9f94da29bc0b281671ba94546154820d22a23e7a7b3c5491ecd4a4610c83ad04c540064238fbf11c2400268ac1971a2a066a947c21304d54a367028374a51712347df528981ca039c42f5287855208b48a552859a623752814c849075a214c2be87cd205145ce33591729f9301047e4884ca50710ec21c90129c37214c1d68fc4a2033984735921513a547b61f891eca0d3098446182689ef7213c7bd9068a4bf213c036925f080a3dee46390909cb71e0c28090349ceb37946eb5207909e481c83f51dd9ca2296442291dd137e39d44258f19244a396a861d0c31ef542fe85f91009f633ec485f8e1a9c97430c7254efba17e3bea86fce5121bd3ee68cc8fb89f6b39448cc922d1f6a2de2733d1991ccd4336728922d219a2b6a732d1991cc943be8cc90ee9c1739447054e6d9ca239b26fed22d1ca237f2870ce5121c1434e91691991ca2434c5e14faf9ca246649168faea23b48b4728919922394326728922d2191432e728922d2195435e91691991ca2435a7ecd22d1ca246647ec8b9ea50348b47288e74a19f394491690cea4ff48b472890cd15a949f6728922d1cb5398e728922d1cc539ae728922d1cd53986728922d1cc1431e728922d218e2ac2872d0e321c9443e861910e9e13430c78450dda18643727ded0c31f7944167d89104a2073ec48814e4da17e39326ffd0bf17e637fa93dcfb1183d49e67d88c20a4ef214427e86ff206949d611682e2a4e7054c0aa8dd0a4e3229c1d24f69908e356c2408f68a4d321247c984770b9649a2937cef30f061dfc426822f05c549b60a48848a4d71bbc3788dd2a1272124849926991d23dca933cb831f36) (ReplayFast.packedGroup 6 0x436636c8dd69ca32144371877b209d48b689290e11e0a2ea28ccce871f31436e86d8ef49f631db43718efb89ea1dfc82753318dc61dfc9ab4e099ef220548354e439f92390aa1ed43d1c124cc27b6cf6d287a382477d50e19eda3824a1e90e11f6246649168e5121b22fa28eece09287a4772922d43d1c12491288fcf6d223d3ed6a1e8e0921c23ed2866ce09287a433287ccf6d21f13bf67b68efc9bfb38246fe50d39eda3824a1e90e121a54476704943d22394326704943d2191432e704943d2195435e7b6943d1c12438486b52819c124a02867ce09287a433a93fce09287a49fa93ece09287a49f2731ce091cc539867048e609e3350f478c50c7a87a382486350e5a87a4392871d43d21c62a445525443a8863b5a77ad4431de951be7b68ba2a8db50f4547546ba87a2a32a34cf6d17493f667bc83f12025464e31a91929f5f50f47b68e091f5e447ca228fd8a8cf3c5c5535465a79e378c90f54639ef251647bd4d979c0a488a6cacd951b2e3cf2a30c8551dde05f4743545f9bd2217aa2ece3f1f95516e5638a9321a1338e6718280a8b32054036884ea8af4f3c1b95455891a360c6cc54538386217a70fce1f1ced4f4608593d0a2ab405447d9154a8a33e04a19544f908e1e0c9454d2d9a0633bc696544d86323832a25c4cf2865512642a86e9269d511e08893d0a88b2db498a8b6ea88732442128c929faf2ad47eb5441a2c619ac325543f8396071c6ea543d950605ec5425047a096226c823543b9e723f9aa1cc02905124b52a1bc7570e963c42a1ad2cd187950ce35886b31ba543168628262a8633a5478852ed861a4bb2a17c1f1266e076aa16c3152759395642982191ca945860a69160a8571db438f5429a236509e88c8fb8a5a7375401392d2a18b43140178848a22f01f41569116a84b37447a78e8721654b9627c86b325c9508e8909124a8430bac44482eca80f0c34a03541f93d627a42b0855f10c15076704884713aa485473152f59ba64bd4847541ba4d6213a880ce09108e274c92c8e629cd7382473591009c13269c4d48e09014e211aa0cd27b16f546f642983af2379505e73e81c1247d3e164278f8511ee41fa735ce6b1cc249644ea54159fea49c2a09cfa124e550463a9875b2009503e94491691f7d50366fd806d20fd4af64279207257a3d12a05ce3f04324822a04cce719c6099aa03c84f0432497aa02c853042a3f0444d904a9ceb0bfc39f8e74a5734ae47508dd51ea24132a01cb831f062e12a00ce77158a2b629ffcb8325ba2e129fed0791bad4fee1548dd0a7f30b8c46382e4a7ef211491c9057226e48ea7d2cfa526554fd6750921705d201dc6ea5209a412213a77dd0e11df639448cc922d21b22fb273bd0e11ced3ee68708fb89cf3438473c50eda1c243b2712d0e11c493ebe8708faea23b438488e4fd9a1c23f629f9c84f1baa3a84109905ea7e33de480b53ef80f20b9a73ace751ba947be1e191eea7db0aa49f5c21f20f94fa6186884ea7cf08bc85a8d1306e14f9642687831b314f4e71f8357204e3de49e953e38b0643029f0cef3243633e469652bf8dea4afa67cc2ed19f20b8a9efc419084a40729eec85510361b9480f4ea790aa1ba475353db83020adc03d90b6a7b3214c087838320854f5e7ef8bbea3932b247eb8fe123914f568e78f331bc23d429e9c17907cd4f462028196a79f0e4c1ca8dd4a79b44dc186906f0dd2213a6b6c84b090a35b27c4c3b7075a3e229e5ca6d0bbe29ba815cb830dc22e1298fc3b7075a406295bc395256d46568ca931f20554f26288850f2125461e8c3866d108d4f1e1f68df0a78b47ac70e53c39142465a84ad09d212a3f241e39020a75f4ebc81c53c18d164aca9dfc4850b96427a963d2c7109d4ef66f38dd6a2e720d42f49172a56f0e4c95b53bb99f64cba9dcc06701754ede91083c3276b344c1bd4dcd9b9a43529d9cd1720954b1e9638e92a707213c3959382a763172c239902ea75f381491051a59a9a35442ca85750b0646929d6c1bb036a217a9d5c84d204621dc70c53a98bd617b46e953a78af218d42e3905ca74b21341e5803b20414e8e42281df27432114070932ea59f0c4c967515590aa4e1480d4f5f908a3d7c46c9154a1c32b9c9b38ae4a20b4414870939f14c543868708a7aa73f29b45378a5b115629627b6cb9b17320abc7b6884ea34b44f48d2517fa2fe0524424539d8aae15746eb539b80da078c0cb88ad03294e6626a920c9a6334c4695905ea72f088483e5395875a083c1315197867a465a9c9c845061a00ac7e85391896a40229c7ccfb19fe33cc850538d948e39bc4248a7714f2474452c90d4a717212c6b181f1235a427a96cc8511bee4b629c4c4f30c954e1e9958f2797b62f747ef8bbf224136d66d2884f254e20546da92c71e7d3f267e48f27108d4e16157884f0dd221429c1c68b240d3d7e42284bb0a923d7a9c0c8470f0e47ea9bfc19d1106067a873c6e921cd4df642886f50efe40d29bdcabb038e2af29bcc84f20be220c8315377880637c29bacef325d54dce42990e7902a49e2875d0eb21ce2aec55e8ab311662a9a9b8c4391e9a4262733c853102e3cf2841d0831b12421293cc855202623c480b4dcd908e274c7048e60a2d7214c2e685c90b4e171c74a8dd70f7e45aa8a6d14d1c6e0e941e38d98a11b215442985eb0aee)) (q (ReplayFast.packedGroup 6 0x5586019902b85124ba2798c10f1e6143ce5b6884d21ee43cc5c18b8520562dec36c927b25be557e5628e78aabb18dc7c8551fa4f6547aaa9ce6b2aa5552e5e38b632a95556e26a862aaab32e44a34555797524482a56c9bd108a211c4e994ad24b248b6a138fe124fd434e869922caaab49fc8648fe1284d554e73794eaa9c3470c93194e0a8e72f541809472aaa3355c79954f7909a2dbc7f194f6a8ef2054a3b554f89f244f2aa6d15f1ba546b68d6930a9d7b214404d8ebcaa972ddca5d5549880a0db2aa3d13d24f1447e88f911b2a8b509caa1d2df1bc250fa73dc4c90c5d510ea218e7aaa83107474383e6aa7f1db474c553da6d2026c8c3553b9fc2387aa9cc48d1b0547868f08fa2aa6f4db45bd4d919b223bb2a9ac309275946667a69198aa673bfc9fc55319cea42a2a8bc3ed2a2d3c8e4f58f2313d13af69b48ebc9d3313d474c530f9ef22054987552fa6d24cdc75ecebd209d3c4e42380991e2554b69b485012742211a72fc5e1232617fa738ce711cbd54ae423944b261554a625a8f3ea8c31064a308e88a6034c04a5955278b02375aa92c9eb273a27a2a91c5d10ba62182806c8cf2019548673090d4aa3f2deca8ecb9128d943e66168c3b189e3ef47848e7121f2397aa8dd211230d54661fa806d0335545e1f59288aa2b27ac8b489e8aa27211c246866d270154466168c3b189e3ef478494431cf643e67f58e4b1892312c76f8c25224d39968919386a7c7141c961916327c53c4e03d8f12a8b72a4c54d8e7328b54ff65e68bdea4ff2a4c865942728ce49faa6bd3ad0536535aa0bd417037e48faa29cabb157a3e9ca2954e1a9c229b26e2cc45256e311a8b5c481213d35ce2d58d7322d5370e39b8dc30e7237149fe51a59aaa17d48d250eda1da3992712ce251cc943be87690ee9cd338948775443a88639a2738d4431ce151a6a3490f89b6b51a45dc546da8d22eda705ce0b28d94416882946c9cf32b7c73c546b94f251aaa12d1b5284942567189094a7c31dfc9f04dab9b5636d29b8d37110a93d769b38f5c9d1f3a3c422549ba936212277dcefb10a145568aa8854a2e714048b953758f064dd28ffcccd23fd439e8738854a71707bc9c54fa999ba33647d45151a2a2213aa67c6eb299d3b5e2598ed69f633ec44285331a66221429edc09927b54fb610593eca28b0aa48a24e459d623912724c2311c913ee60308196a9ff27ac4f494ff235152be03994aea04b1dc4812527fa4fe3ee2a50d4a11889543e2f0864a9cef2b1470f519b979a466aa6bd4d71e7143368668e76aa1b13dc27c8dd2aa173c647394fd59c820c347a2506185f24182a2fc4d11dd951cea39945f1fa94e369c6946aaa133fbc840546f971e51baa5ccfe11589476e8ed94b8a94b08bca525507a1520bb490e8ef31da5341668282e4aa0b27ac07789e8a9b727ac4f494db2351540e8d5874f1b05532e18d94caaa0321443b4877720e138e671c8846a23344647dc54ff9bce4e7288ecfa3223953f69b78c3ca233531488c54fb9a5e3752a7ccb59109a2dbc7f19496a52f46c493350d997062e1481590d8a10b120c8004d719ae2421298ad46f262a4a5aa7bcb7729b9516ea2d8f17158953d617e830110bd53ce07b9302a9e32b7473c54ef8e9e46aaa76cc45279e311a73ac3031ce949d620c8dd11d0e49d2a75ca7728d54a3e141928e9d5f3abca6f54e987d60f9aa73d2b1224953961ca94e3a5624cb2a65c2b7299553867ed8a6ea99f12dca6754df9d0e47fc6e854dd971a51ba71cc1f91c71536e6f2939ca177131c85d54d984e209cc7e554d7852a4eb2a6ad0d51e31534e0be81811ba1534667b8d0525753d1e7a38850a99f179491454cd85064132a65c07b05c55286a508c46a99318d482e54c79e322a72a62cf1921a13dfe7508f7e9deb2f4c5ea91cf1ce93fae7f58ef4a85350a488f54c3a2364ffc88f54c196c62dda73ac7451ce952fe25d87451e8952f65e394bb971a52e6a378bb2a46748cca3754b7a87e379c96f547d94da29bc7cf8de328f9516e54e8aa726022abca2d54b5978e4cb27bfc2ed05d2088c7bf54b395b239daa58cf19153a2abaa57c05f20b54a161768cf9250952b64de8845108e274c92c90c8a95721549d48ea6a953100442f54a7845241f2a52ccf91cf9528e8ed946ea6734ce48e350cfa19e3ee2a50c39707323752a4fc84b0cce47caa4ecc4528ca311aa4dc5c70af640ba9dfd3bf109552662448df4a33346646e853c783ce0c4c9e3511da23a3f8c88f5497a236447aa4ac1e1062637c2a49c5e30bca374aa3bd47710a552464228fcb1cb234bc745500fa01e211aa47c0ad0156098a870d0e121ae2efc7ef9124a14301dc07582fb2141523634791e6a9172e0c8bd8b849d1f11dc2a58e8ea073160c81c5047a08e214aa44c8490b9611dc7b9547f94b251fc4254e998f06413a6b8cd711d31476e5b7884d16b23f8c8ed54878eda4212a3fd28128fd52162458df4a907473c6ea948197a60bfc5ea547f9e324894a1e523396de21345b18b77246548169019204a5632f4c5ea91cf25623cca774c4b51dd14b1e9c192c6a8fb17542ed8dd6a2771a2489d547b890e374aa1fcabb287e2af2a3ccde31bad410608f9040a8ef044470454759b7646fc6eb547397a60bf45ea5471909612347c04ed78bca3ba297dc68925f5) (ReplayFast.packedGroup 6 0xcf485a5157841e529a74dc4191d353f9666e8cdf109a091473e822507864eaa77cc4191df136163168d850c493e1e423848d1f0d426631790990c4d53262bc94c8a8f3475ca3c8f9e9a8f211c24687870cda1354801541b9bf601b4a0d9008aadf10d4ab74d499a92351c7f2956e9fdb4a4c7f691569be307846f84e119ba61a5497a4def904218e439e87bf1bdd3c7e78f8de11c213b2e76592c0ac5746946e95629a42e3a2ab13c2ab202541ae42a86ef20d558969da8dd4ac470c7c7f9562190aa1ba4835561f9e8e0ed40158d26ac3b173c71853a5909a0c6c11793a4a3f30cac8fc561b909a1e1c76c5619a0fe481c6fd9054ac2f21140ef9086a47b48f46ea561588e611fc6fa560f82f6583a733ce6710a5584e99596119e0a2f6ab07c3d720353dde4539246a01b21548068f76ac1b08bc18d82eeac173aec42a543d895e13148045129845e44a2a3fce6b28fd4916922943d1091582642993d91172568a6bbc3c11aed581e4278d571aba3a44372907eac0b357c6ae92152a4a211ab01c84709ea1dfc77650c5848a4312705ce0b14da44147368a47148a22a453754b9909621242e781689f873f0c4275587848a561aa9dd53b1e3154bea978850a3db05cc8f6527da4fa52e2ae3d27d2b8d43368668850a8c3518442a5593ab262132ad0d5a11099568ead18852ab2f0914acb517d89e645f2ab0d56110993a6674c8850aa5b13eca965601878e1f529c6c2b70312027c8ce55d58dfe57527ccc2b51f31409632e90249c2338445e951dfa3be4e32832c06b20c957fe66c8cd51f3d57f666f8cdb1f3d57ee21182e4abf338140ad9096a6f3213c10982f326f1461637f9184abef00b482a4ce7a046339c81055f591420e92af9c3ad24e13d2671f820d1e92213a848d091109d42660bd84250fee4262a52d4a5109957c62bd8e1ca94b52941179022a8ff51fca6a55efa3d638c2af6c20927d553ce12b9022a2ef21241229177041a45828cac37b113e0dda708cbd5239e384292ed25d232941d6426869320ea1b641355141909e08648a05393a7262912848c20d21214e6e758939aa6074c0ca7980f11ea157ae1da92d4abd31e0c70055e780c64b42858c22d216140ce42683cb007640cc9d255e5a00a03a42a3525d90a615f440b8dbca69b215441a86f5269a23ec92e55e3a27a2152af0c817203d56ae40a95aaab7756ec4285349a6923742addc8352b75577e41a88509d8721447a382451d32213297bd2f71d86409a82fc84f0552083482f501d9ef20fd480e55dd99a63334743841d05c5576e4268ef31e9621e475b52018f9a4802aeccef320d9535652c884b109229147fc94d4a76b4ed41b855d7877a0f0494451e1aaaa4784a1355d58bee48a2ae9c84701ce0c5c7f855d1a26e5722ae7cfdf1755569ead38dd4ab9b08bc9db55cb84124e5a756c8531baa085475655c9908a009c0719052ab8f52e4a5955c5a4c63e7a962cdd51ea24b12ae1cbdd2655570689b8e3ca107420c8f554d7836e06e4a6b8297053e3752964cdd51cfa08949d54fad8dd24d5a831d137109e3a8483290631f5a4b229d6c28d275956fe1798223243556f643087c32169399e2be8e66ab7721443748ffea413213c3749208ab4b56946ea5431902e44f44074fc39f8650c2adccd8d256d419e68992849ea7214c0888f52a067230481950a390aa10648a190a29f330d247cc5065909e419483355b795362ad48e455b58b9e058442555b39f92123471655b184320b42985c8470cda13d4246930aab5f10e49aa50419baa3ce4820557daafa2142ad6c22f19f152e673590df14c653ac54e90c729723c62ad5c855106a1ba48094e1f97a62f5439f9524a8e751cc5e9553ba19654eaa33c84713aa485494051bd90a60cac7a891bcab07213c85b905b108a37ec3b68f44a3c7019482d4f9f94da29bc7cf88491ff2212c8f19582a48f077c0b69246a727211403681e32725433671e90710d624b0aa2dc9bf108a211c4ea921524fd3c6673590df14c653ac86a8f1928b62a4c86590cd28ce387aad4d37b29fd543e280950eab4f3d44ad2c22506f5568e08783832089568618d8e2ca0d7215440a906aa2fb19ac8be559fa8a60a347d3506ba27a404a9d9d3b320d544c60339130aa1f19a4a87559daaf2495a9c4c6690be64e22acdd175215d340e913932f1a060b92ac9c2832b25566677e90faa04b1f2c812542da85a408aacbc3a9050e3f2aacac6bd2a554f1e21893c6a82f3bcc700557985060a24abc52a19e720a449d64fa795762af47d3943f03860a449505579aaf2505a72fc4bd1cbd564e1119022ab235224748558f84b2096c7e8558d876e0e92ac5c4f3137d56269258dd2ab0f48fc7b0826aa89b1084a26538f9e724e3c6ea554790aa2054aa353898ca24e229a6c8550be64d32ac2cf3901f24eb2ac1c1611ba94d3e42a85e9269d560699594bd17b555fe68b8194aafb1e0ca198e00aaf7540c6eb5579839207146ea53e788324f9aabbcc551f794b1608e92c4a6534ca46225575830242da9c7c067271d48de91b8dd29afb3cf46be8f3eaae7106491155719f924ba2ab7c417289955b69b3865120a955ae54d92ffa5fe52ca9e3c3b3278d477e73794eb23be51aa81fcf61207d55a612f9058aacf1f341d24f31836e3cc2ab2ce8b1cb1558e2d485a51e79)))) (q (q (q (ReplayFast.packedGroup 6 0x21328a1ccd122855a16b428854ac6b524cb1a4d439a863522708d4331c2149f693e953aa68720d49a156b38b2e1984326864aa2cb13d48b24d6d9ada212a728ce5110a150f627e943cacdb59b4428533f878a4cfaad5d5ab10a9455e1219156ac730aacb1c562383ea588a835cd5320d5579e15695e6a3db0cb48f65051a0a22112774c6f11dd159866b18eff019e401aa66c2232999583e1a1960ea1df211c4ea9215218d562eac589d4ad6b2d64a875673a1d659cc712550faa1e0524424550faa1e44147058a591cda0504522550fa1c6543cb5a90ef2cc22a4cb5a8e6915a25acc877814f23bd598655396612391543e54f90eb21de56dca878e6d029229128eece6121bd59860a796751cda05245224f7b909e0c341098f7aa3bf477c428884b2cc245cc41a8aa1268647728efd1df29aa21540aa815326e153564e98e61029253528efd1df15425af28eed1dd2d7b2a747eb56b5ad6a477e0a781492cea29147365661acc220d44285661acc2477c0a48a44acc321442f0864f1cc239acb3089d5137e19a471787830b3a167c75d8ed71f553a663b68df728663a62b59c8512d6639b488296bd2d6639b488290e32d7e5ac4b598e6d220a05540a488492d7238e40a7884b2cea45ccb5a90ef23922a9c0a993709c735ac40a4884d03b25acc736910513aa39848ef96b5154243bc7eb91c9153a2a9c71c94d4ad7f2a4c54f90eb21de44145498a9f2a1e56dab5ec9d31cc2477cb5a8aa121de3f5c54e89d31cc2053c0a494d4ad772a9c7f0964eaa1f053cb3a814910914dc60bc841d27b63a1c9b856b9ad62215441a81491092193cb598e6d220a5ae4a8789d51cc2477cb5a8aa121de3f5c54e814f29a95ae642682452d62165c9d2884aad6f08547e556b1ad6639b48828ad11cd25ad4b5891df1cc23ddc4e956b5a1c62a8487551c995422acc8e4514b8552452ab59c14914895ac655390e321d243ac7f08a93153d5abe3748850ad5b0f1c1e28f2ea2f745ec1525143a2864522a74c41129d148b6865922ca54b01b49524fd39fa642da6c0cd811b1618aab55c195038e18b2793d1231e4d3b9e21c8f79102a3b9c1f3539ba736212271cc847007638e2b54c3f507e2213c3448852ad4f2114015964320a95a9666e8cd503be3ce4033816d1fcd3dd620c8f74ac232eac42791232c215a8e6228c470f8a0e4c5368a6f2bfe51e4a4e88490bb65a868e8884aa62b53dc98a94dcad3f109420c901ea6234c44b4ed38510a958d66e985732c695a6e1fa911b88720cf41f3546fa9ba51bca22911a9c1b0c8c1e48e0cad33509cb4bd5ff279652da8a0c84f061a4502b4ac66d0b063aaab49cddf24e55a4642384fd099e46b2b47c8470efe380a774c5f71dd13c7642780651e395a3603a82e6a4cb2114036830d03be499297cc33d08724be2a2fd45f108d5a2e7029573867a55cab44c11f07060dd297cc17925f15a1e9a592229eb301b47ac5685904e3b3c80d4d6da77e23ac6b65683a6ce193c0ed56819ce210eca21530993d627a498e930927fd59fe5e9873b17a9553e27b954ea5f30aac97c567d96de21347f190f6acf70a3c9d65679a36642dab33c48d2ccd556e413955a9e93083c7a48852a77303849dc51658cda459277bc8511dee3a62b3bc2eb21523bfc2128624a2cb12343c19164aceb212c52c8ff92cc559ceadb94f09ee715548404da39b46367484b5083a1063dca8dfcdbb237e47aa900d2011c6d59c66b38d6b205d59be1de83c110bd59b63c19276a87b1bfca1e50659d4241946ea547fa8fe4342b35ccd3199a21541a28e88acd3339c6ea4d29a50a0dea8eec9d5108e211490a91dca1eb0aac6e88e152bcd43c687890f5288a2dea945d28b108d577618d807f045257729f5c21f27d634a485450d59cd64352a25c84d109612347c0878328962134425848d0cda45946cc56678f0e151aa25d44b0a8d59967439284acc7298ca7556619cc239ac4ea965f89ea26fab2ec24920f94fc6036819b2a324fc27f6c4051e6145c63339170a5db092c9765619909e3c447209618a99b337c66c94cc9a4f414c6938fecaa0f42a4a838846a10f2114af29086acb70f1c1e2884b0b2e427aa43d48710893bc64228f671de159660f581f310bd595e1869462acab05b40ef81daa67f0f1c1e1933f1099594e84f8615212d5016a028f38a5eb1a4434392f49ca31db472856518b9641e27ddc66d09aa3eeab27cab3159159366739284ac971eec3e08860ac935414a5b53a78b024e9ab23ceff2615380e423866d1c054e262408546a227444c20652db90a220d496d5463902a518a8aad385055645528add15b271151e69e59478ac8b4ffca6e53ef909e3a849f793f2a53f4a7c79c564390a20c3442791370dd23cea9bbc30b26ed5336750821329993eb67d68850ac830c6442f55719bc6360c73e9570a5f3106497c4ef99df221528a5c229229558fe3758ee8ac7b38fc1345063aac2418a70cce7d044a3862b16c2832c59402e423854f0ef2402ab1dc34d069e065a99fd33f109558e61f78e9aa27f0c34015913e9fd33fa41c4838f251158de77f807f2a23211c3358501235950e61da8245287144368869510ac6b463c81c5633823e0de2b18c245109a3d1c72d562f9b5e429ab16c21304d13d4e429820f1ea54b06a198850a80f501c42750b58786) (ReplayFast.packedGroup 6 0x1ffc3fd87970f2a5de69089034aeef473c9ff57759da626fabb9ce291bad48be9178e6aac97592c7485771984a47326bcd4ed01f235e291bd211246d5b8677a919ea6674cccb70576fae9a5a02ac4d2f32b113c7e61b8c4d189e311462391d318760e5478f5765a66a5d92bb6cf052ebf43f49fe91032ebd5d76887975caed74424a215769a1fa4ff4bad522fa45e598abb3cbc72e5652ea6fece61245e37f2babd10b2ead5d968cf975eaea730acba9576396b249eabb0d0ff178e4cd4874975fa20e393488794352ebb510c6269108aeb74cd47269759a20e50d4babd10f189a39c4884cfbd21b53db686b8bdd1ed939765ed8e5ca24f449c625536fa6de4422baad36f187d4b369669108aea74b3461f50eb979a2f8287fcbcb21fd43a65e58be0a1cb43948744e739ce643aa871d0e321d5443e63e910ea1bb31f486e50db98fa436aba8cc7f221d5d3e63f90dcae9b31fc86d574b9bf640229d6c83510a9348e6688d22a8371094a2b5405a80a214a72fcd571cbd35466a8941a9fe70f047f95019a032214a8c2c4f7230959eeb3d93aca2870ad48a14d439a8a350a863ce6f218d5cfe219973ea93f527c42553918dd64e42821d04310a5478e0b891e2a48b39bc922543d8bda50f28a5c243229541ae6a7906a9cdf39ac737574986863afaba3d19d1ba153ae11883749bfb37f4a7551799dfa43f2b22d64517655c161ca9704a0331a2c3e290189cbf357c72f525da4ba45e2ba2cdb71db15d0e10c92ecae83345c75f573f87560ffc1888df09fe7107c7f956399c2a58e2b9ecd7901e23712b92d3292dc638a4b924d299baa089c694573b96b24762a3cd479284d548e6228c4723a60e54a7f5119954e44629dec20d23314f2e8eb93cb277944d65df91352daa2f2ab3fcbbf21fe43ec5e58f051752392ab6ad0f12daa36d27becf7d2cfe548ab9cc9eb0aca27a2b9bc73f29b648b2b13c9eb13d254142b28ef4aa47548c9b5573190a60fc4b988eaca1033fbc8fb9080a6234c44b13573596c62ddc98a573396b22e0ca4b573190a60fc49ec572f957a190c55d572d99be3374a01572b9aae356486c57299abe358486c4f9f99aa335ca0156e596b2392a6f6cded0f765b929ded3bd1f3d5c9e8c58dd6ae4b3114623932924921f0c8fb4e7b8c6e39eab91d5fd29fd5c869ad8dd09fb33f6474d571f9c0a3afa88ad1150fad42662649098adaf212452291d72dad5c766c28dd6ae37542cb805719a8de2ecab58ca632d613e468c98f90ae2f214c410868925655c567d089d2ae273f84aaf4f919f22375ab88d4dd1b69412e1fc904aae0b499cb82570fa3ae3e8a725cb611c955c36a63950aa9ab2a6ca6a570b8dae37b2725d1c928d9547e7f1951e9fd73fac62a8e4aa0672134117831b20655c260ec8ad0ab631014ad853538dde20549a9546b90a63d44a3556cf94b2212c85192812d9d5c1eb57880ea3972a9c2f391caae0b3f84a144f1f9e3e30aab81cfe32a395c0678b9400a6572a4cb604f279e4e4caab7fc415081e217ab7ecfdf177e2f1a988d31110a13dbe42683c31edd5bee7a38ef320695be6b5d8a932b6d477e5b091deadef0b9446482eaadeb37ec2938e58ade70f1c1b8549f8b2e527ab78c18924e55bbe86a94c5284e2db4426949726123ebab76cb631f6d5bae7438e9aac23358cb73510da6de30f48864f279e4e58429fdc2ad27f55ba620783eb223555fe68d957ea95f028c0bb94aeadcf229c0ed56e58f72375ab71cc450f86311aad6c4192b59436686c8fe310995b86aac96d528d15b7e0a7884b22fa052442456dd9cd659d452356db81a240828acc8531ba245640858fc4adb33fe4b6bd5212989428e52c90a2a8f351e4a62546daa3a51b4b6ad44516ed5b4e8f5909cada32e147f186b91099338e5d4871117555ade14196b6a3c701f415691e2aa53213c378952899d733ac67155f386560f0c12295f2ad9f531c9128e6ead9b3bcc83856cb86363ae2b64c84d050a5b1e18a9022ad8b5abc9888ef8a73f053c4254e559d6215f442983ef1ca93d96a6b8f64a80b06e47a89404a9530feca54546b90a60cac8234e6b9cd653aca35939f21a95b0ea138f9f29895b06a859401296638e678b90449e3f4cac78f8bdaad73211c4e9925925015ac6a75922f1cc15afea62922f21a1488619f822b24415af61e19194a6e33f2c1ae835f032d4a86427882120fd532e20c822f2995534e155841929a65a6a7b7c22f06363dba9d6d3ad05263ce29d6d3ad25413e167f791ea9edf21347fe8f6f1ba1364e86a94c49b17362c6c98f84a72313dc9c85045954e5312821d04311724112a6acaaf2abd4bfea6392fe9cc33984a75946b273e5482851d1dd14c651acb3a8a472a41554e4248a451ff2554ab50ce6f298e291c7fc96a1148959ce87296729a47333471f8f491a463cfc7bc90a2aae355c4426544b89ea512a6fed1dd1bf951b65c9946c9b6b2e4c6da5469972651a2878cb911b694db69b690f0a3934db45be527ba4f643c28efd27b16f939e65638e78a9672b1ca594e0b9c162a7aa9dce0b1541438e70590e2a20b441454f4d49a20a2a82739d10521c549169228e72a1a349148684e6fa48a2a72735ce6b1cdd437e73590de9cc339847375677876e0f1c1d25421a84259da97ad2f51ba54196832884ea837352ca0d523da47a)) (q (ReplayFast.packedGroup 6 0x1db4374843b102a5e2425a8f0f1d8217dca948dbb16b230dc5b08b7726122ecc5e397912dde2a9c311901f0f4a1e6c6128c472eb15e26b23952f102a2134425884510a2212497286e92f4e1db48d292bd2f46550421d913d2866374c6ef8689211e457c6c68f3f046247acbc48aa702da50babc4d647108a21443b697a70dd254bc40a884b1092469442692e51ba61a246c68c37227a50cc8af8a5915262db45688ba92f462efc52289bd21be4414b6e95b729e22a6c86a8ff92d825b94b1389d52ce65d8c77e90ff2a8231545f3843b2e362ecc5e3979116b25bbabc8d72f24c64dec6e292b12f215bbe7268dff177e26f442296ef2242570cbc4979b23a63e8cbbb542f90a21db40f8807f1bf2054c9e4942f266e413c9b38ef31c4649a473a95faaeef2efc5b6884d224a5ddc8695541ac8e54bc426884b108a5504bd18850aa8355045538bbf2c8e54bc40a89bd21be2a4c88296dd15a259ccadb94f12ec65e9c5d48efd16da213454d8a59109621144288be70dd21db471e84f709ea13e44ea913d029221245228ff9234a58ac86a96c12e3650cc3448c552dca2ecc97e908f22be30dc79f8d8d21fe589c5e386bf0d6e143428791eb1c9a2e144f590791bfe2d6496f90d721c239748865541ac8e54bc426884b2a8221128a6d13d2e0d55060b688510dd21db471e936909ee13d427c88472a8e07c421c8149067a054cb73884902aa3a1cb1595411bbe06449688dd0af530adc9394e5d93aa3974423552f8292591c42888492a5e21143b684f51ebe21343c197a910961234429832b0dd219b477483ad1d8637e49af9451229954bebd38ba9137a437c54991052dba56dc56894f11536212c4248ff914b2291486a96c12dca591cb3997631dfa2f9c4298c551dbe309c5d48b6d152630dca978c5510a63b7c6138ba91fbe43f499a91071eda2ecc9fe8e4d286a31347de8f092d02478c21c90daa3c7214c62a8edf184e478cbb4552f977e43fc99a91072c4e3934a1a8c4d1f7a3c24b4090db07e205e421c8e9b056a0adc939562793aa211c4de8845233e43a45e38bb32c4e5cd28f1c3f102f23a6c15a82b724e53db64ea884716da2a4c4de930916ee2d645b05627ac4e48b272ece5d1eda541477a530996da4c24426524d98565d54bca910f1ce2493486d5309ae6a5374984922c9f8b20c44198860af3f541491657a7ac8e2134425884525f25e9c423979f1f8a21440a4884925ca20544238ee9261644f4309978d8c463a7a7e2d7a9109612349ad8853075a0cac7e2810b10a21ba43b68ec32f1a4d7c6fc8ddb23c65144a97579f908a2134b2397a7108e29644de89d324b24a044258f0521be2a4c88296dd15a259ccadb94f12ec62db454d8aa72a262abcbcf8bbf296654dc99990fb295a21440a488491bf254aaa56c84b108a544c42397a915a229644298405209221245228ff9295a30dc5b19735226a214c76f8c2725f231545f3975aaf5310ec42887831f595e9e9ad8fa124e5553e71e954f21cd5e967749432ac9326f486a8aa7152653145b688452dde5cbc8e190d9292e47868f08d5b2c915e8e9ac814910924694806d62b286644eab23d647109e215421c817907ea0aac806564790a2591c422884b2686052442457a1abaa133c28c8546accf132c2a496669be720946f9579fa98a4894868579d95265a8c92494c52386509abcdcc2d2eaa43e2bcccc2d2ea9591e0a48851175626f486f8a93220a5b7456896732b6e53c4bb18efd2c8e213c5b6884d153629644258845109229147fc90d52d8254dc62a8be72f32213c7d0935b24e55e6642389d324b248b45ac973516c62ecc423878309ea212ca8991650cda2efcb3f91351ed230dc7828bc724924be4bc8571b96da26f486a94c52e362ddc5ac8b60ae375cd4a6e94272e565ca496f51099c9a37fc99694fd2f12442c76f910f184a5a0478f9108aa57211c27a884b091a4b948d2930b0cda54ac8fa8ebb099e4814b15913d22bd5d769b7975ca0b7449487c54e1a9c2416cb8d922524895e5e5ac8faea8ab212c4269455108d5e5661b910aac574b94b1550f9986e43e2bc9cfa321a15e3e8d2978eaf234cb4bc45647ac8e075cbc85647ac8e0764bc85647ac8e213c97c884b1ff22eac4de90df15264414b6e8ad12ce656dca7897631dfa213c54d8a592f2621344229791109e212ca8980a32f195e4e5df8f0521f631544278f0517ce214c2028c27175626f476f9049148a4354b6096e5233e30dcbad505bae025382b23c14910915e464539790a9874cb4ae191cf29864482bc8c84510a2214c1d6884f109a212c195935b1f8a042cbc8824b1d1a4fec8d980651f42591c82d579190a60eb4426884b26be37e4bc88847091a19b427a91650f063e04a958d98af23213c7d0978caf1f3c3c6e9578da6b649cab24ca93284e5924916578b9e0a5da2a70caa7155e5004a7096c0adbb437cb6e57899c9a37fc9b794fd221e31348849680a5734ae46ea50ad90aa1bf4856578790aa1bd44139354af0b21544139784a7bb215441393dcaf0b1b9480a57839876510c6279108a09b0a548265765977e3c14bb25781a1b65a0295cc22725715dfe5b0967f226a5d6abb2d0fb2ec95dae887976aaefb19b48d652058f0613d490250f9a21643e2a12c06128494e663bf9398a53b48e4997929caef7) (ReplayFast.packedGroup 6 0x2d64a0c884f1e0a2efc5d58e7321da5d8c77e90fb2c8e205c42887832f3613d45f3935b18aa296461b866d0bce459494b977d2d2242144248a47249251f4bc197652eaa30947d2821926025e34311913d22aa3e5c98291fd1e393bc65f38c55137a437c0a796dd1a92274c422884724b25b3c7eb8e7315a253c48768a592d72213c7828bab2f362efc61b95f3184a3bc45d589bd21be053cb6e8d4913a6211442392592d9e3f5c7398ad129e243b4a7b967d1dfa2dbc4288be7205205244244ef1ae6a4db4b728efd2f065d9487d97551f4a311462387c523a6274c422884724b226f4b678a592d725cd4428866d240a528a7dbcb631f6d40a642a85e7215a205caf98c25048a0f0c7f18c552f3630dc42286590afa4694aae90291756213c42a88451d763e3c5ac874928323bc4aa05029a4f23b5c8a9913d231e49c423a9028a9ef2114428979b252e05244244ef1908a311462391d324921f14778531590aa179c41892e52eae187476887cf1d894a5e423866d2d2257f642a85e7215a58aab9aca93108a211c92c89d3137a5384b605301908a211c92c89d3137a2a9c9808b612e6a2ddcaaa94dd2bfa4a5aaa7c8510eda2154374954ea9c72f1c8e994e2a9cb311462391d329c93ede7db9314acff5064b3f977ea8db211c5d5884f177e21148e4946d2f064934bad8fa5249253dc3c190849de311dc77856efa26a2eccbbf96ef24995e6e0a7884aaeb3215441a90aca49b39346ff924caeaf215440b913d1d3d493692693cb2ead5bbe5e394ed239e4cb2899cbbf22655dae67893f8af072efc782919eae1f296c4258845108e4964b8751d1a6564744922501b8b063c2a78fc8551e3e406aa14d49d29da5cac9319428aeab3934bab8dff1dbe3094baa4f7f88460f0c1178ce71efd5e766e28d572f395d5661597552f2a443c61b9782ad0b209cb428ecf1e3f23ec80a5699ad32357c99a8e4d286a442c78f976aaca3152c1459650af233e7cb95949caebb08bc67357579c9a37fca7e975708765d72bcfc5731f2557fe4ea88472bfe5e7a8ebca451092392ca8e91d72b8d51f686f8e6b1a9239bc7eb94f11c965474a3e95c69ceb39bc557578d90aa179cbc6977cae73108c1278ffd02465a1a842d085108d584e11783cb06e5573e99695cf2c254a166228c4706de0e54942560d883201ecb06505b899a18dc983571b87d2103c88d50419abe3932766c84509663b329e5cedf1849584e89196129abf3c149fe56999e0a43f28c0c8470efe460287cd26321f1475e8eb90d8a1a32a4c5228aa721a22124b4c927eae1f26f44e996b92d7d59fe5df8b612cfe392c5bb975b29ba467c8e79402aec3053cbb04e1b90a60cac70d56c1937a491498e8a93137a29147358a9b10925b04b878d5f27955c3e54989bd148a39ac54d8849108a4914b8796c0a10b152c8424e19909a38646ea55b599be56d4820542f90a60eb4a3552c9a5922132922ca93148a39ac54d8849248a398ca00926315265b04a0090f9a3864f2aa73d4b329453a3e7478dd6aa0b2f1c7cf94baaf272a4c4ea8e6115362abc42389bd2f265004a598de7287e5414868550b9526542c71c57939cc22a6c4de8845155e5004a59972f2f255dde8828e72adc35b84726542d875a091410a828304d533ee67d8dd4aec3214caf99646a2675b54bb291332ec147864ea91e1108d59eeb3d942ca5cf3e8497356499ff25b049a18ad09ddb132c7764fafa4fe53e28f0d1e11f5d4c266c99426a23b00c478a4faf952626f442294971f5e5ca46f2937b22393ede5ac8fb69d83509cb7656958bea5a527d7ca93292e5cb47cf9403287e3ebabc4d43f2801364e52c8d931095368e6d18dd69f5f4c747d756b9937a5ae4422504990a6101482457a39e0a5e8c42756c39526473ca4097a32d85589e7f19558aa835474bb251e1952626f486a94c523c22112bd1d72f26f64ac2b23d64710aa10e4b23885502f259ac77c82b724e55c761d6935ea8fb5cb4b94947c9b433684b8e4e799bee42eaa97cb6d109a53c4a0c96e52a3a5004b979266ac8f591c42688452b7654ba71cd55f1c7239e26c9c849148a3fe46c957a7ae6a2ecaa97c1492a5e591c426884b108a21248d297a5108e5e9c5d489bd21be2a4c88296dd2b6e2b44a788a9b14b2291486a884b10923fe4b6096e52ce65d8c77e8845109a591ca9788512f462efc87f881525ca1ba43b691a5257a550462a8be708762db44ea96271c9a37fcbc484b51e1e3b046dd8b5923d62d845bb930917662f1cb2486190c3e37e47185649ac924484ae18c372eee53f4b97937b29ce43e2bc4d5412f121fec0bc8a5915262db4b238ad12f4e2ea4422884b109a54bc42888492f462efc52289bd21be4414b6e95b729e22a6c86a8ff92d825b94b1396732ec63bf487f8be71c9a37fc4ea881525ca1ba43b691a5257a315421d94331ba6377c344908f22be30dc6c68f3f046247aca178aa72e362ecc5e38b592c925ddc890972f26f6570c958905aaf4b214437497a52a7d416ea7e905aaeef2a9c61b8bbf152626f442296492242570ca7e90f9224a5ddc5e997392a0a39d2bc4ca5915262db4b238ad12f4e2ea4422884b109a54bc42888492f462efc52289bd21be4414b6e95b729e22a6c86a8ff92d825b94b1396732ec63bf487f8be71c9a37fc4ea954118aa))) (q (q (ReplayFast.packedGroup 6 0x214c4228e350d661ac4b428854af375e6cb8795f310995c3e427979b2c9221544228e351e8e0eb41959271078a212cbd09512af37211442a9649104e214437a88531e3e17d42fb979b109a2b444278bab184a5c3cbc48fe518aa3f8c5b789bd21be577c549910517ce0524aa996f9239659cca7890f71dfa21347f18b6f2c92215437a95df15262a9c61b89bd16b25064a8e94e72066364aa73d4e717665db4b4c8c45188e448c3e2954529f15e2642288552c92209c42886f51e3e17d42fb979b109a3f8c5b789bd21be577c549910517ce30dc42389d324b213d43bf866d1bfa2d64b47937d23023da4b7c91cb2ce63f247a3924929e243dc62a94191dfa0f0ca8e976d25d22ecc14482832f12528ab87c84510aa592441388510dea214c78f85f50bee5e6c4de90df2bbe2a4c8828c25154e2eac4278ad11096296c91796f9239653c4819884510aa5924bcd8b6f109a3f8c4de90df220a212c52d922f2ce643dc77e83cb17ce214461b88472e1e13d4a598b5926fa5b94a518f4717663154bb6969922465584a14579b90a250cc71a56b99ada4e9c6eb55df90aa209c2f38f1eaca31204b284f858b9217347c25705988a311c8e997049bfb37f4b6e5649914e59244de90df2bbe214c0a796dd1a9239cc52c96b910aa5e6c91988510dd25d8440d88450eda12fc6dd940b06560eb476f8c27290e2134add8ad116da2f9c62a8ba9177e30dc7fc904707060e149d38fa327aa459476189d52d9e3f5ca7890ed2ec63bf487d975b233e5b94ae381491489459693396b910aa1ba440d88450eda12fc6dd8fa32f363fe44de90df029e5b746a48e7314b23b7c62a8ba9186e05249af8df9148a35b486a8b591bae531c73491651fae43dc4ea94f11dfa571cb3f564982922122aefc8552f365ae49198851108a521c3b686e902924944aef5487914e57cc6128853048a0f0ca43831b045e5ae4422979b246621443b688550dd22f9c62a8ba9186e26f486f814910922914aa99251268635245498ad1153656dcb3994f12c925e6c42a95f310a609140a48849234a5ae440a83c3108a48cc428876d0dd2053c6fc8155257a56341a1934b1bb658aca19868922be3cfc6c6908f23d61b049e4904ea57b21544298849234a1ba440a876d25ca4af4b7787950d121ac46c692f7211e1b0c6b656ef90924b9442a88150eda1ba4b158ecf2f1e12d4a9493911b7647ac70e857b0f46375c74f84850c2e187484e5649a066339cb3e8a591dfa4354b248bbf16de5b9487f953716b2528c5b096eea4a320544248845097e179c32c857d1c7618d4a3a8df91f25521ea439251114e26f486f948715264414bcd88472d72215442886e90292554cadb9777108a49644e98a451cde21247fc91012a1643b43b684f51ebe3b0cbb0923317522efc33691a526865e94568967d248a5b9477e90ff2efd49460a79646a90f211442392332d725e6c42a948710a60eb4af9884d091a21440a786e90eda13d43c18ec324a205246fc935f22fe212423a881b097e179c3368f81213e49ac8df85a71c75521eb5c88472f36521c4285451a86654fa919d7a12465521ea438149109148ce428923310a6211cb5c979b108a2154374876d1d860cac1d68ee90cda57cc938884d078e0f1424691651bf251449f2523390a25ae442381491092211442a979b234a48cc4de90df264a2a4c882979b2d72211c0a495532b6e211492c89d3148a39bc4248ff92202542cbbb90ed10aa4d0c568924526da46943368ee909ea1db47af86e91d8631547828bbf186e08bc1e195f3184a2f9cbd28b6f2a6e589c87d977f0876551c95a8475090e2d64a51965116c249248995233af4a2132bbfcb6f2a6e2f9caf98c2515a25e6c7fc8c55108a211c92c89d3186e26f4bbf8ef32466432c0a78a58aeff2dbca9b8be71ed249245ac94a32efd48ce1e1822f2f3630dc42295b319ce564c811943f284e2d8c91991352eb6492423b9650a64b5e6cb5c88470292212442894878afa21542f388451c7618d48d286591dd212fc3b684f5290e4c9423a854f1ece588489e9635106220cc9a991a11b821f2492955df829e591a7d5c48d1f555ae6b5c884f2f434d6c7d09272abfb205c2f386592bfa15f425991850dfe17fc3058f1e9f5721443c184f50cda46949728ebb1f565e8471e56b9ad722154aef8847108a17ccb6f56b9908a211c92c89d3109e3c145d5979b177e30dc4de90df15a2053c52c96dd2d9e35247eb8e7329e243b4b5c8853184e3b7c778884d16da5d8c77e90fb10a22f9c99a8b59220e506462a910f2d02436c7de8c4d286a39348cf91652092475a778d6b92be6214ab5cc9bd21be053cb6e8d4913a6211442392592d9e3f5c7398ad129e243b452c96b9109e3c145d5979b177e30dc62a8be71de210ecb9a885510a23bc447c8845108e13d40a7979b0cda3b5c98a88550bce205c778843b108a211c42884f517ce31544de90df029e5b746a489d324b25b3c7eb8e7315a253c48768a59109e3c145d5979b177e30dcaf98149184a21245228ff90cb215f45ac95c72aba49ec5b08efd21f651b298ac84d091a5df4a27854d0a9e4c540a48848ae6b5cd49b696e502923bf4bc18849148a43ec9268ff924fe3edc7d24ef195a226f486f814f2dba35244e98845108e4964b678fd729e23bc45b68855109a) (ReplayFast.packedGroup 6 0x591cbb0885109ea1db40a488491ebe211442784bf103613d43b68dbb1d1d591e92288452b06211c427979b2d5e205419e843910a213d43b68ec3029e212c3369647029221248d292011ebe5e94af981551bf2054c9e093832731591e922884f029e212c42296af10a21db4b23814924a14f06bcd8439067a212490083c3102a5abcac18845083208bc85a8e8728ea3bcc9b08f690ff657c490f93c0a733211c33684f527324604af8c84923d657c46eb576fa326375c2c086309cdf39bc4274e8f908a19648ea8e8eae9f36d4ba7976ea48b5e6c20c9245067a05e4777966b056e49ca75cd70d1c71406e991901aa97f52fc4274e6f8d161cfc90352d3a45a5bb2922c4392f355a8654996a1248942c615a90b09f6b49f49168b631f6956d666b8cdb2b69594623b9650a45f437c91796dcad63428c8ee96b0aaef313cabb50dd989a4372ba7cc4d2e9d36d66269576a1ff30b461d51c996c64722ba8cc552ea1443e62a910ea18731548615559aab243faa34d46921fd3bf677e90fea1f7556487d4fd7a8d243ea87ed46921f9531ea638fd6a8df51bc6da54e1a8de2ed2a6ed4dd176957deafb8844ad735ae442556a1ad425382691c20d1a454746b5091d0aef75dec4285205a40a211aa16d42d25a5350e21a8d42aa7f54fc428577daefa211a9ccd399108d5afeb5f947ea1df43bc42389d5242a39ba8c2c5ed2309450e6669142ad4337f4b504f49a9e259ccbb15583af364be4ac14d4383ea350a970c4f925c1560eac1884d045e0c6cbcd84191e920cf49758fe507860914ab993b71c6e00dc75c93ab04ae34247578e87295d51866238dc50f3636327a4c4392f35524e6e88d231d5d51d69da94a4ab07560ca3a979b029221240a7884b108a214497281792b060cf4427930f2d8a524cb23957302aa3d24684900d28c13d26ac18851109e5e6c0bc96c5108a1db40a48849029e212ca65824524e6377cb3582b523fe58ac25a8f48a8eb214cbcd83f102f23a6c15a82b724e5524e422884f0eda212425f86590afa4beca4985ff0c6a51d423b92691d9a463aac1c4392f353cbe3628f2ea037406c6e9560d80f658343989582a5f7213c41086e725f55776a6595dd24e538ae32c876d1c55522634492a0ae17375c3dc970aac9349f48ec579b90a22154bcd8845029e0524425934310915e6ebcd9649029e591ab24c8450292212432c964910aa214437a9489097e1db440d95130bce4f748ea92f3029e212cbd092091d26369c6b8950d2f3f463cbcf510182aa054c9ad93fb236a4b449395489aa265e8442751d58bce18d48ea5513908a5924bcd884d029e544c4254e2b909e12fc71594891d255e6ebcd910110a15e6eaf98852a203440442a96491fbe3f8cbcd8ad1137a437c422883110663154af98245078630940a48849148a490c7358a931a922a6cb3995b729e249647fc8be71f6227540a78a5921aa4cac9b6900d16de54dcaac94a31f62563442354a397522b444de8e6b15262a6c86a932b21be3524adb94f12dca43f4bcd843b2c9230dc42294a317664ff4bb491092dc64ca48918f231f5d40368d2935920193ec65f388552f3610ec1228149109249647fc91a515a226f486f8a451cd63524b2483c324862a4cadb94f12ce62a6c42291012be6309462a883310621db47ef8fe3186e13543bf84f50cda3d7c7d897a516de59f45ac94192ab2380c0a78a5921aa4caca51958d21e22ea45d997692e4a4e249244e038cda13d43bf84d5234a4d6440a86e5104e580c7019399201615342438dd3227a1a246d492b32c961c9a92cc14f1095440688095f310a5440642791012b1b3e849ad9272a487212442a86f5104e10ec422857d2bc2490c1a1958ca20326f486f88552f3610ec4288149148a39ac6a48e732be6309462a883310622f9c5d5884f15a2592461b8845108e274c880925909aa13d4b508fd729e243b46b595132d1e580cb3e84872e4a3bf492196c12dca5e2ca518bb29ad7053c425524390aa209c2f392f32ead578642a85e72bc156366fc958d24954cc62438e02af375924bcd9331109a21149cf954f2ec14cc6bcd88552be6214c40a83c3048a59244229331108e21443b686e52f0a49e4aa793590bea0d0c3ca95472a1a49c49218d671ad63a041da83b710924c34a4d8e7f154e1834308822f20665db484a85cb258d39feb2488512f3621143b695f310a6215440a86e524f21e54bc285f52a1a4d64aa392431ace35ac73f824507860d0c93883b5076e212481293312a9e4c3474b8ff91fc62dbc56889bd21be577c549977716b239a487b9105148a39acadb94f1283255646128c5517ce3f7c61b979329462d84b6a975f176a4784af996492f362114429954f048a4cc49d28846a3c329648f04e97909221146228c471d2e1f1432b9082a73f215440d85e72f095a16358913aaf37213cbd0884510aa5924bcd95f3109a0cac1d68e351e8e49c41e2951310955e6ebcd884f2d0a4e7cbb6c84d07860914117842326b63e847b8968702463dba9cfcbab2d0a2dbc4268fe315a22114b24884716b226f486f89d324b237f46a48e731cd243dc77e8851109e4e7c612885317ce30dc62a976d2c92215442988510dea577abb6ca932b6e53c4a0c951d02924914a518bb32eda311462391d30f8a3d9c26a9602ad0b592442a88510dea)) (q (ReplayFast.packedGroup 6 0x442cabb90c32d02449c7f554e7908e3ddca735699986e4042a73d4e702922122a73d6110bce2134428884f0dd2206c0a7884b29ce5a642be8e752412553c97d86590eda12fcb1591d51c761a2c41888331f223d148c291bf0292121423b86070c06370c8168ec51b8e468273acad129ce053cb5a8a5913aa3b34b5d94f12ec63f845538bbf108e48545d48be7137e39d4a0096e51dfa229c5d48ad114b23b34b5d94f12dca30dc4258ff9154e2efc90a8149148a55545ac932aa8172db44268ba927fe52ec5ac91d8aba353b4ae89460ad33539c0a7884b1ff25844b5a8ad114b2275476696bb29e25d8c7f08aa7177e2db44268851109e1ba45d48be710a6309c76f832b075a30dcb4c89bf281647548238383274e499cacc90331c9a467ca8e8b5928315a6676f8b6d108e48544ea8ba9109e2b4452c8e7528025b94a9b96e1298255540a48a44a9cf211c04d961110a210e419e841903be4f1c0bc8ea3239607d412482b5045a450ca74911b1c7e064c9048e592bae3fa41bd51cba7b649cab6cc849148a5b628b5c84b0b9645aabc4d01923d55cc64f589e9263a5cc2a77d5390eb253baa82c847249213246c190070f0a5c92b98c0fb2e61587604d94ed1b8a12f439781df1faa5722763c8512dba428c4df89d50eda3b1a81ec84b004e0a2401880e3207a3c04b0e50e9977e2ea4427919f21d2541477a52d990a24b94a8692d8ad7b09bcb5e4e2b909e1b8c715570f908e275490a90c89d1f55dc61b91cc9b9b54ecb5d94c71eee3732b08c855087258440bc8854ac233be4b3582b724e542c612490b0acb74a34718536b9096473c9588f3326d6335c2428e312cb638148fc4f2f8d8e3cbab70d6e12e5652f26cbcba91c964764bb3cba9109e467c87497671e654896a9097009d03467c74056699a5e59a2bc8cbbf28323c148ec8fd7184a214c6a497911e4539d64ea90a314b2212ca338e749d033934808c853184e3b7c819576b86864d2c9ef976b2bcd3c4e18d809b0bce053c42594ed1b8a038c01886371e023c4c808934b1dfe3a049834e759cea4894a584e7b9cf6365c8c55183829e212c8c181df2c2154e642387832a715a8e99a919f1c9a40cc7d896a3265a53147474f67908e5a3cb4a9210ade73814b79579395a25e4a841cd611aba3564336976ea0835bb4b8c924520813f361e18fcca3c308bcb5e555d8cb25572bafc3c3045e4eaab6ad2ff23b1385e3368e16af2750040a48e96accb054cb324e69909619b48f956e1a1fa2efca5e90331f3e5b82820d04120654f56a5e8b6d23b1426633690989dc7212c3318ee2a97b2efcb88955920663934bc190e9175252f29d3c385274e4f52bbbc9bf261152d65df8f052969508ea1a9422a1eb05540a990f49d2f428c52c884b109229147fc9521296156067269580a04b467cbb6ce4d20674cd4966572390a221542f397229cff53947d855e990a2026c9b495e9108d5bf69fe96fd21d55da672691cf2ed145a68b49050a61b47e46125723a99e2154374881708764a0c856879727115a3617a968ca837378c73d8e052835577e42a86f52bbd5b5e4e98a452a425b5cb914d49977e56647258d489d033b246cbc4251b2d5e2eb649586ad835bb4a374d6bacda374c8c79484ae47274c42394c52e465afab25d2212369402e42a88272bc14e26908957ca1bb491499a94bb20824b32ba7c24924e5508e6da9422a6df4dbcba74e8fa84e3a3ab61cba92d86213a966d435259a4372791cf05177e5c44bc18e4d1bfe52ec79150f1abe630928c0cb6d2a6e4602777ce4b1dfa4cd4883910f1dde39c2701ce4b1dfa4cd4883910f28863bbe86d8db51dde50d2a3cc76d0dd238f2b94d72d2e5252bca3c4fafa97652bca135581a65a49626a4d3351a9146c68d89267290656026a4d1072f06443c7268d492d013c8e5e3932d1f6210ec92c5781a6de43766da90dd2f015b8e7269109a96a3ec292cd4fd2216443c92c9442aed34cb47d854a39b6a436a995cba92f4e2f1c8758e4d217e39e47d8d4fd2216443c7389259a1b659166da957727964732a34cb6d28324764b729469266a441c8878e7121b636d4a1a96451c99352697990daa487509cb8c4e7997525e9c5e39550a24f31249e59126ad2f5004b4b9700a9e7213418d94cb045e53cc757502b909a00c48155323a64639e46e94d71a97e39bc6eb57a19c9a4bcea1a8db4aa673bcca99554b978e2ea4bd356c3a33e43a4b61954aa1c7382c8715513a45e54ea766d6b12a7559168cf90e917a62f548e78bc70e8a5912adac10f19b6335c7a895b4a08b499cac05701ae1a5c0482294b2a95f5cb47cf943e9a132efc78291811fc643eaac1d19f1abe3f7cac153c1a84e4f02aa8cba92aa13bbe726919f21d25b0c7475489a912213aa45d48b297546065b68fd716b24762928cb6d29823d7a998d331108d55aeab591d8ae335bb4b8c50fda1fa4f5ca3454c3af4e2f1aaa8d5511aba530abd3cb6d2f4d55465d4884f265a5544a61cb6d298621329ccd13d24b9508e86191cd2d0231247f5525d9092214c1d28df92ace4972b82d1cd2aee430cb408feb1892449cb8294229bef37dca9f556f879207ccab753c1a65a3a3eb769719178d3d7e5ac946eaec32d64a70564796b25c62ac1cbab2975491678290fcaf375e6c97c92452b06211c422884f2d5e) (q (ReplayFast.packedGroup 6 0x1b0c3ca9318a04b3ccc9249024aacf38148dd9272ade3053c20c833d1096377cb8b868922be49cc84791eb271a08c484e92b72519387e0a7884b10a258444279787109a4a0c24694cf234a50cc97f9489177e1ba43368f8713a65ad45688a592f4a26fca8996bb29e25d8c61b8b6d1fc22a9c7fc8ba917ce387c0a7884b10a258444279787109a4a0ca6791a528664bfc374866d1f0e37e4b784e1f9bf239a486c8149148a3a5ca008b592dca47646cb8efd297639346ff932b178e3ec4aaa8e1f2659522689d8f66ade342c420c832b075a2134425848d27ca4d7c12581532de23a1c8e34f878f0612348f295391f0e522490852ffac225ad4568814f14b2213c941884b2f0e469442697a5137e544cb5d94f12ec65b7461b8851299e50cc3c185e71fc22a9c7fc86e917ce4bfc6128b592ace053c426928325fe37e473497872c22214442794cf10964694a1987832ef612342be866d1036586c0a7884b0cda2144a6796110bce462c8e587ef1bbe4e22b0dd3e52c360edc9188dbd2915586e19e83c724e209248e555679bf239a40a48a4521aa52c4a009567208b2db48ec8ba92dca21344278bbf28d2365c77e8c45188e39346ff83951f624ac4822548ba46e375a97fd283029e212c4268851109e533cb089787234a50cc3c185e70dd237e473492ff2ace2efa97fcb6d15a23f840a7884b1ff2213c94196112f0e469442697a5137e5b745538a590292291486a94b128022144a67866d091a1e0ca1992ff1bf239a45ac91d91752544cb5d94f12dca5ad4bb18c370afa179c40d8be71dfa365c7268dff1f625cc48b591e91b323ccc25e918b0c6e4cb42ff882510462f1c32d948aae63077c1d6935f04960924939936300c2032472c52ffa162472aab3c4d5104e416c89d923723455e1e42995f3029e2964b088ad1109e206c941884b1ff22a9c7f085e7184e214c336884d091a30dc76f8149148a39b4b3a953b2d7653c4b5a97632f0e21443c186e92ace274c74b940125fe2db4568814f14b205245228e6d2cea54ecb5d94f11fc22a9cb08884f10364a0c4258ff90bce309c42983ad0cda21342468c371dbe0cacb5a97632f0e559c4e98e97280254dc5d496e510a21e0c3748be71bf239a476689bf2e625e9ca6090fd266a441cb0d884d1cd2214c76f8c37184e2f9c5df8bc72ece2d64aa89422a5ff37e4734961b10a63b7c6138be716b24faab0dcf6709aa209c82d86950d62468c6b7961aae63274c52297312aa95e1e428884d0f06213c5f3843b08725e1c7d689bf16b2435497f93eaaacf5844b5a8ad1029e29640a48a451cda59d4a9d96bb29e25d8c941884b0cda21342468c3710a21e0c429884f299e179c7f08aa71ff21ba440d956710a642c48e555679bf239a48ae8ecd137e4354a5894012ace5a5426a88272ab6416c9ee97852866468c3198639106220cc91b8da71f85559ea9d96bb29e2214c76f8c2717ce2d649f54ecd875a2144374884b0eda5e94936cec326be51c29f5cb6d28322ea442796e523b25b82941d283108e3ddc9f5528382922122b1ec84f10363714a7684bd0e5e581c01382891faa58f29f5d3eb029e212c7fc884f25063f7c93682451fc629644ea8ecd108e026c90a961110a21ba440d8ba915a25ad45f38aa72d763f842f3882729e256bcab392832c22209c0a7884b0bce416c428884f0dd2206cad793eb24da0914af991971bf20edc2be8245108e026c427814f10960c6cb4590b5045e40648f590951ac63a8aab3d5e1029230dc1a18a451d2e57cc1e18df92ace50046128e2b26da26fcaaa91c92a3a45e40ef93a316b25c649fe95d12ed9508e7269422a7d749b4af98852a5074a0c568884724da4faca738f772ed14a0e0a48848aed3053c4258ff91fc629644ea8ecd108e4854b088851109e1ba440d96b517ce2a9cb5d8fe10bce53c461b95f3029230945228e9728024db4bb4843b25062d648ef8e3b108e055404d961110a2311c789879b24124e8a71dd4bd2dda4764aaa8b6f2a9e26fabb4d6112d6a053c52c89d51d9a5aeca788fe1154e213c42885e702923a5ca00936d148a15f44258ff9108e48545ac91df2ed25bb4aaa89bf2412196471d868b232637e47c95769abe630945f38bbf17523f8ca8e8efd266a30dc4238155109e5844a5d96e1178e3c4c8759768a9cf49b4af98852a7d749b4423814f0292212493ad68b08720c6c0aa824501360f0c8cb822f067a532c20c81531bf249cca7992751d0e4fac81e8077276e3752936d26d108e3ddca735799a2424494bcc54e7829e212c7fc884f29ce3f7c5b6884d14b22754766884701364854b0888510dd2206c5d48ad12d6a2f9c55396bb1fc2179c41394f120b656bcbb18149148a3a5ca0096e522f23a4c42794e71fbe5844b5a8ad1029e29644ea8ecd2d7653c4bb18ba91fc22a9c42385e710a21ba441381491d2e5004b729179148a212c82d8ff916da213404d921517ce05e40aa81532306436473a900d137e4e8c61b95552c3a5e9c9fe8e4d1bfe441c5ac949722464cb4a7e8db521865a047f591cb189242c4bb84e93a7ba3a4c4df93a32aaa4ffcbd393fd1c9a37fc61b8fb1265a448c5ac94969d27213c374881b24121964972876d097e4d648ea8da71d265e7c6e94e7582f2179c42786e91036209cad7885307e25baabccd79921fe) (ReplayFast.packedGroup 6 0x4a0c0a7884b2f0e37cc425848d23d619b484f51e1af0e053c425928325fe19b47188e050846488a80cd01923c136fe0a7884b2c223abc8d2978725fe054c71b833f1e9e05549a58ddb2c223abcaf9884f0686053c4258df92182214494187830dd2206c6df87d10f9e5c5cb2a884b1bf2213c374881b1ac607c4a7781cf26323674345915f0f7e370478892a124223a548628e129b7f053c425961110a2213c94192ff1d5e57cc1a19787067e054c7a78df90afa43043c1848d103636fc7549654a18b157ca274d9d909647ac6eb8d9d1c615c5e95997171c7e48446e99241218a4862754d4ef23d64e2a6dfc68b1b7e4acc6db86d29d5f4bfcaf98852a1834a0c97f82452be60cf48cb815502a648046fc90c0ad07214c2be92011b7a0f0c1228df902a60524b08814f109647ac92e95f92d0648847a750c190a615f44288783029e212c2469611109e206cab990b51c0a40648608eaf0d7650ccafc943d23d53abe429857d048a584442886e92ef63e2473392311c7e48447579241271a49849e752ff914e4bfaa77c783091a213c374881b1ac607c4a778f870f2e3aa2822d1d32089544e7a79362a5ff2144941884d0f06053c425848d16da5e1c7fc9611109e1ba45d48ad12d6a2f9c52c85e7299e30dc97f91a52f4a50cc4df96dd2a2637ccba2814f10a24a0cbc3884b109a1234b0885e7109e533c97f91a5286647b43368df9289239a41d697a5137e3f845b68ff917522b44b5a8be714b2436476693e521ee0f1c0a4935f148a092c124815316b23d3c86c832b186e21343c18b6d0dd22b4479991a322f22efc8cf8e4d1bfe3ec49968bc729764764a008f7726c6274c0d690c71d7e0e0ca7f5745984a2d646fc8e6921b243dcba294491e66468c5df95992c360524a8e8a4528324354a6394f0ae8b053c425866d10a2533c4269611234a50cc2468e690afa1e0c374881b2ef65d146eb96f1246d5d163458dbf2e8a4aca6f9c66d1eee3e1aa24c84b0cda172c91b909d1a9e1884bab52ff909a053c941884b0cda214442796110bce1e0c24697870dd2206c42991ed1bf2457497f84c91eee53bc8d59003289237cc3b597a8a5ff053cb08884f2506214c426885110365e1c425848d0f06179ca67866d1bf247b41d68ad125fe45ac2e5935f213a3d1c30f86210b0648dc74f8dad1db23ddc6b752ff96da5844b5a814f109a39a486c90f7109e214c61b88510f061ba45d48be71e66468c5df959920223934766919eaf53208c8fb4ecd829e213473490d91752547452c9611109e3b344df95132dba212c5b68ff90292291486a94c729e22d64a0c51edaf0e47b485897a8af0f4a0cb08884f17522b44b5a814f2f0e4bfc4538fe3109646942be866d10a2533c2f38ff90dd22f9c52c9509048a212c8d2857d0cda2144a6785e71fc22a9c7fc86e910362f9c52c848d0f065e9461b89bf2be60524b6e9513184a2914b5d8b5921aa53c4a58927b2802392c840884b0cda2144a6791a528661e0c2be85e71036465cbbd83b71bf248c46de8e69271248dc3f79726a10337e4734915d26323ccc8bc961b099212f48c586370bfe209441186550cb64202a84cb6f21ee37e49d88149148a57cc7368c252cea2d64a9d96bb29e25064a8e95092a765aeca789419186e179c7f08aa7235e47548e989bf2dc24354b6a5509aa1257cc61283c3186e09148d2866d299e179c3748fc90902121c799913d1ba65d5c8bc900b2e2e2efc11792e9204a0a24a0d5509aa12172c88a909d22a615f4a6785e71a9e1e54b8b90ad24625d5c6e5883110661d4c3ad8db0a2a748446e996710f921f2c900834322a6578441987531b61445642591a50afa19b4a6785e70dd2356c8b592371a9e1e543449717215a493c805908f1b9620cc72491152c0154266128c370afa179c40d8f3327ba45e426484bd231618dc2ff8827104a195432d8bbf233e393481993292e4a542297fd7872506213c42692ff08725c8a97fd6112d6a2b440a78a59109e4a0c4259787234a2134bd289bf2a265aeca7897630cda30dc42894cf28661e0c7f08aa70dd22f9c97f809b013e4da4050953d2bd23af44e98f8726964a2c41888330ed25c945ac9489029e212c336884d091a027c42894cf2c224694a1983ad1bf24f94ba7935ea9133094a448851106620c4425866d109a12348d294330bce10643f78df922ba4f948d083c72ace18b2a44d3eb2802052474b52ffac225ad4568814f14b2213c941884b2f0e469442697a5137e544cb5d94f12ec6123461b8851299e50cc7f08aa717ce4bfc4e994891c3e30945ac94232f0e2144b08884f2506533c0a7884b1c3e2d64612884d091a4694a1992ff29122efc374866d1f0e274cb5a8ad114b25e944df95132d7653c4bb18c370f062db47f08aa71ff22ea45f381492ef637e4bc98a451cd245749f296e523b2365c86c87d11dfa52ec7268dff178e50d488596f1271248dc41887ef1e66375c6f7932d283e4324b8254239bf239a4822940102923a5a6d8c8230c3a38a42a353dd984a30dc2be85e70dd2206c7998dd722f240945df877f09aa209c9ee8e9106861c9c9008db0a763206ca67857d1bf2091442591a50cda57cc0a49197067a0edc927848723ea55449d885e71cf6375aaa8d0192169586e8128bbf2347135441391a2a63350cc374916b246e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c441991ef22da37e46d991e9277e427c8ae93e523263e148c584c9097a3dcc7684ea790a21e0ca678ea7271250cc6d6916caedf0eb4ba1500b829e0524424900b10a60eb4860884b109a229c9af8df91ada584441385e725060864428877b061a0cac938976f20ea58e49415075a0b641d47e4884710a60cac1d6973f04324d6c93995e719e2074478195d301ca35da83ac84d1ada41d46d196b8aedf584441385e7029e212c42688510ef60c3424684d50cda41d4bb796392315546e7bb8aa6a0170524941900b21ea053c425884d2c2221248d288270bce055442886f5108e461ca8d84fd09fe377c3588ed92861402eb0888510dea21340a488492506053c42591a520161e54a8d935b282558e688b935b24e543d69ad90f4aa37546c42350c1a506092c12490c1108e46cc825d5e724e535de4298d77209659ba860d61110a243044198831087609241258f47109a0524424928315a2053c425848d1bf249cc6ed866d1cd2457476c9639222e5a54aad4ed9909a053c424884b1bf219b4734961124e6214447c830d234a46cc8d0cddb0f061234af390af2b363bfc27a84ff2422400c89e915f273a3a72aadc66d0bce21343c188272ab6462c8d08db91db21a4c34a9237232553aea75916ca1834304b08884d1e8e5544b3688510f0609240a78a5902922914736884b10923fe4b31928315a2179c8d28fab137e4354aef9273222e42b494182490496534a856d0ad27122d64a5855df8bce205c42895df2ef64afaa58d6b5029e212c7fc8a592a76531ca78976317562db461b8fe117ce2a9ca589401280e5e42860c14f2c224a0c0a488492aa2214c8608219184e214442688c31e8e2db452c8a451cda212c7fc96632a762b44b5a8be70bce19b461b832b1dbe460437a939f104e135471a8bab202a3dac84189bf2766499ca7f90d521ee531ca788fa91eee274cae395372dca43745ac91d89f5317f4aad518190a655440a492832182092412588c315a2460488b9158ac73214c124824b2c72445c8c0cf05177e21340a78849186e3f8442988c31e8e2db452c8a451cda212c7fc96632a765844b5a8be710a22a9cb5d94f12ec64604124824b11864bfa8c0c9d31d2e5004a9b918120223934bc196e524a22eac374953f137e555470d8fa9021e46a2860c249049610e4b1c555182922914424928315a2211caa890c1049249cc03196112d6a053c4258ff914b239b4b31953b13aa5484a6394f12ec6211c90a884d17ce2144aef95fd186e2efc4df8f052202571c8c08aa72e654306941824921e95cce5b68e6d2cc654ec4ea9521298e53c44239215137e571ca9b830d2aaa4944a6097831c9a42fc92c94b52ec2077c0368fd104a65ccaaa8d283108e092412588c325ff3e848ac519b878e49c26aec521200156061e38d6ca5074a0c0a48848a507229c94150eb97523bf499a884f29763f7c5e391d321d64ac4ac05283909e4a0c6ae8d571e6658146f1814f10962144b08919b25fe57cc5ac9551048a05245228e6d2cea309461b857d1fc65ad48608b6f21ee5e1c7fc86e910362ea45688be714b2179caae8f771b9a26fc4e994f12b8e5064b7291d922f252ec7ef933527fa58f48845283829e212c42896112506466c97f95f316b2554452c8149148a39b4b3a953b1fc65ad48608b6f21ee3fe44278ba915a22f9ca1e8d611ab61a2c90489bf21aa531ca7894192a3a4f72a1ec8512c224a0c8cd92ff2aa2213cbc38df90786054c374943d076e480480c833f02aa3d3c8da814f109647ac33695e1084a1884117909d03be12040ed8dd7035a53243e38372a87b053c42591eb10a25844941919b25fe57cc4278df9029215f4817857d1096533c33691a5249e121c23991f51bad5546b08884f2f0e4bfc122919b2be6053c0a990c125062144425833d02aa4804aa8943d08360cf41e1857d0cda46949278f7709fe121c6c1968f1de642d49f3822f1d0e5932aa8d2ff233657cc0a7814910a2584442792831bf20cf4900857d1036212ca67866d234a554492791eb1a9e121cb3891f529153f7e5d4951d1fbe213a891cba9109e448c8758e4d217e4e1c7d8519ba5fe57cc4294fdfa1fa52eca5e90331fbe466a884ce4d177e4422757c02d2431430697f978725065844428884f0dd2206c0a7884b091a1e0c8608eaf0afa36fc35d86b10d664ea4af99513076e52aca8983b7109e4bfc7578dbf2be6584442886b30d7615f4941814f10961234bc3881b068644f4a1e8df90846488c7e697892bf152aea558e9f1b7a1d6c3a584251bf20e847549683097a470483d8f771b215a0e0aa814f109637e48f596832bf2592aa89c84f25fe43047578dbf2be6584442886b10d661aec941814f10961234bc386e910364064a55883110661d2c71b81531bf2055419f91e92696376ca199513109e1a2c85c908caa273aa4a895019868638da6dfceaf0afa214494192ff2f0e584442786e9029e212caf98df91b7e0edc1d090191f12399c9188e3f23c2355ca1e96bd084608bc2f593aea3c34bfc7578dbf076e0e840a7884b1bf24064b0895f3109e15f440d8dbd23d64782b5ec783048a48446e992412432498401694652d7a41a280cc3b725fe57ccb088851109e1ba4941857d2f0e206c0a7884b0f2e40646f991e123d616e47bb8f869be7214442796110dd2) (ReplayFast.packedGroup 6 0x3c2c900969b28661aec35e8ddb1dc657e48cc85cd1c7e4f4c74a95b8ad533bacb64964d1e964eac7e48319108e217c3368de9213a173474a8fc72356484495b96a9204d5b3642596cd2bd25404b738d631e5e38c4838876b1dc15b3642583c3045e3bacb2693ab1f925b34423876b0ed219b4770909c99f33d2c9d59277108d5a6e0bc969a9a5305e4b4d884ea94b52942cb814f1095529612281d910a24d84413822f0fde1fd4412882311e210941e19573067a4be49f38e05109e39f40a7884b0cce5294779831b108e38bc2808e0f0c9a42742e68fc6a94b212c117979b05c652946948eff207a54429b0c8512f36077cbcd961100ce209c11787ef0fea109421c83c32ae60cf49b0936919f20f641e98cfd1a0e33847434cf999f242ac77996fb1e760e9489b817919c2054c67f938d2ad24d229b0d79b2c22209c11787ef0fea10940bc912719ff33fca688cf92a324d844274cff85560f4c4278cff19e64d84b7b5127a65e4eec1e990aaa1ff43fcabb9127218536d603681e70806066a922d51d297649146af8db4a88753047f19710adb32964b6c884a9fd75e0c8604db5a66a393488394352ea236d2861d0c31fd5573eae794b49fd73fac73854a3a33e441c726910f286a528c7384db59b6a5d34738ce710876510a916cb5916da47644ea884d175239e491695ff236143068ec8bbf218151a67208e3ca08b2efc4268ba916b24114a34503783da40dabaccce505015dcea608fe3297545ce908977ca5eb4bd49ce5633870658caac0d58124e1546e56894012a363a5a941c3a9077a0e92b08c1492c21349e3c19631906a1404b1896431a4d5846b088851029e212c941884922e6211c32785e9106a5dccbac95f310a6205c8b893e3234a49d428487951d955d66bb9814f10962124b088851250645cc42397591cbf214c85893db24e55d66b0888512eb21ba440d884d2ee60cf494188490c9e053c42585970bd220d42be8667293e4f8c72f87950d621a24a4693df211e47ac6eb82311c625bcc6b65759aee64be44275773ac2221440a7884b250621242f497732be6214cbac93e2aee74a0cb088851106a5dcc374814f14b22914736884b10923fe4b31953b22e62754a9094c7108e193c61b85e92d6a2f9c42695bb137e43bcb899763273e3f849cf8bbf2c225ad40a78a59148a39b442588491ff2598ca9d8851250645cc4ea9521298e5dcc42695bb137e43bcb89976316da20d4374934f0b2e2f9cbab88530cce527c3108e310b963cccb4c961110a24a0c0a7884b10a645cc8058846ad332ea4acc96991c9a467cada92672a3a2d64a0c4fe1954e3f848b8970f0a12141c73b954710a6309c76f900b16b24faababc851029e212c9419611109217a4bac93e2a73f584442892832ee620d49cf57739092584494185e910a2053c425940710a65d649f1c64f0bd220d49f19170a3ef47dcbb950c19b2e35648745283a506052442490c12eae3954977975721824a0c88b93bca5df58442f382ab087209141868851029e212cab990b52be6465c977833d02aa08bc20c8d1310a6054c1d490f5277a3854b468e47108e018cb8d812b276219b476d8d311cf64adc1cd56718b9659c491b53bd82aa054c9de92729cab2144b08814910924a0cbab8e5508724304122830d029e212caf983c3232e4bbc19e815510a6054c1db83b3075237e49398e15102e3a0c7a78063199e5c6c2f391a5104e445c82d8fbb2dfe585c32c95890f2a4972b7fc0e701ca030494496ff1c193eee41388472d163eeababd2832b1a5d5a8d0c09b23415d5e0a490c125062b44bab963925055d5e7f0814f13a62a9c74b9401109621247fc8a59148a39b4b31953b2a42531ca7888472c2257cc42991a50bce205c6128c371fc60c34b5a885116b249ec0a9975706860cfc74f8425104e2094411822f02aa0e8493993fb2d1a399c3e487cb283e4abc7828e6d2cc654eca9094c729e2477c5f394bd1a924764b768bab16de5554bd289be9ccf5844b5a8b5924f6053c4258853234a15f41228fe3061a399ca678e3f24c253b2babc8a7048a0f0c6fc95f310a621249008153029e212c7fc8a59148a39b4b31953b13a65484a6394f11fc22a9c74b940123be5844b5a927b108e19b42f3857d102e30dc7f1830d17ce21449ad8e7b1e9e49cc6ed80632eae40bc32c924b273140be423866d10a621248d28c2503be57dc674902f2d7647aca5e8dbd23b21e5489e8b6f2422565490c52af988a311ca768395255d33d667a82e506324952a67c853102e179c4288e9f104e3c148ef8c2517ce52f46a491d917562dbc37494cf249e4c843c192c109fe413ababc8470bce209c3bf975709fe4cc28d0c1df2b915aee42494ed293a01a42e5902f03be57da860d0c1013e4a0c9ad9272a183430497c9282a1834a0c9ad90c1108e412c0aa91b2a0170eb49ad815525fd4306860814f029221247f0900b25064d6c52c8a451cda212c7fc96632a762b44b5d963925055aee55396bb29e249cc8d094012e2a3a5a8d0cb6d10a258444298849029e212c9ad92731bb62d648d2884d286637e473496b52ec630dc336830d17ce5e445d586e902ee4682860c84d029e0524424884b0cda21443c1848d2c22179c86083ad065649c41e38ec50b063a9c941976f26b6445c0a98dd09d4f501ca678ea72866)) (q (ReplayFast.packedGroup 6 0x1e5c3ca92c31c7a1da43b5814f1096527c33385972d663b8476887cf0f9245746b6848b26465c2abd1c8510dd2209441188f12f4620d40a7884b0cce165c86f848d0f0614048ae96b31f8d437ebd188272b76053c4258ff914b25e6cb088a93137e437c8828e73137e053cb6e4e73ab6e39cc5f38f0b186e211c4ea9467242a5c3487c90ed2ec64fac4258ff914b25844549927d02922912bd1c14f109629647fc97a32cc639b40a48a44af475e6cb088a9310a2053c52c8e0b10963fe45688be71e1630dc41395b729e23d249f597012f462a9c7bb89d31c365482bd1cad12c222a4c52c8e0b2b6e53c442995f31e924fac425918d280252cc55e972f26f6182cbd1930b108e274c4df94ff28fd386e0a48a44a7d7214caf98b6d16b250641d6832b1dbe309c9f591d926b6086470d9743080a52f4ad1810b22b246cc9fd94031e9e4672808c8510dd22f9cbcd961115263c2c61b88271ef21f8c40a937310a6309c76f901126d62b446719609075a053c52c8e0b16b23b1c3b68711137e5b74adb94f11e924facbd1970113a64a044f589e9263a03ec7564ec7af36584454988510dd24dac40a814f14b2382c4258853075a1f8c9b98f792c12338c5688be71e1630dc4138e3d1d8e56dc7a497a3108e429c27e8f470d6250cc938918f078e51c2bd1cb5915a258445498f77154e4bfc8c697a29d8f214476390a32dba1d544ea8fad137d4bfe42983ad26b65d0c97f57a3a9e2214c76f8c27177e2ea49f5952f28023bf4bd18e8099c72054af98852a6d7205442995f32f36214437487e326e620547bc81df26d62ea4671806d1c7a214cb0483ad238a54b4756536bab7626fc86f979b03b2205442988510dd21f8c9b98f792c22077c5499609075a053c4258ff914b259d49b5951127465354756970d004e349ca3354d5af36584454995bb137e437c88288510dd23de43f19373102a214c0a796752b6e212c52c936b0b2e199c1d6960903b2077ca6a955f28ce5ab43c180272c615356add814f10963fe4bcd9611152626fc86f9105245e56dc71c936aa0233fe40a7884aa1f32a4caaf90f91c714daebcd9611152656ec4df90df220a48bcadb8e7321da5d8c40a885310a21ba43f193731ef258245b6882710262f9c7858bbf186e2094425949f0cce165c9b592672b324044726919f2a3a2d64a0c4eb99526477488290a32b6e29644258849148a3fe4a908eb8aa23274c8ee91051096428cadb94f115a25444311860b154e2af4a6a52c5a45244f29b9cf0b06860cac9b956ad8656109455e9263296e50fc3048f51090a089cb56837aacb7596c96254a39dea5274a514ceb845e0f0c6758cef247147de3e791f69c073094701503b90920ed4015903aacb7089c79683812cb54b1619591f9258a47c27bed1df1752213c5df91d92e22556486094bb1c9a2f1c8918dff1f62525c9968bd317aa52047be8a6f2e6d3c2e6fc8f0b109a4d84428814f1096208c412979b104e1fd43f78439232205e40ef8e5b2c222a4c52c8e0b0292291473688491ff2598cadb92f91752213c7a3833d25062d64a8786b10d6623d45f38b6d0fce2efc61b88f1084a47cc7ec8e050b061884304861d1ba62a9c55e93911bb65a448c6955f137e48549d190f31b2639dcb728d971dfa39346ff94f51bb64be4427833d10a217342e48e951f8e35ec93982b5045a348cb2e54f5a9ea43349619323226e402442588510cda123471885830c3a5a6c9c45009a7fe275493e8ba9109e2db431086090c3a2a9c55e9009219e1c14a4b8e7917aa5e62a7ad79b03be05e49e3833d08725b9c93981ed03ea0ad4116965d237653a48548e3f2bae53d4bac4fd99e1621349b08851029e212c41188252f361fd43f7919102f2077c72d814910924be442788f51c6217342e48e951f8e3f648668501234a397c4234fd9904a1fd44288f0b109a4d8421c81491092053c42585cd104623d43f792f9109e17247e38e952f3646440bc81df1cb61ac435987e70fe623c40aa81531d0e3f6442991a51ba65a446bf8d7b248e46fc7644e5b9ac6199cb73569bae96421a8c8c84b10a21ac49b48e3d25f2052404d884f1092211cbbe87690ed619b430e84cf1dc246429b0d79b1e1621343f787f30fea2094411842510a24d84b4d8e5b214e1e0c81a817903be4da488d8439067a5b9c97c925b238e358c427884b10a637e48f995010ed646942468ee1242242748ae8ddf22be18748e591f72005446e0a48848ad375a6cbcd884727b649ccbcd9611108e053c425833d08724d842128179238e214c8d28f0b109a214441392f9109e446c04d81df278e1fbc3f387f51bbe08b4b2e824925b242a48938e3f2506545c3f987e72566212c42991a51e1621343f7979b11e21094333859725864f348b895c92ac64f3cb2d55179d4607b40fa94f52a2e5d62b4dc14910915d66a068e58a6c30adc15a92729e1709147859361109133be6779758a6c310e49e14f0b9e160adc15a92729e17209cab98e050fe637e4478843910a205e4212833d238e214c785920122360fb485a8d1329d20f0c3f387ef26c25a6c694822f0fea209441182451cfa053c941884b2d5210944138823104a5e6c3fa87ef10a205e40ef94a51bf21fcc3f38d29216a55cc7028d13048a4d8473e8439029e5b34425815302aa23c419e91c710a6) (ReplayFast.packedGroup 6 0x58445498a591c165b74adb94f12ce64db4835843b2f46212c8d28ff920222f9c7858827177e30dc1868ba91bc2311462393cb23a61f141c983952352550c93392b12b324cd49538fb52dca52ecbb396e29bc35e6c1868ba92d662b44b088a9314b2382cb6e95b729e259cc9b6906b08762f9c7858827177e30dc6f081491b263bd452c979b2c2241ac21d96b32356052452290d51eee48541868ba915a22a4c70596dd2b6e53c4b39936d2f46212c8d2901117ce3c2c4138bbf186e5cac242905713aa43448e4951d2ab22d64aa74ef5a96e3bd4a1395992dca467c7268dff20663ec4612932d2be6530a953c9d513a6123482b554f9752553c7775057af36026c43988510dd2077c47887830cda5e949fb9211248250cc91484cf1bf6579482b53f78136077c6ef868927ee03240aa9362a3575e6c439830d1c8241ac3f5885110625e8c42591a520221ba40ef8825108e1e0c336848d2f4a46acb4894331d7a413c908868922be4a9c9fb8f852e161574801861d1bf238c2b85cdd71bf239a26f0d79b061a390483587eb2f46212c8d2901110a21ba46f0970b19ae5e6c66a8de1061a2ea4b598ad12c222a4c52c8e0b2dba56dca78967326da41ac21d97a3109646948088be710a23c2c4138bbf186e026c0a480e32dca29146c98efd21aa519cbd295ff223a2d649955467af360c345d48827177e3bf443986e92c22077c7858c3727ee1a2c5ac92df1dde509caa7570b908e1e0c336848d23565a44a19904f2422457c6eb8df91cd1447673e824506364472aa7cc252be64caa835d79b2c222a4c52c8e0b2f46212c8d28ff92d662b4480888510dd22f9c0ef8f0b104e2efc61b88f1202641acaa789bf2dba56dcb3994f12e164da4908884728ce3ddc9d19701154e4db47eb80272b92038c720830d27ee2ea4a3087a516b2380a7ebd7a32d662b4452c884b1ff25e6cb088a931c163c2caa789bf2dba56dca7888512e164da48d288f120d648444ea8847242a519cb808f77154e59cc9b6947f274653b47eb97a31e16553c428970b26d25e6cb08884b234a23c48359211108e4e8ca7689bf13aa2a4c90a96b31eee2a9ca3f8ad114b2382cb6e96732b6e53c47fc94672e024db4374937317ce209c5df8c37084a5caca058dd5287e5734a138b6d23923ed492895592b862d64a4b4fd79e16553c4df8be72f3658445498827177e30dca5b8ef5284e47247da8f5f1fae5b848cf95c3184a3934af98dff2f2e4964522932d1e6a552aae1cbbf2ec22f1cb7e8e4d1bfe4964ae194b52aad502eb958d572f463c2caa789bf1096469442888f120d65c2c90889d52f3658445498847242a5acc7bb8aa728fe2b4452c8e0b2dba59ccadb94f11ff2519cb80936d26d24e8c5f38827177e30dca40940b1096172c55e86090c0a37e4718540ba84e472487d8fb5297a5c44612919f2be639346ff9259265a2f1ca6e940b27265e5a7dacfb502922912b85d7a31e16553c4df96dd11e241ac42886e92022404c42591a51ff22964b598ad12f3658440ef8a9328d25c2c04d8f772b922a9c8c6908b2c2a3b44b8094012966519ca1f8d932c3e59b2768c8512f46212c8d286e91e1623c4835908b2a9e5e6cb85809b28d258440ef95c927465acc7bb8aa715a22a4c52c8e0b137e5b74adb94f11c7a2d643b5876923be37e4b9594ed2d662b44bcd96111526296470596dd2b6e53c4b39927b104a208c4258ee117ce3c2c4138c371ada0f1c3e78ed125e2198c9918e31297a38149865615a27a50cc8c79614a1175e8c785954f2f36212c8d288f120d65c2c04d88510dd251a4b0881df2b924e8ca768a93137e5b74b598f77154e46345688a591c1656dca7896731c7a2d6493d8769104a208c3b58ee126e640448098be7104e30dc21294b7264650048ef908b217644f4951918f0916594c1e387cf2da23b44a5e86632cb63092845d6b315a25e6cb088a9314b2382cbd18f0b2a9e26fcb6e95b729e221443748b5910964694478906b2e16026ca3481df2b9252dc7bb8aa7231a50048ef88271dea4e8cb39927b26e630dc212908b2a925cbc6f2924915a258445498a591c1626fcb6e95b729e259cc42886e916b249eca34906b10962f9c0ef8bbf242a3ddc9d195c9154e4ffc96e8ef51baa4634a0091df21f64c8ca5e9711184a467caf983ad042a4ae47268fcb217a41a46ff92591e8e29140168d6b245955269ff9548a1175e8c92496b315a25e6cb088a9314b2382c785954f137e5b74adb94f12ce621443748e3d16b249ec3b488251046212c3b58ee128d24dcc478906b2022404c5f381df104e30dc2128b851bda3b4497886632116463cb48809b1eee4e8cae48aa71dea4634a0091df2a9216042bd8f2120ba1e7c90f8c251f9a4f52845cb8524925e6cb088a9314b2382c4df96dd2b6e53c4b398b5924f6212c0ef8bbf186e109471891f31c0a188430e8f331bae488c553977d0d162db48c6809b27465724a0c940121f64764a5e9711184a467c3cf8f511c9a4a346ff925904624cb48458bc71e4a52eab85c851108e5df42679388a6475b748c694012dda509c0a48d92aa932efc87d924917ce30dc6eb8de71baa57345b691d9297a5c44612919f075a3d440878e4d1bfe49649968bc728160864aa44ded8f9e1f246f656b3af4621443748f0b104a208c47895ab106a))) (q (q (ReplayFast.packedGroup 6 0x5cf4a5e5171904e30dcbcd8f0b2f461fac3f88cdf084a21341a195cd16b258448b896cb0786091493883b52056378c4248ff9148a2f9caf98c2510a636bc7f18b6f2a1e43dc54991a9244608bc7758f4b27563f240ae90051f7e211c4e98a59099e3ae493e913d231e50648ec8d67246a52f29dcc09b277155aeab594bca05721247fc8a4517ce2134af98c2510a63f8c5b7950f21ee2a4c12291a9078608bc6ea8e7d205655847758f4b256a211c4e98a591f9219b475c90011b0650642908dc5297a26fcb2456cba2e236bcbd1884d084a0d0c66f96cb0f2e57cc4295171a2e25e6cb088a932f4621341228b59068610944138fcd2b9a488c1e18cdf0fe21fac1178b6f1e1630dc47887970f2a5b2c0a481df10a249c44248a4517ce40d483793cd1de63d2c7168ce71cfa096c7e480672ada2b44681809b108e274c0ae8a592be630948754d038fd65e6c9e687f1104e5e8c426822f11e2109468193b90a4e4b8c9628846a2e3214cbd195f3109943ae12d8e7d1cda3fe47f1950f21ee08bc5df8e0b2cc656dca7894192a425c048ec94bd2e22311ca4e90eb072259447508cf520b155b60ec956d22e15b2e42682452b9a2144426921126d2543442393a32d95337e3f887eb06865e8c426822f084a336466f8cdd1e560a0c1e182451fca569c67c8f4b108e214c428913d09fe40d2795d7a3109a21441e197a3109a0a0c6d78f471e56212c6f38cdd19be33641a1822f2f3610941b8837b2b4e3d2c9648e191c0a34ac42988471f923f2c3cb92110cda55c480283b5099e21248c796d29e571fc43f583432f462134117842507963cac72b8f2d1a5e214c3cb87952ef23d1c0ac92e8aef32144697884d079608bc7f28245108e3d2cbbc55c5a20a56dcb2795c52cc5518e427830d04264de4a319310a933374c9089498a777499467491b327763752952d61102ea4a92ba3d1b32e8d5e8ebd1814910915ace073830701755e8e0a797a2a55b0f141a092acab53274c4238a932e025004940972fae5e56a2bd1d7a32d66213c4238fa126b649cabd1c84b2f365acc427806d10a2077c47887830cda1234a03830d10a64694bd1884b1ff22964b318e6d02922912bd1d7a30d661ac4a198ebb242248a4267906b0a8e146c84357a3af365844b598827280e30944298b592a1e213c9ad8a9314b2382c4258ff900da3c145d58be710a2077c7858bbf186e56dcbd193690a0213d456889bf24ca3cd472c94f12366291493d96e721aa5664064970113a63524bc891df2a4651149698f22af475e6c42596b30cda2144427906b2f463bdc290958d289d41aebcd96b3109e4d6c04f9272af475e6cb59884f26b6123433688510f0649948d9959b24e54f460ba93d0ad67053cb598ad12f462144374979b2c222a4c41288231096469483588310fd63bd45538de11d2e378441188252f36214437497a32d66212c8d2906b10621fac77a8aa72c0a10ec7fc8a5915a24044b088a932f4a26fcb6e918d2e02500494092a72f36208c41288510dd25e8c42591a520d620c43f5972f157a1824305860523ee026c7ee8f1708765acc80881df11e21e0c24697a51d8a57243e794b71c52373c2e585470db6484483c802d27ed3a5e4ea81492db23a5ca594de190462094bcd88510dd25e8cb59884b234a41ac41887eb1dea2a9c6f0979b2d66212c7fc8a5915a258440a48155148a4e447da945a9bc337844df81551f694e46bcd96112d662b4452c97a310964694411882510a241ac41896050dd21fac77a9391154e10ec8088a93091a5e9482b89bf23864c229c8c84713a65e944df90d09deb3ddc31086230c36211c8fb8df91cd13ed6bcd906b2f46212c8d297a5108e0524428876d0fd640443748fb51dea5e6cbd1884b234a5e944238fb510a21db480886e911e24e4425a8f0f0c2e18746dd91eb1bf238c277ad4332c561a248af8f3f1b1a47ac29185251bf2424a7dad35b2366412a6f0c823104a5e6cbd1885120d620c4b0287eb2c222a4c52c8e0b10964694b598ad120221ba40ef96dd1bc256dcb3994f126da47247da906b2f46212c8d296b317ce5e6c0ef8f0b104e30dc4ea89d32f4a026c9d195c929da3bd4bcd809b03be57249d1884b091a19b44288783087623c4212832b1ea25cc47628e050c3a4a348fc823122da1d6ca198d51210d3bd66128ef516b25bb27dacfb5157a5cbc931937b0c12182c30291f70136470c24294b725be3364ae4868b1d2a3d6a7dad6b315a25e6cb088a9314b2382cb6e95b729e24724b39936d20d610ec4258ff917ce3c2c4138bbf186e4a047da8f5f21fa553c835843b2f46212c7fc8a592d662f9cbcd961115263c2c4138bbf186e311462393cb23a60e5499a92672562467c7268fb1265a2f1ca6e8ad102925b8aaa7d54f2c222a4cbc18e4d1bfe3ec4a5a97612f2e0524522554f96b2553a74ac76d2475470ebcd8823104a214437497a31096469483588310fd65cbc55e86090c1618148fb809b1fba470c78b901103be23c476287cf1b9e3a547948db920ee212c39b91eb1bf238c283bd077285637e46ba542ba96e4b7cae4868b0a3650aa8fbc84b108e5df48b98783091a1d6c8af8ec523ee400ab02c84b13d627a4b029215108e19b4246941f0aba1f3c2e68ded0dae549c7624ef59ebe5b82b71ca452f2d3786b598ad12f36) (ReplayFast.packedGroup 6 0x4a9401593fb1ba25d1c94d80bb20ca42bc73e8ce505a63ada7fbc85327a208649fd8ff6acaf4514106965710a556860aa8d05104e5e8c426822f084a0c6c7d095a127f201dc1e1934b29f64eaa9c2c155104e39fc42888351a0a5e8c42688f1084a4e143f2926f108e0c6cad093f5063608bcbcd976b2b9949be93795eb1cfe4e9433388510dfa1bfc8b188f11c5e1404bcd86e9270a01b441381d9106a077c66f97a3109a08bc212830d280e3d749bc88532156375483696df10a239fc28086fd0dfe458c9c2866702aa5e6c0ec8cdf2f462134212901b1ad245bcae6934b067e59e2b6fc8492dbe5a9a836c30d10a214048b1806d20da14ac79a95f7255949be4288e7f0a024e9437e86ff22c61ba49c286672f3601b441381d903be341466f97a3109a08bc2128ef30ea249bc1e190211f920334a999007061a501c79a95f710a64ab64249219203557aebcd8e7f274a199c42886fd0dfe458c4788e2f03b23414bd1884d0512009c79b95eb1091568642680312b414e964288e7f2f46341442593a5108e140442683cb2f3601b40aa883519be08bc78588f1084a4ab4b0993fb2bb6418c21297a3109a212c0aa979b00da584c11792ad1cfe076468288510dd25582831d013229e3cec3889062aac34fec42683cb00da4d6c18695612e8e4fca803c8510a0220d4bcd88f10a36147caea9440aa674004a9990069f4f2d647f1950f21ed3fde9308ff6a55346cc9548dd0a9f75734a7d8fccac275e6c0ef95cd2c2605dc9a54e7f829e39faacfd59f051e3e9aaedcef32bb648ac9098ce727f64f8273fce7f1cde05245224e7f82922122737d79b2c222a4c5688d0510a2337cbd18f0b104e10947378e7f10a6439c4278f6f1cc2209c78597a317ce2b4473f8cdf10a239bc42990e7109e5e6cb088a9314b2382c73696752ce656dca78967d17562dbc61b8b592f213dbe426822f13aa274c18d95a1019a4fe273fd5f3109939bebd1884d087644bc4288d052f4621341e1979b2c2239bc0bb8e7f02da2a9c0a98a9315a229647058e6d2cea59ccadb94f12cfa2f9c4138b6f1e1630dc2128c251ede3094bcd96111cde05b4553817708765e8c5498ad114b2382c73696752ce656dca78967d10963fe46828be716de21347858c37104e10947a58d35109a0f0c0a9979b03be08bc18d93ab1ee2588c6738d2f2d0e4d2c6898e472bea3754095806700ee33dc8508fb305ca52e469e90371ec13d2e4e98e612a4254dca628f4b19ae336c9bd94ed284e5b2a7a5c16d154e2b447a5817726b649ca7a5c8470cda3094429885110621f8c3f6843b2f4621341e1979b2c22077c6828be7104e08bc5b78f0b177e30dc412884f17525b9477e93351e963bf46128853152634bc5ac8eef188e474c3e292b12a865a8a7a5cb8320463d2c70796c30632540c72692cd188e5c946e283911f7e019c9b484f524aa39627b7cc451f9a0cfc7b789d31cc25484a9b96cb2e5252f45ac91d89cff10ec1d2833f1a155b2ea6094432dc2213c5d58b59208139be68297a3109a0f0c21d81532f3658445498ad114b2382c73696752ce656dca78967d03be2f9c413822f1e162efc61b84251cde333419f95cd1f9a57d4b658853184a39fc18d93ab1eee026cad08ce72c9a34bc5ac8aa703b60344a4193fb287e27545d4951b2a425b94acc96a29cff209c78597a317ce10ecb65935b1cfd39be68297a3109a0f0cbcd961103be109493980611cde0cac7e6922524e139bebcd843b1a0a5e8c42683c302a649cc0308df91096077c7a78e5b03b605243f187ed15a22f9c4288827045e3c2c21288531cde212cbcd96112f46054c939806102aa3d3c5498ad114b2382c73696752ce656dca78967d27f642bc825919d108e274c7308b592f462dbca9b979b03be396c42683c31a0a2f9c413822f1e1630dc21291d92a0d39be4278e7f06364eacad0807b05163f2406282e523ea3964737876d297e35c48f5926908ee41e2b65d12f109948961a88353032d41e628f90789cff21347f18ba9109e3094429979b2c222a4c52c8e0b1cda59d4b3995b729e259f45b78bbf186e274c73095372dca3bf499a8b5923b24304a5d8fdf1c9a2f1c73f5507984a077c4268fe3061a52f4a768ce719d20a241698e0f2a0d3986730884b14b23fe49124d05af460914426515baa424a04523915b137d584ebcd9611023a584c68b8d1b033d33de67b8d0499bf337c0a7884a99bf5e6cb0897a3109a09145ac8425104e0d0cae683c319be1fc43f5822f1e1630dcb6581df24e20ed481580672aa6209c61b979b1e165e8c3f587f119be109442683432b9a2d64b0896cb0786091493883b5205621245f3822f16de4d045688eeb2f36019c9318cd5048a0f0c93881df04b2096c9dc8245078649c412c979b2c222a4c1da8a451cda441442495f3184a214c0ef8fe316b2543c87b8fcd2b9a30dc42389d32ca23984875949d2b6e2964a788ffb28322a9cab54eeb9dd63d2c9d592b51f923572aa9d5530cda211cac793aaaaa75e6cb088827186e3c2cbd187eb0fe2337c212884d068657345ac96cb0786091493883b52056019c6f18a93148a39b488288491ff22f9c1d995f3184a214c0ef8fe316de543c87b822f2d9246a44df95532b6e45c412c825b2b1e4a4c82c89d32e1234b4731970129e233d4a9b91d91a8a)) (q (ReplayFast.packedGroup 6 0x97c944d28920a5453641a86490a0e14248a64ee19dc251d4bcd81df10a205e419e96af0872106474491c710a65decad68d1b22ea052442483c308325abc852833d1eea573485a8e0508720cf420c81791d12471c4299201048a5e6cad68d1b28ea5dec77396e9278e077c42896af26ae38fc34494a71bd644dc3b492612062214cbcd8e3f2b2e08bc6fc88510f4e0e4c3e187bd1f8a3754a328e011bc6120492d9676a06340c42ba92111c021ff43f78fd324e537ae0bc90a724e61ff43f78fd2a6af10e419e841902f23a248e3885324020914117979b2b5a346ca3a977b1dce5ba497c93c703be2144b5792b31e7a0e4c3e187bd071615d49ab88350ffa1fbc7e281db1bd61da4b2c8d8d1e22189495b830324394d5e122979b03be214485393571c0244dc94e90412422347c0a981551bbe5904ba38ceb1ba945d642696c5091a54fc03093db216e396477f91752006496c67b85570aba37e48d28e691bae52348b94ee1829e212a852c85110621dac8534fc59bf220d44198fc5214a3b846f49641212956b6a3a833d083205e421c8e89238e214cbbd8ee72dd25e6c9e388512d5e026c9b480a1013e413c7008cf72d8a1dac3b48833078608bc1228e3702a64a0ca6f8e3f04ae4acc70795ad067a10640bc84391d12471c429979b013e5b141178245078621449b48e3702a60284a6f82571c1e026cb4755adab7a37a433296411b0656b495b90b4ab7b56f43de90b49d130ad415b9272ab934e84ae44cf782922122833c84d048a5d7420c822f078658440ef8179067a419cae683d319ee48f2a3ac8510efe3bcc3c1884d048a0f0c1178419067a05540a98e8728e9451e0ef83a502a649cc12d8f4f228d453eb7381531e9d4b3e66d8cd710a6083ca17501387664ddaaf7d5ef10953e56427872b1f293b5676a8854a5574da4a8692112556211a756c38126064a72b04d36909ea4992955c0e3255549f6424884b1ff22964522965f15a2140427d884713aa26fc90a927cacbf21244258ff9148a39b4b3a8a591cc25c044ea965f21a9453640a914ca0cf213485a95732eba10641179066ab93214cae496091d595d7642683c32eb95e3e05d855120a94e3e66a8cdb19ba4e3a7dcc1df06ba0d7c10791b31f7237426fec84713aa48546fe54d1857649826abcdd929d1487e1229260a1d35e0c8745383909e20549c151bd9ef246f2729c1791ca621527ced13d1f393b6e0a7884b1ff205244244e5382f63c2c78f4d358f064844700504d85f2085482653b78dea2152756c3ad1d594c3e785930ea67317cc7859014a61f3b3c80a5641862a5902a74cf4f27f65d1a7a6d2f902f2054c0aa8e871e9a53a498796c5233238fc93982291bbe053c4258ffd02922124bcd81df2c225a2c20c83c31df24ce49389573216a4edc7238d2b1a6a04ac7298edb1c8a0e6c12e921f1aae4adc03394d1033d487e428921f28ca5e3c80991a1108d5b16bcd817908724be4427833d261e2144b628419259e453c744814f1096077c04d884d219a20d4add97a3234a17cc4078795258651a49d095c91c7a0f1c0a9815524e63a34743822d2bda589271ec84d259e4be442790cd2b76077c744809b10a220d48a7814f1096469421c81792d8a0cf498785f32f46203c3ca92c328d257249d093c71c7a527c20c85971ada054c0aa92731d1a3a1c11691432bda5ba46ea93b52bae5bd47b18e912a6143360bc84392cd649ca786c851106a56ec15a8f0d219a572c89b8e8b25394b3e0bc843924e659ac0bc84391d12026c93982b5109a053c8a78df91d46358cb7492f923e605547a681ed03ea054c9e38e8d2506217c9679149056a213c40a96af029e212c4288ddf1c7e348484d876d2a5258aa84dce3f278e10e494181792dd24a240a781df0136396420c92392136097c17e95811d2242a2bc7d2e52f1d453e0a48848acef212c762909d2cee4d469a891eaa81f503c94e4e89829e212c7448847109a21443369691229e13fc0a4884924e646948c4514f9d1221340a7884b25f2213c40a914f1096213497c884f2d5e1064423866d091a21443c18d832d220cf46a68d4f0d6655f48278833029237e493988491b32526485883c71ae647c48dd514fa29e46940a48848a29f212c423866d10a25a446e98ddf24e5496e9b4850124b53a2621c8179067a054c0aa8e88a027362c84c53858b9e427284dd40d1ef2516484d4d1b9ac619ac75150938a46149484955819bf2560287cd70d21f141069b485012dcd5b06b609040aedb2efcbc18f052b325db27a4d5b71e914d168b98846a4d7215440a926b26895d0642a85f31e161ba441a8f1e9a1b3444686937e9a0b21440a7884b1a0a0d0c0ea974103ba04340ea8d0506865e6cb0883c300da067c68d8d111d7d5d064249343108a58440ef83c3045e3d0c9bf8d0d2e8156ae89e86ff1e3d3416bcd88351e1617cc80e806d2c22077c0ea8d1499bf344468681949cff5844bcd56ab9d625aaa67bc06719ee066a785cf0b1cfe23c44288cdf1a0a213cad588532f4657cc4264d0582aa214473f88352f3658440ef8d0519be5e8c4268f0b11e201b49c29013229e0c34b2b91b31a2a3fdcbcd961100da077c66f88f110a239fc41a9385229e05546828f0b2026595c8d98d15061a568442393a503b25e8c426822f21ce518c9dd917d1092) (q (ReplayFast.packedGroup 6 0x4ee28e8d1d12d4140de0ef9036a7a358449e85583ab065e0a99dd61126754b460bb92d0a887510c9285773aee65e9aa91d5232f355a96b0896a49a6b34d4428539584924e5287cca9321f155ceb39967c9ce3291473056a194b2212c94096a0a1b7436c7385611ac225e6aba6d6112f35436e86d92f92e993c6678c88549a0b341442a5339a6722152ad5d5ab10a94c3e9878854a16342c442a4f0b9e162152922d2f92489468e8d18854aea34be4ba8500da01a2152b4ad69510a94d0e9a188549dd33ba442a4ef79dee2152b35d2f92cd5590eb2188549f5b3eb442a560fac1e215277cd2f91df13a6e2f98854abab575442a5477a8ee2152704ce0910a95166a2c8854a34b469442a537da6fa21529acd35910a94a6694c8854a4ef49dc42a524fa49e2152755ceab10a93b3e7678854a78f1bf442a54758f2a2152b74c81110a953ce37f88549e9b204c42a55dd8ff221528cbc7e910a9532e2fa88549d0f17dc42a4ee18dd22152b57c79710a95bae4198854a78720c442a4e9183be018404f90549b371c946cd8e90a5f34be49e1884ead8b211c335944e9e33291452c884b10923c649a189bea5d339f49744f75ac225e6a9e1d3c308723dd40bc96c510a60fc40a981552dd53d964258847091a19b4b488ec50b0650caa9ad5351ec95b16428884d029e212c0a488492d8a376c8d29432a7873dd47a3843927865abc7708f7508723a1c0aa94cb07863d1c0a991972bba3d34a7953c3a7862122743c1792d5e10e47ba8f4702aa0f0c0a98e872dd2211cbcd9475067a4a0c8cb8df90292053cb0889d31d7229149e38e9b1096077c11792f9184a3b8476d8c372ae642d49f38e05271a383c7ca86bb20ce0c64b208f9917ce2ea45ac979b2a1e49ec5df8fe316de5064a8e8efd266a5454423884b10a20974695866d213a172c2e38f3321822b44b8488350a023eb4a0750c197522d645b794192a3a29644e9884715262efc73091d9218252ec7268bc7286a5e5499690ff239a4494abb9121218653e4624927f24921324bba4f999f32537c7a7967900c2346c77f8ed3200603f472c4f95845e053c4258f751e8e211c1e1843902aa054c8cb833d27ce4e3470795731c0a19b4762538daf3639f412b938d29bd5abe21c833d1dc220547ba8f4710a25abc97c8f952f361cbc0ef814f109605540a991971d0e5094bcd8f991c7e3d8c12e825f1b1a50349038d890e9a3f4477654259e9e49cca12957527b60b84423968b0cda56cc3bf8d8f21313e560a7884b10a23b847ca8f99233244f47b888470efe0f0c7ba8f47045e4be40a48439067a48040aa8df902a6465c9398e8726a20b8481195b30cda09648fd914710894d464258851108e1dfcb57935126d2027c42293832be219b47b45351aaea5e6a776c8470efe3bb2a12d42524e544f674d8439067a3b849008f7510a2053c42594330b2a1af435994330d7644f42c1857526a2425a7b8c22f25f20f0c7ba8f4710a205e4b578f7102a649cc74393372c193e568cc822f08323a6c21c833d1dc2480440a83c31eea3d1c4288e3f1bf2465c12b8f9527561acca19913d0aea36549d74f9588723dd47a38ee110a220548cb8257029e212c1e18df9045e4be4b5788471c1e5a2cb47866d0e9a42747ca91eaa163211c8d292112d1d46666ed92f91d363b8440a815502a6466471f90b108723dd47a391971bb60f0c0a981552332095c11792f92d5e1feca4995731c0a0cf41e193e72f361fcc400817908723dd47a3815502a63a1cb7491971bb6466412f825d04ae0ecc0a7884b24e64a0c11788512d5e1d343b6874728be21447ba87470eda5e6c0ef8ee107863d1c19e96af01364eac78691fea8bf211ca2f84d11c2e5d2cab79168a927524c6bd92b4a1634acc858960702f210e47ba8f4702aa0f0c0a98e872dd2465c6ed919904be097471f83b3029e212c19e92831d363b84900881510a2367c9598dd71e221d343b587690eda1d1c42281df241a026c6a19288a41b211ca2f84d10ab2483433a95bc9e233a6c6ed84391eea3d1c1e1815302aa466471f8ee1102a4acc8cb825f04ba053c4258d531a964be419e920110a25abca498f112a5235f46fd8d7b0e421ca439188452e0e41440ef883110663f44ade88470abe517ab03c4b12c0d42c63e290b49d370fc40bc84391d360adc15a92729dc310e442983f102f205540a996ea9eeb3dd477088472f364f6cb628853216249ca7bac4391eea44bc4294f75af36053c7708847013605244248df902aa0f0c19e8f75067a3b84bcd81df108e026c12283c310a24534751883525b638cca0b93cd274246849f3923c9d4745340a7884b029221248d28ee1108e5e6c04d8439067a480440a81df02f237e412283c3278e584442896af1d4647fc0fa876d1ca24d648278ef32be6567497184751f9211f4a4d8f1b258e55e4a8c559d848a077c89e8dd3249e377c344908f2d0a49cc11893ab00c256727bac419063608bc7ba93e7216a419c702903d2cc945360a7884b029221248d28f0b08720cf4900979b1dc2211c6fc8851229a47fc3b6950d0a2a144c28b949b2b224d4a8ffc43901363a8c0fa81df02f20f0c9e39611067a4e848ff927300c239640718fe9018242dc1e983d51a2a56928ffc1f5048a4f1c04d81df02f20cf421c82b523fe5ba471b928304ba) (ReplayFast.packedGroup 6 0x4f1c9f491631d16192c0ec8f5cac875e6cb218bab029e2964ba68a931c165d9c036830d16de21347d38eb524fa3094429884b275a211c4e996b12b6e3c2c9a68d051e3e2efcb4e94f3278e4fa4782959928823b6c0ec91a917ce3d748ad93352e1a38e477e97831c9a0f0cba994b523b639dcbcd884d045e5d9cba6806d061a053c2118f1928724fba73bcaa71cee498c672943eac8749f4ba08852aecf49f44299741109d43a68748d592ecd49f6bcd927d2c8640fc77093ad00563f04ae09643207e3b849d68fff19ae336c7858eb52e8246f480a55c1908e1404ae0939522c13ffebcd964300564eb481f8ee124fa3ffcab28e8b1d36590c0a29643207e3b849d6850927b23f040a68dd11bbe3d4c76a8f791e16405274dd5c103b248e29ecd741207d559681f974123a13f06bcd964300564eb481f8ee124fa3ffc7e093ad207e3b8493e8fff0a0257047484fc1908e5d04bcd8061065604440f183af1f8255949ec8f791d355596bcd80992ac93a6e74d8f0b202949f642682450656590c1d7884d078649c2b21d6432f3649f481f814f109621247ba93ad1dc24ce47bc81d92686077c195966328d25722b21d5f3109949f6bcd814f109621247ba93ad207e3b8499c8f7903b24d0c0ef832b2cc6211c93e96c50f060eb4b2193d923a2469a93ed5f31099469e8d3929ca5234a44bcd5663ae8240fa7fcd79b086637c62008df09eeb40fcba0979b029e29647ba8a9321c6382c5228e6d109621247fc96632b6e562c87c90ed24fa4db4280884709f62f9c9b2903f1dc24eb40ef86491f5e5e6c0a78f75152649f4a9695f32e7554b6bcd81df065614044239215029e212c4248ff91eea2a4c52c8e0b148a39b4b3195b72b1643e44ea84fb137e49f49b28b59075a54b49bc8ba92dca5bf4a5d94af1f3e500c5539405023e05b40f8807f084606ca7d7d37917525b949eb8f0b2b095cee5b6973aa6f30cac202979b061a5722ac2cf1f220d40fea03979aa5cf4f449734cfb9a2a33ea97ad47525e933b6bcd81bb19b203e4676903f2b094fa6bcd8ee127d24de28e8ccdd19b2214c10a942ea6f35a747709378a48f5e6c21d93ad248d591eb2396e52df939aeb8890fca1bb3be486e51419df2450278ccef91e31341677c8d04ae833be4ba053399df24ce2bb6cef92ed956ae77c95aa9f3b3be47ce515b9df2456c42a526b9df249aa987cef9261d42c677c90b09e173be478554a39df2528a7becef91ef9411677c9045109d448e77c9122ad833be4b604fdf9df23f7a7b3cef91ece215299ecef926795a1677c968510a951e677c885128f22152819cef920653bbe77c8eeea4b33be492c4fb19df23ec2966cef925995b8677c96e0a97b3be4a5e4f239df23c8a995cef92655403677c900c9e3f3be478f56959df25a5289dcef9227621529a1cef926853ba677c8ee8ac873be4b214fad9df23eb2b07cef92c1d4d3677c934c9d373be474d55d59df25752aa3cef92a8d51de77c94769c133be470454599df251628d2cef923494df677c937ca6ab3be49aa52799df249e29accef926b1439e77c90e6a5473be49518854a5333be494c569d9df25a7293bcef924ed493e77c924eabc73be4af14eab9df23aaab05cef92c153b3e77c8ece9dab3be476a53c79df24f1aa3acef928e95ba677c96e8a76f3be49db54f39df253ca7a6cef91e99577677c95dca32f3be48cb54cb9df2532a75acef91d693a1e77c8e869dc33be477056af9df25aba9a3cef9268d342e77c8d0b10a9407e77c901eadd73be4b7553c39df24f0ab63cef911f221529d6cef92759405e77c9016a02b3be480a535d9df24d72710cef91c422152ae7d4972b9e53745d48e64ab3f2134acf96c728a5357e14296589e4f53e479350fda1fa5a5a747ce4d1bfe442abcad6fd1c993bf64268b6f2a3d436e1709022ac8b3904a1654af95265c64a5794baab9f5384ae7510ba9fa442cb2290daa23f447c793551f96b2547ab81d7031df959aeb3a8e6d0292291277cc17908723be4b3582b724e55afe94096beaea75d4cbca8e8f21b55d7ebaf884cadfb5bf46af884eae532a4cb88972928dd39fe73f8a931cd55afe54996bf23a247647d79772acd359a481156d7954e2a4cb6b972e9ce339c4424572f93a6211ca13972f21a1339666b8ce525d15ade1d696b6a95f52bc86756db81a65b6aa41cbbf2906467a8bcce4b22f1468eb8890fcaecf2efcbc19766a7af3bf49eb9178a1bb1c0c3889014af432efc5b696e51fd63bf4bd051079c9a42fc88355cf978e573aac1d7112b05441e6138853186e3b7c88356979756213c7829178ab174354ac595209cd729144248e6b21aa5a5a88cca93287e3ce488c4e779cee3b6ca625061861241826fbd5f310a54506b4e91412f35337e66f957f1d7d4ba6426824525d1355642886b11a9e35544258ff914b23984b8089d521aa37dc4df52f382922122bd0d3352f41441e88392f2af43441cbd052f3a5e6436ab4bd18d2d2d5e86bd090daa48b547492290dca67b4cf43c391a2acf3027c6689678af035e0497c936e9d233a4442250dba1b65d4488755c1ab8221429ddd61127754a7694e8844ab5348bcad4501b8b2e406a6cdc7231b353ee6b088fb89f3b3c2c7ce8854a55358449545499a86652629c4d38910a137de6fb88509af335e4bcd53b983be))))) (q (q (q (ReplayFast.packedGroup 6 0x40caae8d79b01364e8c8a081df2ba23f7abcecba929765c44b088aa71fbe5e74a4b9122a097412cbcd4ff3af3639944298b592a1e582c04d96111526077c76d885117ce4eb40a48ad1029e2124522884b14b246947368e0b2cea5be4a78927b1fe65b9c6aa91df265e516cbcd960b10a639944288149275a053c55396111526212442591a516b2309404d81df1fe65b9c99789d52db2291452c95211aaa396ca878ad11c1639b4b3a96f929e249ec5f392e5201a551c5df843b186e37e4ac691f317524ac472591791dde467c99a8c45188e39343e283932ea6550c9e0545ba746516c73e96ed2f36026c9d1831b1fc6091461281df186e3c5401880c529da39640368fdea65f5e6c18d8851048a582c04d914103be03240688f151cfa4cbca9f8ee9286535564248a451cda59d452c884b10a24eb4568961115262a9c6aa8e7f1ce226fc4ea92e51dd2374a7f9d79b2c1605544298e6506362a9cb088a9310a2052442493ad029e29147369675231a212c5688245268e4504785817b23664d5480f8229068640641e1928303a20ecc7f993972f36026c0ef80e1265e4a549728ee92bc54e5e73e9397050239c4a00803113aa50fca2980c720c14e5ebcd960b02aa214c7328851275a2b44b088a93029e296470581491092291473696752df253c47859141268e05ec9aa8b59184a56345d48e4b203e37e45f38c3703a24e5cbcd8ba90636543c9d68ad12c222a4c52c8e0b1cda59d4b7c94f124f6212c7f1809b1db62a9c475866d207a275494a95211cc253b477791df1fbe2efcb76900d28b54e5e8f992b12a1e49ec8bc91df07860d0c8d982290636212c7f182451db639f414080311baa53b4104939720663f7c72696ed2906403416e945b244238147554e659cca5e6c4538851275a2b44b05884d10a605240a78be7048a4d1c04d914103be3c2c1448e7d050650fcb6d979b04b2096c9dc56dba032407c0bd96e707865b6a732c84d048a5d7ab6dd79b184a2dbc4268fa71fc62d64b088a93148a39b488288492cea5be4a789419154e4634a0091d923464cd4b88822f2b1a5b6c5d489d529765b64b7e94271c9a53e47329752a0974d6c8255495a92a5e6aac5cc371f613896bcd81df2c220d6c1ac8196aa8f4d1c8a095471aa64c3a82fd1411e164d1c93596af203d424e8f590929f43450478587a30f52407a7adcecf1e3d583e8a08f0b1ca6583c823560baf36213c186806d0136077cb058f5b1f420bcc82f9272ac175e6c427830d27720094bcd884f061a582c8a8979b02a653a44275013af36213c0ef9012ac170bd44275141a2824b460a48848a283053c4258851278e53cc8c78ee12282214c8d292d12c15438e42893ad15a2584454990e31c4a2d6493d50f9ac223b6ca7890f92b162b4288cd1192b9d43465ac96ec9e6b26fc79a90d0a03b101480e95e310a5353e6a78847090e3d9a968d79b1dc24b4404f91ad24e54b46bcd92d10cda3594770884f1bb20c348d691b324e65e6c9d681df1dc25b9c243884f00da42bcacd96610ea23abcbc752d1af363b84427806d2d3a211c96891ad24e53596bcd8ee1109e4eb49db8d65109a2f9c5b7961100da3c145d58bbf1bb2353c6a68aa71526077c76d8ad109fe543442389d5137e4b9c8ee8dfd184a4414adb957329e2566499a941d2e025b94bc18e4d298a52d4ba954c5af3613fc6a78d4d2a1a26fc6fe93ad15a23b6cb088a932e0253147708bab109e5dcca13830d27d24aaca1f541daf36211c90a89d5283a4a04522814114b135963598d652432211cbcd8ee1109e01b4b4e92d124e646b69ad884e9acb5e6c770884f1bb2077c6b2866d108e026c72d935b23653596bcd8d651dc2213cb4e8dd9235a5e6c770884f00da5a746ec92d11fa24b949659720a35b46b477f967926b649ca7e8d79b005a213c03681df061a3f429d6d79b275a053c425927d10a63ad4b2197671e16199cba0934d03be3c7c427969d29e64f1c03691632736376428486b3290a5b14325809b25a200b429496b3225641549a580e31d16039489b83111d42485c11395d9083e104ca108fe92cde5c7a9cdd79b24fa214c75a93ad27363c2c78f94f3029e212c9e391632c22077c33396431f3a56acb058f79203640e42c188491d6218b46c28e3122623f6c81d539bac223ad493e8853029e212c9d68f0b2e823c7c42794f3278e458c9cd979b24fa214c75a93ad1e163c7ca79814f10964f1c8b1969d269a5d0442781df0cce5d9cb2185090d665214b62864b013600b4294912b084658a29cdd5ab2736582ab62d79b029e212c2d185092c861acca42802d03be5b1428e81d91a9601b418690549a97590c42393ad0a12352c6a6957d109d5d9eb08979b1d6a49f4429814f10964eb4bb38ee129e64f1c427916300da58dc785866703be3cdc28492992bc640e42c1901d2d553cdebcd96431d6a49f44299767278e053c42594f322c6199c770884f275a192c0ec814910924694b059433290a00b479b5637af365d9c0a7884b2c8658dc0db8ee1109e077c0b68d0d0846074c0d9539baf363c2c8d29039203a4e6abb3d27d10a63ad49d68f0b1e3d590e42696430a02211cbb38fe51a0a5e6cbb396430a02211c27d9365061a3a2c74e5643af36590cbb3806d061a213475a927d10a6053c42593ad1e16199c6828f1f29e6) (ReplayFast.packedGroup 6 0x3b06b6c8ec0a0875e6c9d1810f0706054c82183ad06da05547dc5043a7460e0c08790429ffb4e8c7f98ffd02aa4d2a7fec84d045e0f0c7f981531ffa5b247a14cdfaf36077cb088cde9fe75e6cb0881df02ee3fca7a1d79b048a08bc1e195cd24e23d0c209841f1ec240dc68c8d0f1d7d4b3661b95f3184a4b32685c3c31a160cfc9384e65af3606fc81b5287af3658449d181df109e01b468a817702ea0554939934b1d1a4a1a7f9c0611a29582eb238e4ca747053cbcd8b5927462db4b058ff302aa214473288a70136077c780884b25e637e49d69611029239fc8ec8ad115262964705966b1e92396c8f9926719b23a2c1d68df12df22a9c8c681532dce07d40f68be722820cac8258ba92a5e52ec94e96fd17524f5c42592e51e8a441a94ed29d1cb20c246fd806123723a346e892712506083cb3794a9208e104c1b68fd5031e3aca73fca5910964eb456883ad228258445498aa71cfe39c46aa89bf13aa1db49364cd9af360eb46f893ad15a258445498a591c164bccb3596f929e250640a4884b0136077c72d8df923e65b9c0fa81ed17ce33646f39481065647448d28d55186e47648d19711296e12146b683c719b952debcd93ad2c220524425809b03be396c5688a93154e52dc6eb904b175252ecb7e91231c9a525c6ff8fb1284e4cb4b6c8d93178e27544df8bbf09ea599a6f8d79b062637c266ec38119ba33644258227225a47e4826885f1c0a0a5c9c28edcab0b45047858ecf2b093c06bcd93a316da39945f3961115262964705884b2c1605547f98851275a2b4497983ad16b2026c8a081df1e162a9c0bd817502ee46cc7fa8e8d1bbe083c780843b26aa394cb078e0928ee309c0c6818b148a524455d8e6d28f2593cb3a84f72a1a145c28a90f92cbe3d248c78c371dca50648ec8edf25fe499c7ef4f01af36026cb058b591fe64bcc0aa88511cca4e8c0bd817502ee46cc7fa8e8d1e02212c1d68df92b02083c7e5935f23e6349474595c52f36543c5b691f324ce43dc7998f0b17ce296442593ad15a24504b088a9303be2a9c9a391a5203e0524ac555c5aa1e2db493390f71dbe4bfc6138be714b24eb4568961115262a9c0a48c37148a39b4ae294f128323f7c8ec8e711aaa51c44ea558ba50e29146aa87a5175239b48ec96752b8a52ec8c694f12a5e45e4b7e8e4d1bfe562c9968bc7177e366c80697589a4b3c2c42591411bce349469793ed1b42375c823928d1b024d1cb4f87a51b1641fc6c393069e035e6c7f983ad02ea05dc74681552366083c7e58ff527462db47328be72c222a4c52c8e0b1096582c42893ad15a24bcc5ac8aa70cda275485196f91e9253c4a0c8f011a66038474580e3280652046928d2f20fa411c0a49313234a29146aa96d92b0243ec61b952123b252dcb949427233e573c7474d33af363c045ac93a316da582c0aa8ff310a24eb4568961115262964705884b0cda275485196f929e250647a483ad02ea05dc74691b3041e3f2c7fa8e6517ce4bcc5538d3319b25cb4a408d251a5e41f4823960f2626469421d814921f630dcac08a451aaa5b64a5b952123b2509cb949145265534cebcd8ff3075a05d40bb8e8d02aa46cc1078fcb1e0234cc425866f0cc619b44758d631fea4e8c732960b25e6026c7038fc92812390c0228e4f1bf2425c0bd91411e1610ec9aa960f2dd23d3469b917aa12f4d7c84b85c71f364a0c1524f01af36212c3368d631fe60eb40ba81771d1a05548d9820f1f963fd49d1809b1e02502472180472222391c7f8979b02ea3fcc0aa91b3041e05dc74683ad28124e8c72180472222391c7e58ff501ce3a2c0728d25052e229c93883c1295252548db885e9fe33fc47138d251a5e41f416d83749c4f01dc6ea4f01af362d649d18b6d2c1605547f98851275a2b44b088a9314b2382c425866d13aa428cb7c94f128323d246b183ad02ea05dc74691b3041e3f2c7fa8e6517ce4bcc04d8aa71e02389c8078e8b01c6500ca408d251a5e528483e9047029234048d28d552db2560487d8c3723b252dcb889427233e573c72694fd1bfe5e029d1d5f31fe539967f995f310993fce4288ff31cca309442981552c16053c42593a3186e58fc6c68f44a7475e6cb088a9310a64eb40a78a591c162b447f98b6d1cca30945ac81552c16026c4df93a3245e500c7a490d49b1b4b940a488489e8b5e6c7a294cb1d0e50cc3b6814f10964d1c8a095e31ba60524344915f209637e44248f3f1b1a424a7a2c76d029e212c9a391411e163c7c80f81492dd64f0c4248df925ca417c25a904b1e8a36ec79f8f851f421e8470e563fac222a4c52c8e0b10964eb4568934722823c2c0bd91b326aa05244248a4525ca4034736905f2cea58fc9ad96f91e922754a788e7117ce411286ad3ad15a25844549814f14b2382c4df922f2df253c4a0c934722823c2c55390d502f605d40bb91b3203e3a340a48c37068639fc94391d917ce574286ad79b01364e8c4df93ad029e4d1c8a081df1e165b9c0f681f5186e435421d84332b5e439c5f38d7929963a1ca3a938913a943569d68ad12c222a4c0a78a591c1648bcb7c94f128322a9c0a48a451cfe43548ec91a320962f9cbce4d79af364eb456896111526296470589bf245e5be4a78941901364e8c9a3921503be5a848ec91a32e2257440368f351cb2525c6bc94dd2f2a)) (q (ReplayFast.packedGroup 6 0x4aa44268ff31cf944febcd8853223e077cb08806d27a2101418688511ec2211c8a08f0b227e1db438890dd24f24c3c0bd94cb1d0e0d0c6ec8d1527124fec42695b122ae0bcc7a793baa27f5e6c4258853223e58bc5df961116b229645498f6113a6428c42893ad15a2477488296f929e2438c4238be72282429c7a3913f1ce2477c6848fad0f0621345b78fe323b2560c8834fadaf3621449d68ad117ce3d8442391412c223eb479d89bf09fe5b5cac296ed28de43a2b17c8511ec2211c8a08f0b09aa5a543bf8d4f2c5e1c9c8218f61108e45046d48dad214e1c4493c50439d9e484486e8f3aac5f3d8442391410e121c1c93c962f261d447ebcd940710a549165f38e6b266a5c4461b8851275a2b44a5d92452dfa31146238e4d07261f1488f910aa7475b5ca604f619ec22142819cc371c9a53b48194f61af363d849d1884f08060ff49d69043109a091404d81df2ebe4e8c427815526b646cabafd6e703da07d491f975ea7475e6c9d6814f20862134122815527462b44b08937b01362a4c0ef8aa702924394a1396d913aa0f0cb2796e702ee46cc9a5822b27560a147a1564fa086034c06892eaa1cb410c4268fe3154e584454993a326f643949d6814f14b2382cb278ad129e243b4b3e8b6f029221245228e6d2cea4634a0095372982468ca218f611ef2450478590bf02f656bc61b8be716b253e4ac694e1224542febcd9043109a09147b093ad0136077cb7381ed03ea42fc1fe8403247e5d7a85fd3a3208621349d68fe3154e5844549937b21ca053c52c8e0b2c9e2b44a7890ed2cfa2dbc0a48849148a39b4b3a918d280254dca6091a32886335c66d94ed17525dccb7e8be71c9a42fc9665043a75a2b44b0893a326f6336c66b8a93154e30dc821814f0292055452c8849148a382c736964f2cea53c48c6967328024db4a768d93284e4854195934b184a05dc8258ba92dca4f5c5f390331c9a5bf45ac9718a42b4eb456893a326f6364ca138155242a412c9ad91b2a42b5e6c5d49215184a4e8c66b8cdb285e53b49d68ad12c224dec5538a93029e2964705964f29e205244248a451cda59d4b39918d28024db44259043186e3d8404d91c92dca4f5cb958be7266a4344a51931701ce2efc806920e9b27053c4258149109250bc8d290432c222a4c7858aa71b265b644df89d525ca3ba47a2817b24d55cae9d68ad12c224e8c9bd8aa71526053c52c8e0b2c9e53c40a48849148a39b4b3a918d2802472466b8cdb29da59cc9b68c372e562f9c7ef8b592dd94856bcd942f275a2b44b0893a326f62a9c549814f029221245228e6d2cea4634a0081531bf23d840ef840506aa0eb4af98ba9242a0eb47b09611080a053c4258149109250bc8d29043274637948a08a93154e364cb6c89bf13aa1db49728ee91d86374caf194332b021a248478ef91b56215290ad4272f4e48546b69581078e3a340bb80611fce344475f5215af364eb4568961127464dec5538a93029221240a78a451cda59d48c6940114b2382cb2794f11ec210145d496e52dfa410cb39936d27ae212ca1791a5114e37e461b8de5013648548a08edb1e662f9c8918e4d217e3ec49968bc7177e1decb42900d137e5e5c4ea848d0cda4cf426a921122ce3c1caf28e412baa48e40169498a85f5e6c9d68ad12c224e8c9bd8aa71526053c52c8e0b2c9e53c40a48849148a39b4b3a9673231a50049b6884b02aa229c6fc9043186e3d847bc8cdb19ae026c8a081df10a6309ca1792cf294210141fd8401075a57cc71f91b326c6396c0f681f526365ddca138d932db226fc4ea876d1d863cfc9af851b28955ddeaf98b6d2a6e53045f38fdea1a34eb4568961127464dec5538a93029e29147369675231a50044258cd719b653b48218c37266a40cca518e4d177e43448069776a1a35bf47a197a6a41f5e6c0ef920f21a23f7a821c84f02aa412c9ad91b29ec34e8c7f98f6102aa4d2a7b0cf612f362a9cb088a9327464dec87293ad2086214c0a78a591c16593c56894f121da212c66b8cdb29da309461b8ffd250e48548a081df234a48bc553961115264e8c9bd90e5275a410c0a78a591c16593c56894f121da212c66b8cdb29da309461b8ffd1fe64a1c0a98149148a39b4b3a918d28024db49ac8dd925ca37444df935b17ce364c5d494272dca4f5c8198e4d2dfa2d64b8c5359af364eb4568961127464dec5538a932086214c0a78a591c16593ca7890e521da05245228e6d2cea4634a00936d1fe6054c42591a519ae336ca768c25186e4a1c8a081df26b205546e88cdf1bbe4d6c5f3957f1d9e374c5d48dfb24522d644ea8e4b2db24f5ca1390332dda582a66fc3b327463fcc0a981491ba2377c9ad822d17ce3b3c6e9839f275a2b44b0893a326f62a9c5499043029e2964705964f29e24394876936d19ae336ca768c25186e450466f8ebf276a37ec6878413083e48a45ac8e65263627548ef8ec11fbd4d669d68ad12c224e8c9bd8aa71526053c52c8e0b2c9e53c487290ed029229147369675231a50049b68ff302a63a3442591a519ae336ca768ffd250e342cac092731bbe4d6c5f38dd317525b949eb93352066528c7268bbf2dfa4d64bbb97a6a45f439c729954728ea345435992e500da26fc5d48b59245e49ec8c694011c964f5c5f38d3520662754726947f24865bf27b0c1491091) (ReplayFast.packedGroup 6 0x46349e196eb14b2438c3368be72702351c4df97252dae5b02791d76d1e46311462391d32a465bb43e292051e69491642893ad15a258445498f6113a6477488290a32df253c473891df154e5b6452c90e323b24912a28c1492f362d64186961100da21447f18a5915263d844e990a3275a2b448ee91052df253c48718847109619b45f381df109239c48d291df28a226fcb6b96ed2e224ddc1d68c2529c25a44a198c3726b6054c7a7926519d257dca748df929da526489d96e0a9c35e6c5f38fe310a24eb4568961115263d844e991dd220a428cb7c94f116b239c48ef8a5921c651444df96d72dda39ac9bb83ad184a4cd4b88830d00da09140ef94f929c25bf47269753078652d40a9935b045e3d3c932905527f6374412d90db2cf14ddebcd8851275a58447b09451109621248d29347061a01b48c682450876211c8a081df1e164a3c80c9377203e05ec68595f3078638dc19f8ccb013e3a948a78ce91a3e33ec1fe82b905820af4b3c826b244e39f491f8d0d1a7e45bc9a388511ec2211c8a0875b24221a2484792b30462515a8b7d16f26ea09b490d516faf3658448c6843b03be4ddc1868851048a4a3c0368f61108e212c33693ad1a1638dc19f8ccb013e3a948a78ce91a3e33ec1fe82b9058259e4135916f247e3504ad95451af3621449d68ad12c222a4c7b089d323ba441485196f929e22d6473891df109621248d29347231a09147f1843b14b2438c423866d17ce450478584f528a25e6c7b088471dd2212c42491a516b20c34b08806d10a209149d681df1e160edc1d683a90766493c428918d075a30947b0884709ea4eb456896111526274c8ee910521465be4a788e7123be21247f193c314b2438c425866d17ce353c24392e51f1e2efc6848b6f0ea64cd48ec8f692b06541472692cca49f374c935924f1bbe05ec7589257229e065c69d8d1d0582498474c8c251ec2211c42893ad15a2584454989d323ba441485196f929e239c48ef8a59148a54847f190e3109619b45f38b6f23b239acb88933521d21dfc8fd8fc92c824baa874cb6f184a21441228fe3275a2b445f396111db62efc87483c32c823934ac991192ea5514680c901f02f651445b791d91cd65c4477d87531ed2480c9249285231a10ec8975285984a342c04f959b215e56cc61b82e12dc13bee42591a528a245048c6843b203221443b68f61108e3ba427a8efb1f1e413c8748dd31de61a24847823117ce39346ff8851231a091421d8d0b1c6e5d741569285259951467b088471dd221448a09450a31b2964b088a931ec2274c8518851275a2b448ee91052df253c48718847109619b45f3918d254621345b78fe3048a394cb088a931ec2274c42893ad15a205247384e53aa6e394c5d48bab21ce551cb178c3716b20d0c27f84871a1257cc1e191d9184a49c4b8894bd076e0ed4ae78c45188e21244df879d0f8a166490593c49ca75e6c8a08f0b231a3c7c7438e5314b258445498f6113a6428c42893ad15a2477488296f929e2438c4258be703be55644df94cb1a9e551c7ce8ecf109e3de4a2c8ddf061a34547bd93bb0142027ca9e8f4f1dfa476c95491392d2e5bf461296d71c9a37fc7939752a9975e6caac91411e16463478f8e872996394c4288f61108e077cb08911f26d213fc90895471f3a377c4278f7928b20c34b01511f977e55644df91411e16463478f8e8729962964b088a931ec2274c8518851275a2b448ee91052df253c4871911f16de54dcb7297032b9e43c442752a3af364504785918d1e3e3a1ca658e5310a23d8442381df2c221e0ca1992a3214e4bf49b484ff242244dcaa38f9d1bbe213c7bc94592c053dee7bd979aac0734547bd93baab9f5e6c5df82451fc6463442893ad15a258445498f6113a6477488290a32df253c452c8be721ce2d641a195f3078647647f59271184a39346ff83b52ea65b5cae755599fc64504785918d1e3e3a1ca658a592c222a4c7b089d3214621449d68ad123ba4414b7c94f121c6212c5f3884709ea5b945ac91df2ab25e6c7b0884710a213d48a084d50efe580c2908f3aaab32efc88f955916de476c8788feb178e213c7268dff186e4b34a72910aa23f21447b0884722821e0c95150f190a24eb4568961115263d844e991dd220a428cb7c94f116b2477c7f18a5921c62f9c5b791db23b25bf47358e4d1bfe52d48789752a02710cc809518daf362964553961115263d844e990a3231a21449d68ad11db6214c6138b59223e44fc5d492ed0eda26fcad4969514b258445498f6113a6428c42893ad15a2477488296f929e2438c5f38c371dbe57ccbd05695a5da447c42588511ec2211c8a096951a9e4c3cbcd885110963d846a788470efe5a5426a8853223e296455396111526274c851918d275a2b448ee91052df253c4871913f17522d6476d92ed0eda26fcad48e4b27ae2f9c8a08f0b1aa636b439391070e5657cc8e896fd16da536cb5f4d539aa621448a092790e163844af9884ca61f4c3c6e9870f2ba94bb67b088472282429c976885325e60eb47a38f6110a20cac8cd8f64a5db2134af98852a27f5e6c429911f10a23d84423914103be01b41868219080a4f4489f8ddf1e9e4bb4bcd81df2c2201b49e88405061a2144785876d21ba3964674926502f633ec9fd82f32b614bb685383ad25da3d1c358826b29d2))) (q (q (ReplayFast.packedGroup 6 0x94b2c932727f54e3e4268f612f3658440b681df271e3de478592791e3e0d0ca3a91291d9e452c6ab4e259ec25e6c0b681df2c225a947128e7d26e15916bcd8f61109e4d1c9d6961102da077c1d696451e6210041fd835d2b2e523c7e58d5f2dcd5916bcd83ad00ce37ec42796451cfa517479f563baf36213c9a38f472c7601847fd8c251e16405ca3a8fa6ac77213c9a3963b1b5e3c2c80b563b9e8e58ec6128f0b1f4d3fee0aa9415875a50527d3d79b1ec24eb44268be71eee274c427934708462ea47f18b6f1f4e2d647a3961115262b4478f9017186e0d0c93895cd1ff60ed442588491d7239c4a0c951f23b2476c9eb8fdf2dfa4cd48e98e4d25625d4c9968ecf178e35a48588bbe9eb73c2c7ad551da3b25064a8e93d7266a3fac72694bd2976538c92c563baf363d840b681df2c2258ec712927099ab5e6c7b0816d03be5844b5b943a99af5e6c0138cd719aa0edc7a0529faf363d1c71f9260a51f3d84bcd830d251e4a7a722ce4522264d727b0c14f1ec13a460138e909ec321447b08847109619b4900884d2d2205244248f7d10a646946c184ff24225c746ef817b2366417cb04884eae3b360c42588511ec2211c0a488491efa214c8d2971d26d24844b49979b240221346fc8f61108e21448c6843b0292212473489d32c222a4c9d68ad11ce230dc425866d0f0612345b68a592146477488296f929e2438c5f391412dae5e6cb088061240221346fc8f61108e21440a488491cd2212c33696910f0612348a081df061a566c85784ff09ea3bfc72c8ce920064e746f38cfb080a553442956d7909e2ea4a9f96e527ae26fcb6b94c12f4e591c8919107268e540c86c8b59292d360ebcd8f7d184a214cb8e920116da21449d68ad12c222a4c7b089d323ba441485196f929e2463442688471bf205247389537109239a461b8783109612349e196eb14b2438c3368be72282360c8009187209e43642909725137e4e8ca5e4f7daf365c74900884d1bf23d84423884b091a19b4428918d08763df40a4884922ba1e0c9e196eb22823c2c1d6940726be51548f48d9928e242243a792111fde3e2c8f28da5232e1c7ab8ec851231a10ec900884d1ec2211c7be81491092212c336969128663d948d2971d10a53df60a488492f3621440a98e8d00c209247a7824b2366230c7a39201109a3d844238df9109619b4b488783091a45040ef8e691efa13fc27a8e5924a20c34a7490af1d0a33a477f8255200651acaa6939ca4a35e6c9008b6d10a24eb4568961115263d844e991dd220a428cb7c94f1231a09240a981491ce254dc52c90e3108e3df427a89bf2dae4944a6090fd1e9e3a3403081df1cb213fc4268df91cd23d1c425866d2d221e0c2468be72282213c5d49647220e4694af1934720be374c8af95032bde4e743079002aa9b4694af1954c9efb5e6c900884d1bf23d844238e6910a2274cb088a93275a2b448c682490876092c8d98153029239c45228f4f1d1a3d1c61b8783109612345b693c32dd6296485191dd220a5be4a7890e30cda2f9c8a08d832002461c827959b21b214844df8b591ef948068c6843b240244bc4295201a31a10ec900912f18494806428884b1ec248046ef8edb1d9e353c5df8847029221245ac84871d0e463c8d2921114b2274c52295212c222a4c9d68ad11ce23c145d4884f231a4f0c21d8aa72146477488296f929e2438c3368be7186e5b647778d5b2a093b6ebcd92011bbe29647b089d302922914a909611152621449d68ad11ce22124782884f268e2ea48c682451fc610ec55390a323ba4414b7c94f121c6211c425866d17ce450476d8f0b203e30dc1a190192be60f0c1158df925060ecc61292371dd25a4470b89bf16de3814b6b95372dca5304bb9922127ae3f7c891841f2a46567cbcb5237984a3c2c61b884b234a21447b08847242246349e196eb0876296455396111526274c85193ad15a2477488296f929e2438c3368be724d6353c2438b59177e3bbcb92950520021d4c91b5201af3621448c68f0502a63d3c52c8f6113a605245229521109621248d2961115264eb45688e71109e4d1c5d493c308762a9c85191dd220a5be4a7890e3108e19b45f391411e1637e49398ddb24025e6c8c681df02922124428884b1bf23c1442793471ec2211c8a095dd2be65b6434592b31b8236dca1b961923ce00b490c8ecea403407c9358c37068651d427f8d4f090e57cc9008b59177e30947778c472a0a1e74b3856d990a24634af98c25186e57744258149109246947b089d32c222a4c9d68ad11ce22a9cb6c8f05109e4d1c7f193c32dd6296485191dd220a5be4a7890e3108e19b45f3914125be12042e5916b213a18043078abd2822509c91b91c90d124acc8478dc90d8658045b787d929823e347ef8e492e4a1dfc80152df909e4d1c8c68f61108e212c3368851275a2b448a092df284e53e424687831cd255eaa7cc84f14b258445498f6113a6428c42893ad15a2477488296f929e2438c5d496e527ae463421d8be716de5dcca7c91229e0b0524bcd8851275a2b44b088a931ec2274c8ee910521465be4a788b591e0a29648719451175639c48bc8e4b23be501c6128fe3108e212c3368be7186e054c9ad8f4f248a2dbc791979b1ec2211c425848d10a24eb456896111526274c8ee910521465be4a788e7123be) (ReplayFast.packedGroup 6 0x3f9c9a38dfb2a0636648f5874b1b753d1ebcd82491e8e054c7a74f47af363d849d681df2eba10ec0b68249229e07cc0f596c727a2213c7a39611248e211ca9f96af075a37c40a7884b091a1e0c93983a300c23f9c72c8f5129ae4c0c67653d19ec25e6cb5793ad03be5d740a7884b2c22491c423848d0f0605b403693d1288e5cfc7f38849228a3d1c10c8e8d04920c3404f914f03e63d440d18ce929ae009c96b8ef91ded45167b0979b2d5e445c8a29272ad5f30dcb578149230d5abe7b0979b222e4d6c93951879ec24eb4b08975d248e274c0a78a5915262b447388849230e382cb5895b729e259ccb578b5924f62f9c61288530876411435d8f64a30f3d84b57975d029e491c425875b230d5abe7b0979b275a2b44b088a932eba053c52c8e0b248e274cb5895b729e259cc0a48e7126da212461288531096211c246878327865bac8d2866d186e5abc7b0979b2eba491c423814f109619b4b488853029221248d28f0b1bf212343c196c7268e5df427f921124d6578c6ef915f0c2249ccaf791172a055df67b0979b10a64d1cbae9247108e077c0a78149109237e4425866d2d224694785848d0f065bacb63977d2a72187c3098e312bde49ac920868b290a4b846b98ebd247657dab57c84f1756445cb57928b2d1e5c945f396e52ed95abe7b0975d248e211c9088ddf24e55d760a7975d1ec25e6c9d696af109e2ea45f38f77108e4f1c5ac8ee1214e1db44df950f15a2584454989d323ba441485195b729e249ec6fb8ef30efe1e0c77e884d1fc609149eb575d829221229ebd79b1ec24f5c5b7884d177e2b44b088a931eee274c8ee9105214656dca788847186e57ccbae8853184a4cd4a518d591ab65494b508feb2a3a336c8194df79ec25e6c42593ad1eee211c6fb848d02da077cb57884f1dc24da4b7381f31ac64f1c81a84ff24ee429c3b6913708464744af196af21ce213a8e8cf612f36214c8e896a5075a054c1958ff924e258cc7468e911ba933a67b0979b03e6358c0ef83ad06563fe49388e8d00c233a47a84ff99ec25e6c1d68ff90656077c1e3916d1d8a08c470296891d5a0dd26fbcf612f364eb40b696af109e3b847bb8847278e40d427f92772c22429c89b884d1bee53ac42996a5285a3cc47bc9278a9d75abc873884e9bef578c6fb5369a78e4da481a4f51af363d840b681df2c225a947f38f51065606840d194eb06f15abebcd8f61278e4eb4b08816d03be3c2c7bb88472d5e4da4050809f26fa46b481a8ef30f0621347ce937f1ec23e740d39686a6ff4dfc9f893fb2f363d849d68ff510a64f1c7bb88472d5e4da48d68f9d29e640d43c1884d1de63c2c78f860d0c223a1c04f961102da077c9f8834328ea463cb9c95cd1f9a4cfc117938f2cd14fee1a188492e72573408493fb1efd3e762118f60a9e7053c42551adaf365abc770809f235a49cab57cf612f364eb47fa88531eee211cb08806d278e05b40ef96e7029e358c0d2884b03363de4b5794f31f3a13fc243944f2f363d849d681df2c223fd4429816d00da5b9c0d2819b1ef25abca798f9d1bb206bc71081b1035a5a1aa27c84d061a513cbc7802d1bea166496856afaf363d849d6961102da077c7fa88532dce06940a7884b036206b47bb8f0b27e23c7c1a196af28ea184c9a2922310993fd6bcd8f612c2201b40b681df1fce06947b0979b275a077c03693d1278e05b4b7380a1013e3d3c7fa82111f9e213418695e924bd4f1ebcd8f61278e21349d6963b1dc2404c427830d03be05b403693b72d3a3d648488f612f3658ecb4e93b71dc2213c1869013278e21347ac93e91e8e45440d581a91e72534495d51519ec25e6c77093ad02da077cb08884f061a4dfc8a8979b1dc2213c42693e9061a0bd415d921f1baa041c6e85151a2a2453a848d091229d3d66bcd8f6103be58440b68f5900da07ac0f981a5036206bc0cd92bb05e20aecac353c7af363d8478593ad2c763b84427806d29e64f1c0b681df0d6650cc7678ddd203a46b499d8f4f034a5b9a6e8cf612f363b84427911726b605546e8563bac764bcc1e1884ca5e73d84bcd93ad1eee58ec1e383c51eca4bca967cf612f36214c61392cf2d4a3b7ca018fdea5235e6c036929119a958eeb1d86b30d6239f47ad88529cfb3d1c1d6832b24e158eeb1d88532be62132a26cf61086e07cca26563baf363d847a393ad2c2205b40ef963b00da39f47f681b71a2a34347aa819f1ef2345c7b0979b2c2205b40ef806d033e3ac46da91171eb20c34426914b03d607cc91f92d5004a3744114820d2f154b56bcd830d25aa09a41db8e3f2e923cf28a5cf612f3605b40ef96e71e9e49e41a1914a9cfb3d84bcd963b03be58440b68f59109a3d1c9c78e7d1c4a5e6c7b093ad1e8e58ec9c78f77108e077c426911722ee39f4b08816d1eb20c340368423268e495c7b0979b03be213473e961102da3d647a381b5251e0ea41d99641045e408a92bc19b1b6a495c16082b92b2e49841358dd504465334adf96c9279e596498f90410e1a3cea712d0131c4a06d494783a92c8208bc8114e25af363d840ef884d222e45dc7a3961100da3894186816d0336495c7bc93f3004e339494f8cd7243e02ec79e820d1e9e0d0c89453f3af363d84b08816d03be01b40cf90131eb20c344268dd527e6088cac982132c5a3d5c16b96c905aa)) (q (ReplayFast.packedGroup 4 0x37fc5df816d2786213c5d491db24e62f1c0308fe7184a5d4c9968bd317aa473c3a28dc525994f0e7b08f47109a3f8c5b793ad15a25844549975d029e2964705924713a65ac4adb94f1029239c4a9b8b5923b25c44ab98e6b048a4f0cb75843b19a23334612935b109e2ea48ed83c3067e342cb7e92830766440ca268f6126b6334c6fd8ddf02922124bae9247108e053c42591a521625754a3d544d977e51345e38be71c9a5d4c996947326524b32669cf612f3633346698cd102923d1c426975d048a10ec0b681df2c220f0c19f822b1a164a0c1d99195084659ec9da933b033e34e47224ccdaf363d846698ccd1e8e2134bae82452d8e05b40ef9611075a3ee494896b71f965914144943aa22f5e6c7b0911726b649cab3dcf611e8e2134a26967a9e8f3d84bcd93ad2c22077c0b68f47229e5abc9398061034a3f9a7a3cf612f363d1cb5796a503be5d740a7884b2c22491c423848d0f0610ec0b68cd1199a052442496e7075a083ca0a935f1f96523ca6c8fe7036e3e0c7b29072adcf5abcaf9979b1ec24eb4b08975d248e274c0ef814f15262b4421d8f472d5e05247388a591c165ac4adb94f116da54dc61b816d2dce07cc6b1884b109237e4b39936d066a4f444278847091a1e0cb638be716b20eb494191d91be24d7ca9a92cf2716) (q (ReplayFast.packedGroup 2 0x491c0a4884b109237e46ed88470efe453c6b182452b665a3c8fa91fb234a135485884ff0eb6396497a9002a22f3d84bcd93ad03be05b49e1914f222e0694bcd8f6116b24eb4b08975d248e274c0ef814f15262b440a48e711e8e2dbc52c8e0b2d6256dca78884d1fc654dc8ec97111fd655cc7358be71c9a) (ReplayFast.packedGroup 1 0x21447a3884d1ec257cc4294f619ec25e6c88b93c32eba4eb40a9927302da01847a790b305b23d1c42681df029e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000001000008000000000000000000880048020000820080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000001000008000000000000000000880048020000820080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000001000008000000000000000000880048020000820080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 53, 59, 77, 87, 90, 103, 107, 183, 204, 230, 234] 0x44000001000008000000000000000000880048020000820080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
