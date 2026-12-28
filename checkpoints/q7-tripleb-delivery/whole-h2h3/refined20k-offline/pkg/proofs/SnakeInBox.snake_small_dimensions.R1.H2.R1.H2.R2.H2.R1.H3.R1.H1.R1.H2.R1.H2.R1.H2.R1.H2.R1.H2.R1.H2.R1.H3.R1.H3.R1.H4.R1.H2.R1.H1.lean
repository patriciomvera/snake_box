import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45b899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdd5b324a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1181e9)) (.fork (leaf 0x1722644a889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc0d7a2f2)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x6b056)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x12d82a)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d239462865)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14c691520))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe75c738c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x122814)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x1035ff260)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe2dbe24e)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xc7d8830e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x19222424809)) (.fork (leaf 0x1762dc598a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x12f8ae)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2644b893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb7d68236)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xee5d53a8)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x10aa13) (leaf 0x124818)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x152874))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x10960b264)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2444788b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d44c839) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1111f5)) (.fork (leaf 0x1c22844e891) (leaf 0x143856))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb836e)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xc4581300)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfb5ef25c)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c718a7)) (.fork (leaf 0x16a25449815) (leaf 0x138840))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11a804)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xeadce252)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e2844f88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x123816)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc53837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04406)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16224447889) (leaf 0x13683c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x128820)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x10f1ed)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcbd9031e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x420740c815)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1005f93f0)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbcd722e2)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xf25dd256)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12589a)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x154878))) (.fork (.fork (leaf 0x13623445883) (leaf 0x133836)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x116a2b)) (.fork (leaf 0x10f18d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45a839) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdedb624c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc2d7e23c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x610a212422843084)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xf8dea25a)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da39452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1161a7) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1298a2)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd1d9c244)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xda19416825)) (.fork (leaf 0x17e2e45b897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x131832)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x11518f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba354668c5)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x10e1a5) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe3dc024e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc9d8c240)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xff5f725e)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb9d6c236)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1021c434851) (leaf 0xf05d9256)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd8daa248)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x153876))) (.fork (.fork (leaf 0x15226444809) (leaf 0x10a60d264)) (leaf 0x3b83f0700dd1b43506605c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xe0dba372)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1762744d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xc658523e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x1762d459893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfc5f13e0)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb5d64234)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d22c454889) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xecdd2254)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd55a3246)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2dc53837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x10760740c)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 13 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xe65c5388)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a26c4681d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcdd94242)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1025fd260)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13225c4a889) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d88a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf61dc39863) (leaf 0xf45e1258)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdc5b124a)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15587a))) (.fork (.fork (leaf 0x15626c45883) (leaf 0x10ce12422)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12681c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1722844c889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11e80c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x79072)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0xf7de825a)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1111a7) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe7dc838e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd0d9a244)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x103e00260)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11018f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe35bf24e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x120810)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xfedf625e)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb8d6a236)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12b826)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e638c69873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10218428821) (leaf 0xd7da8248)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x15224444809) (leaf 0x109e0c264)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e821) (leaf 0x144681286))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe05b9370)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762744d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11f80e)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfbdf025c)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb4d62234)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x10ea1b)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12a824)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd45a1246)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2dc53897) (leaf 0x151872))) (.fork (.fork (leaf 0x2022043c841) (leaf 0x106e06262)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca38c52865)) (.fork (leaf 0x14224446889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1da3ac668cb)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe5dc4250)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1161ed)) (.fork (leaf 0x1ba2744d895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x121892)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x106a0b) (leaf 0x1308b0)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c64869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5702e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x12c8a8)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xdbdb024a)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x10c611266)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x11518d) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722d454839) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b736c)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c658ab)) (.fork (leaf 0x13e2744d893) (leaf 0x13c848))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc357f2fc)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc56831) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12e8ac)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb2d5e2ba)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x15229c52889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xe9dcc252)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4b88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd259d338)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b837) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x105603262)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x12223c46889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1be35c678c7)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1111f7)) (.fork (leaf 0x1161a5) (leaf 0x148689510))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xe45c124e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x10d19b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcad8e240)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722d459895) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xffdf825e)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbbd702de)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf61d439863) (leaf 0xf15db256)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd9dac248)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x10ae0e264)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1f62f45d89b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12789e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762744d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc758723e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459833) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfcdf23e2)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb6d66234)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10616f) (leaf 0xeddd4254)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e26c4781f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd5da4346)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1328b4)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3a472865)) (.fork (leaf 0x13625449883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1d239c728e3)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xe6dc638a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xced96242)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x102dfe260)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1101e9)) (.fork (leaf 0x1b22644b889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x6604c)) (.fork (leaf 0x1da2b45282d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xf55e3258)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdcdb224a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x10d613424)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc4c839) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdd5b3364)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b22644a889) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc157b2f4)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x73066)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xf75e725a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc738e3)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x10d1a7) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc8250)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x122894)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1035ff3fc)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 23 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe2dbe37a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc8589310)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc59893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xfe5f525e)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb8569236)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xeedd63aa)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x124898)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1528f4))) (.fork (.fork (leaf 0x13224444809) (leaf 0x10960b414)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 2 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a839) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227448821) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe05b924c)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xc4d82302)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11620c05803)) (.fork (leaf 0x16e2d459893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfb5ef3dc)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb4561234)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d22a453889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xeb5cf252)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x114a27)) (.fork (leaf 0x14227c4781f) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x123896)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2022043c871) (leaf 0x106605262)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 5 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a224447889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1a233c668cb)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1288a0)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1121ed)) (.fork (leaf 0x13a26c4a88d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121812)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x130830)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbd5732e4)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12c828)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda19431845) (leaf 0xdb5af24a)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a899) (leaf 0x1548f8))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1338b6)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8d9)) (.fork (leaf 0x11218d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e899) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdf5b724c)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc357f23c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b866))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xf95eb25a)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea39462865)) (.fork (leaf 0x16a2744a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb255d2b8)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1171a7) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xe95cb252)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c336)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x15a29416825)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x150870))) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x1318b2)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d639c71863)) (.fork (leaf 0x11718f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1111a5) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe3dc037e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xca58d240)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xff5f73ec)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xba56d236)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xf0dda256)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd95ab248)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19226444809) (leaf 0x10a60d418)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15629c51883) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12781e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc6d8623e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14c868))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfcdf225c)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744a815) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb6565234)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22e454889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xed5d3254)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be27c4d897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd5da4246)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x132834)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xe6dc6250)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xce595242)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1021e434859) (leaf 0x1025fd3f8)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10e1e9)) (.fork (leaf 0x1422644b889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbf57723a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45288d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xf4de2258)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x142854))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdc5b1360)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45b899) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x10d613266)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x134838))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45a899) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12689c)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11e88c)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xf85e925a)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da39462865)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1131a7) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x129822)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd159b244)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e003fe)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x11218f) (leaf 0x114621440))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f63cc5d8b3)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x144858))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xe35bf37c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x120890)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xfedf63ea)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb956b236)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x12b8a6)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd85a9248)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x19224444809) (leaf 0x109e0c416)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x10e1b9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e821) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe0dba24c)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62744d893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11f88e)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14620c11803)) (.fork (leaf 0x1762d4598a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfbdf03de)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb5563234)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x110a1f)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12a8a4)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e2844f81f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd4da2246)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x107607262)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(bitC h 27 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16224446889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5250)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1181ed)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcd593242)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x101dfc260)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c54869)) (.fork (leaf 0x115197) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11d80a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5a034)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xf3de0258)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xdbdb035e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a839) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19623c45883) (leaf 0x10ce12266)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x202384688a1)) (.fork (leaf 0x13e2444788b) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10e1f5)) (.fork (leaf 0x1822844e891) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdfdb824c)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d638c6586b)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc3d802fe)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xfadee25c)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb355f2bc)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xea5cd252)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de39c678af)) (.fork (leaf 0x1be2844f897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd2d9e33a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc53897) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x105e04262)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224447889) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x112a23)) (.fork (leaf 0x1171a5) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe45c1380)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x10e1ed)) (.fork (leaf 0x1422744d895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcb58f240)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xffdf83ee)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbc5712e0)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x87)) (.fork (leaf 0x1762bc5582b) (leaf 0x149862))) (.fork (.fork (leaf 0xf61d439833) (leaf 0xf1ddc256)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12581a)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x10ae0e41a)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe25bd24e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc758730c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1e62d459893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12f82e)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e2644b893) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11b806)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc568ab) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10a16f) (leaf 0xee5d5254)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xd65a5348)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda19426845)) (.fork (leaf 0x16e29c4b837) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x108e0a264)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 14 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d2394628a5)) (.fork (leaf 0x13625c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc728e3)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe75c7250)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcf597242)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x102dfe3fa)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1161e9)) (.fork (leaf 0x1422644a889) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc05792f0)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x6a054)) (.fork (leaf 0x1da2b44682d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xf5de4258)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f89d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdcdb2362)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc54839) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x10de14266)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x283425e43d592fa06141b9820503ba1bea189c31113c20c4a1e9c7dd0fce25fc12f82a8879f077410243cd93021e8451d879a8343301c0d08c0887971c5c519871486c30d844bf43c993060de413f43bd8eba0802044c08912f211cc4c043bb872a261203fc07f08ba25fa1dcc979123e17821dbc9810d4e1e620afc15f12e90ed6302837287671c64517871c875723f4480827286f320b4417820086e71ca4391820486d71b6c460871486d325f41ff87290e010d9e261897086cb1fb43fb899086bf1ea41af436384d209ac0ff436184c21e041afc7ad04090d76263897086b703b40778202869f246c4c0434d8e7e1d0c100426192fe1df40ee878084bb098412e81fe84cb099c13281fe8697384c711425784ae31aa1a2c25718d10d0612b8c668673095c632432d84ae318a114c22916fd0c5e1148b7c861308a45bd430784522de2182c22916ed08c61188b70860708c45b742f984622db217bc23116d50b961188b68846b08d45a942e3846a2d42170c235169d0b5e11a8b4c859b08d45a542cb80162d0a162c24b15d50b0e1258ae88583092c57342bb84962b9215bc2391591090e1218ab88547090c55b4245848a2aaa128c245155108ce54d825104662a3214fc25115110a6e4b58692852b25ac293429392de11d2147c96f08410a1e4b5840684ff260c48d825b8d52215202ec05d03fd0966071897284af317c0008c6082b7056c4ba425580f601d2126c83110660802123cac1158608fe22d8976847b11c44c04235968e08645a4423196ca2d9c08cc1190a7a260a08cc975023225e429f8982845f2d544e58b5684532dcc10e8b74844f12744bd40db96662cc458289c5160d035e58d80d71639002e0058b2d16362c74083800b0492092c59680db15b62bac57e800b049608e459680db165e2c4c58a8b05160e2be4574825515b1041e57789c315e1036e58e8b1b15a226e4569400b84ae036c1258aed04922b7c1238acf04862afc0838229045e08c411a82270016388470f8a4e8017002c52e4227844e29aa11ac23d14e908c611a8a82845f08c4549422984522a8a083c23f1561036e12582490472090c1228b0116062bbc5788aeb15b62b745688ad315962ae455580db046608bc5458a8d150e29ec0838a7881b72a6c54a8a9701b6093212bc24b049208e458b8b19160a2c1c1298afd15d62b7412acac9158226d45614253960e2c1457789bf15e109461288a77042a29e2128c22f14f5093626c897284972b8410d8ae2849308e41238acc847309241258239046608bc54e8a9f152e2a2c5468a8714f6041453c424b848a2ab2124c2431575091e1238245047e2aba123c243157909165528003154d090e5598217156908fe1148239154108a61188229152108c611a8231150108d611e823514e508f611e823f1c3e3874526423f8016296a11ec22714d108e61148233151d08a6118822914fd08c611a823114e108d611a82391c3a386c52542398016296211ac22714cd08ce114822f14f908a6118822914dd08c611882331c36386452442338016295a118c22714c908be1148a6d045e08c470b8e15148908c60058a52845f089c5304229845208bc70c8e17148d08be0058a548453298c113c96d14bd002e4b48a50801300244fe800a844b00244fd800a844700244fc800a844300244fb800a843f00244f9800a800f00244ed800a800b00144d08006843b00144cf8006843700144ce8006800700144cd8006800300044cc8002843300044cb8002842f00044ca8002842b00044c98002840b25bc4b5898c840725b44b4898a840325ac4b7898883ff25a44b6898683fb002c4b2800883f7258400541f992ba002a0fbc959001507d649a800a83e724c400541f191b2002a0f7c8d5001507b6406800a83d7202c00541e98d76001a0f3c6b9000d079635b800683c71ad400341dd8d66001a0edc6b1000d0766357800683ab1ab400341d38cea000a0e7c671000507363378002838b199c00541c38cca002a0e0c55b000d06fe2ab8006837b155400341b78aa6001a0d8c551000d068e2a68006833f146c001419b8a32000a0ccc489000d061624380068307121400341818906001a0abc47f000d054e23e800682a311ec003414588f2001a0a1c43f000504fe21d8006827710e40034129886a001a093c433000d04962188006824710bc0034121885a001a08fc3f9000504761fb800282370fd4001410987e6000a083c3f1000504161f7800281bb001c1f6800481a7001c1f580048197001c1f480048193001c1f380048137001c1f280048133001c1f18004812f000c1f08000812b000c1ef80008127000c1ee80008123000c1ed8000811f000c1ec8000811b000c1eb8000811700241e9800a80e70ef4004407186ce0022037c1f3000901b60f6800480d707140004069837a0022032c1270009018e091800480c30484002405f823e001202ec1090001016e083800080b3041400040578132001201fc097000900ee0498004807302440024037811e0012019c08d000900c60388000805301bc000402780ba0012012c0570009008e01480008043009c000401f804a000200ec0230001006e002801f000d0066002801d000d005e002801b000d00560028019000d004e0028017000d004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x2241494541823225bc2a041c78002071a300c78112fd087e10f88108bff1c144be45ed8e0625f22f5c219021509c6138897e84eb09d44bf427784ee25fa13dc27b12fd157610e855c8bc3085c03a40cd819a25c2068c0d112e100ae10a802a82c305844ba412b843a04aa0aec15d12e9019e0018066833b06744bc45df8df625f22ebc6fd12f91736112895a8b931c044be45c58f3e26022ddc799130116e647589848b6b23bc4c245b38012258a2b8c8e7130913d62dd897689df23b44c243d191d22612070c0e112e5037e06f897287270e4c4c242e189ea25ca160c217088509162778972834700241e841078222068c0cd829481470b840518b3b167a2ccc59880db020e028c59d80db16622ccc59e8503163a2c84585824515de089c578410792e203d458d8b211616091457780a915e1028e2b882c1163a2c6c08382c1163616cc2b880a3048a2c3457982bb0a7e091c15182510ab20a7c54289a7150d16ce1608b1b0ae225c45838b0b01460912083cb051616041c12240a395de028c57845af9a4e120c694420f92f6286c31742098412083c0ff45a9815a02ac0ff45a192e218dc22c83668b1b25d409c811702b515fe4ba811502ce05922bec973036a013406f457b976616345da40e581ca25ca2acc55915310b061608b2487530ea46f34579875237922b8c2c1164d091e1238ac48a7f14fc56a456b8dfe25f22b4cdc1118a370a2b3cc070bee30222adcd270f5e34a2296c25d057e0aba28ec0050405132e62281bb1885107660a8c17180e30245fd89d917e50b6e669872b19a90b2e2f0897885870a9c4de82b080ab015420e8972856f0dcc296820482c7058c4ba425391ee23d44c8424b856a0b4c158424986ae04c419f41bb92f609240dd865312e9092632b897284730b6416d8973046b11bc277423192fa04a409f86fa845f0a143d7897e845315d42bb820081af25dc2e18a150b7d035628e85ba815f25e429a85f10bc9002e117855b045208c41218b63046a0b0c15b800b047209241258b4316622d14577825301aa2bc45778b3316622b0456180af095e25c206acac915ba035c5788aef16662cc45688ad301aa132c4b940d795d62b645748aff1626035c59442b7856e2be416580db161d0b0e16580db05862c4c595800b1689156e2a78b8a845f2e745cd855b045e2e322adc24316be0c0c18b82e38a9e2e22121c2e30ab60b04595824305862c522adcb4105822c9458d8b1d167e2ccc4e38b308583090c5888b0f04a609161198af4848708cc15b8afa84670b042ad8567048609142ac82328acf091c563455b8a7e2b5a2acc55912e62a5420e8a968ab32a5402a8a968aaf31440038c528aab32340028c8e8aa7326c4be86c71939103620689731aae0b7c6ac440d9aae10346ac43ef9b6e12346dc43a987de378c1d48de087df0fbc4c245519c06089470242c59c16002470642c3856e2bfc162853f04922b6a15bc2c30aa2091c15b45518a7e2b62123cac112ee2b0c123807f12e1153e5c0857912f515364c08c7f0d5632020cbc19712f1151e4bc853b0c9217a229fcad101122b4a29ecb311666144c28682048a6f33346708ce319a6335466389eb197d14be10d82028a5b1a24382452b8be617c41b944518896113c228897112fe0e9c15f81d104e5149e22985c48a4b21d442f45239b360c6c6ce451b823202242ef81968a33145430383d88a2f1dec4bf45158c16183c1b944f9980e30243098976872f0e5c4c244f7930a246c41288e689e7207440f8200898f25cc27984c709e313f410244c5898a25c2275c6d30db2080220fc0a112e5015620f805512e9135617782ed03fd13362068972898f25cc279815109dd130e3be897e896f143c2888990896321a4432886310ce0814284850b132112766cd886b1b39124e1d681df10960c3a246c8a912f906a660381a91811122e28a85171321122622684be877b1d7c1de44879236260a1f7cde11bc60fbc47f897e890b25f41b982050cf61c0a241c7bb0f6a0812240c9cd02c111fe300899088fb0f74473447b8f3a260223cc829104e080223acbb9179d11ce3fd87c888e3118c2f3445d940213e222dc98112361d5c35384558f4628243ce40e781ce25ca220c6a9119e0f2a21fc7a314161e821eac9810d4607343d043cf92e20f3c1ea84bc887b0c844c7443b90b228bc42e42219b9608846e6443985ce0e6a21bcd9b1b3a21d443b820487e72604354891b07e503a64b981b501d110d6074897288670814344878481c725cc4db80e2886323ac51388f0847b0aac4f682a68113022411e8972885f33dc686442d9ac6087c6b244119bda1042215c9ef073110862f5897888330b9c1c943e987d237da208c3e91be909e613c897e881f21944318990881b20144c0440b922e244c4c84407874e0e6a202c85b13050ffe4c1882507f3247429a885487ef251c48b865512c50f3e0c083cf04090fd6246844287e70f743cc43cf92fa0f3c0f286fa84f309dc4f08278879f06041e743f192ea0d5c0af43ef9bc20eb46f143ed92fa1bf451986fa87d71edc4c843e99be2088c6f943e78a7621521f2c5ab0b5208021eec75907b90f8e4a2896287c3066410243d787ae25c21efc983104a09fa1e9c7d507a50f763ab820082cb05944ba43db830606f410243d98e4a1c9c4c843d7897e) (ReplayFast.packedGroup 6 0x11023bec5f308ce179a3bdc98106be081434e86048eeb112c16045e9838206dc2f4413b8d1e175c09d85fe886725fc1b0835f08ae10ca3b9c35f040a1a24305477192e613ec23282e08edb0d0c124476b92fe1a3c48484c28ecf11ac160463f92e21f74200897108b218fc25f43ad92160eb44bf476592e213ec229836688c7118c4bc4763814a029c0ff475f82f605e437547558a6a17a23a6c8bb0e73226c44b470583e626422fec3a70e0905360a389c9029917e61b985fd0bf110ee21d89828e6f20ac4c146d792fe113c484897f0d1e1b5a39ac20506e61a7c38f47338f961f4c207472f902e2064100472d8d0618aa15bc2b712f91c864bf84570b7e0664300446388c617cc38bc421142e179a381c8170e051c3e4338869040908fe11f89708e1b06ec307448192ea12040af4705875a0f42381c68508911c0601780a7025e00aa37fc17b02f207fa37ec1d1038d1bee32386310c1d1be60d7860e822f045c2f546f782ce05ac10146f182d60522377c49f05810b4616887df12fd1bae108821303fd1b864108823040117e61ec85f906e51b6e41086d98d4618aa348c69112f91b5e4bf87cf0985157e2af897a8d7b35f46c743099ae6353c18446bb9a5634f235ccd011a391a566808d168cf333646774667853e330a331ccaf1985154e6578cc88997132c2a9465b981a308232bcc0d184d194e29f8bf68ca32f845fb45c397c22ff2292c525179d0b361668baa8b832e445d54559859a2e922abcb91174915562a6865b1a5915362a686571a3115362a686531a051536196865119e10cb616b855719b50b5e14f855519890a7e2a6829f05ae0cb463a454d8a9a32c214fc559053e170c61c45598aa2170461145518a9e1564607454f8a7e15445fc453f8a7e153c5f1453f8a4a14fc5e8459f80021a9438f86e50cf11496182852517750c161668305174d095610b800f04ca0952166c2e5059a2e4a1fac7590896085c2cf846b07e9152e331854a88ef202423b4429901210a22a2c92f0a8910964ab84248c2f2554487452992aa21ea266c9550d290fbe4aa86168753255429442338466199a123c2331642091c2668b3885cb08cc17283ef1645088611083a88cc30884330465d8cba198235bcd991b511ad66cb8da88d6736646d346b19b2e369a357cd791b111ab66bc8d868d57351c1a046999a4a34e234bcd231a711a4e6928d368d0f348c69b467f99ee343a33ecccf19c919de6688ce48ceb33446734673860e32ea12bcc2d04ad19c661782568cdf301460c466d98063062335cc051835002e0058bc68cd3002c5e2466796420b92119c66704662bda333caf316190b166fd82c4862f37e416243039bf637fa171cdf91bfd028e0518bae84a3028c5d6400b8146002c5d8424384a22e52051c66705c60c5c18180a304862d82333c251173119961288b96858b37f416243e99bde0fa21d4cddf075119866ee83a88af3376c2bc465f9bb215e2110cdb5044119766d98220896f36c425b442d9b5e12da1a2cdad06890d066aa83408673354c19c440d9aa210b42068d5c885b10b46b4465b9a2a195e67f865399da194666b8557998215562a68cac860f31f418342f998f60be217bcc7705ed154e63982d68a9b0cb42a9855518e2153464145558aaa32422a9c553193d095e6208256857730fc15d42a398760a8a265cc37053d0cb62e1832d0aae30d42658c468aaf155c62a45c3983e1706605855997ea15465ef854f979a14fe5db852597460c161668b8e85cb2cdc12342cd899a149418282e516b22cd416645258a9e2e0a266cb1f07df2bcc5844219950e08621a5ca8504310b161a582c50aa23822162c2c51c210d2e1a583ef0aa2381a1f7c2c51c1d08861108dc907de36fa110c2211ba512de25b8dc707de36f225bc2211ba10d161a28dc507de36ea1a2c2211b9d0d061a0840d1ac10d062168d6c86730ce42068d5e867310b46b54309861210346ad4309885a359a183c3070612153464543098aaa3262183c553194d0be617c83070a9a3222183c555192d0be62a98ca485ef0bdc17c854d190d0be62aa8c9485ef154c65142d785ae0bdc2a68c8485ef155464942d78aa6328212bc25705ae132c62742d78aae317215dc3450576132c62642bb8aae316a151c3410546132c62542a38aae316214fc339053e132c624429f8aae315a128c2510612028c5ae82f884a3153c5c34247848e0c1c17b82d716b5091e2a78b8484330aec29f82470546094414f8558827320044c0410b843204e408b810a8963260c34f85248893000436886a50cf1110e10b844908850b7e25882df099912c63e082ac88a309a42284075842e02740438074887326141d3843887c7218c43284b70961002600483e2891325c424a848887ef00241fb44c192e21304502835c873325dc2e18a070b810e564c2839913e20e52071c0e301cd0e461c8898487370e6c4c245e98bd225e22f2c5e512f116fe2df89768b7b16f44bb463d8b8625da2f3c5e712f1178e2f189788c5f001c335427384e625fa315c0010cf118a642b89828c4b217c4c1461d90b2260a111c2231275186e00286bc8c3321544c143c790ba260a112c225078d033e0678970897f12fc4b844bd897a25c2309c4c112e1183e317897a8c171e0c4bf46078f362602302c7a31301180e3bf897e8527))) (q (ReplayFast.packedGroup 6 0xaca113c093011e158a054c0a9044e25c2073c97301ca26ac07346ab8d561ab2496ccab196524ae04f812f101924a624e898292470c1429284750fc62e7a488c9111302156c4bf491992e603944d68434922f34bc489c85b1a7e103207bc0f70a0625ca488cd27051634a2487c01b00322ccc59880ff01ee25c441d8972921710dc4c144f389e61a14315490185b625f247fccd313d6335235dc6bb061123e64c7835302da057a478c6dd045123be25484a708f123b6361848d112d0dae354836a91d703d42868970875b0eb44bb48e98b2611b43ba425b9182096a24bc4970896164c46a40cf819e25c2473c34d0efd1b1e363897c91cb25e45f8856711c72fec608472d92e22c1c39648dd9b4610b246dc0330ded236612686dd0c55169e0d481a1131d0ee64bc846d0b4e0ee246bc74f0ea6080246ac75308da0b0220ecc17083a2fc45fd443d9b363674291843c91a7301c3068c0887c306c42f383e108f521b61bc886c813b027404f81fe913b0c8c4c1820310ea2272468cd331b46350c6c98339119b21646c148ab8c7222ac2e648c98952129c10048c592fe075c45748b781be26ec07048b5811216ea459c7f50b7522c62d2891f11e522be4bf827b136609d2456c64b0595012602480e2847f18dc22c84be80ff01fc11f48a98b3623f447948a58b4a247447948a18b3625da44ec00304092266353862a911f011c426488d91f623ca444c69b040922164ba81611356058a43ec8cf04fd1b26364862a90f72054436c91b11e521ae40a885e8c77083c30781bb02c903364b8863b006a0332019c2590066037a42fc91b07ba23ca27dccbf19ba337c16d8cab0cc51286250876682ef24742b8417597662ed40ba8177040513c627d84f081e303c4079898e8fd701bc1014419930a0e9c20c472d81b60b944088b1a84bb09743cf46e18dc21cb23dec7db0fca26423dbc1df0d8a18aa1a5c34b0fd5090e2b48ba112ea2e343f1824317522ef23cac34b0f291aae3db86aa86131ef43db8308868b0d2c1a2440d8f6e1032332c5690cc9132e3da84ca853f15a43da8219053e332217bc7b505ed0be63da82f88ce71ed433942518ad2094242ec56904850b3610c85690599028e2b480a285af15a43da821905ad199e10c85690f6a199a329c5690432194a2a7c5690432153a2a6c2190f6a15a42a6432d843215a43da832d19dd156610c85690ab1154610c85690aa23082292c56904321492182c56904320c12172c56904320b9206dc5690432036a29fc569043214fc5fe465d86961972110c34b044119861a58660896f0d2c25b442d869610b2357c7bd0d5d1ab63de86ac86731edc19c43418f6e35241a0485b8f7a35d242cc7bd1aed215e24a849904011a463f285cc83bf1a440ef897e90ab125424c824c90a310745ed8be48c1b18443068204909f25dc2c785f301ad03464c182050e1e1a7c20240cf81a2268c06746038d4a1f5a300c603145218022dcc8f90b7101b60368202909b05744e881649093106c467871480ff01fc4bb4847930a169448f8570907f119c23d483d92fe0afc13c483b9666140c59848398fea1f2241bccc7195232ca41ac34b1b2a16f435b8661085a20861f4865f08222082419c5e3143e0b2a417c13905be0ac405286ea8d8b1afc36282008fd3227c44b466982721fd411e400b8ad219a400587e3173d002e128800a8f7b35bc39b8d708ad32d540888b56869715a44c1421992fa08643f4897108060d2a3dac7b50f7a25fa3dbcd4d1a96208c3db897c90471f9c4b848219c020b123b9c77312fd207e47288e30c310116022802d0055206648e882511e51a6e33d869b0c55204659980f51661200640083c6901f01343fd89728ac7158c10040b7818202dc139477d8efa25e2027c04f101907560f281d50c092036017802a848b0b8409182449017280c309450189fe14044c844c392fe1a4422c84c2898f25cc1028413098d010e0168043005507c64c188b903e218920edc56b03b6175a0dec4f5037a16fa3f3c7e712f92026037828b0405201635282009003076430c469d873e0e72345c97d06e6081434585fe8107020c4bc45b9902a16e2041c91d020501de04180768013246400441538b761a74302815304091fde23785ba8fd7365435b87950b7b36946c58d90848f25dc2f98457048d11c66828d1b1a5d091e4bb85bd142616fa119c97906e614ac23840db8466036c12347e9869600f410c47e3976605bc5da47e184061bdc01a814c882b1ca420a445588aa26023efc2e3062d1f665ee8be48363179c0d882ca8013231c00447d78d0218aa3e9c20d040e07fa3e6c719145a1c6a3e1c4130e311efe67e8d048f7b31b40ef8c6e8b8b17144c047b79a960b446a647b598da1a4463747af8c0a054c2dd47ab980e183460445f58bde17d2081c9790be21d5207fcb33166203fc08182028beb17d44c847a99a3e34ca03bc0770bc11e8e16c89728ef70144380469d93021a7430281e50e3d17163bd835f0b891e861b982050d3a1c7a3bdc9811416119c3bd479f857e0aa23cecd931b451e6e16c82c28f331aa4460871e8f2f08bc10147958cba10b41f4865f05c6104418b478f8476090416147858be608123c0c2ad13ce0aa220ac781145a1054464871a8f0715ac51485c88f03105446487188eff113c16044418836) (q (ReplayFast.packedGroup 6 0x153a2a6c263138a26b40d7854c8ab326b42ac4551935a27142a84525935a27142924305935a0c1206dc9ad01b511d64e284748a7f27144d6853e801727140058bd717dd0fa64e883e888232744208476b84c633ca390c9c517a914664e28bd289eb098c67a44c78fba100c25f445d8d3e1cd4500871a86eb1174170426184c2260439f874304510cde3ff84130f410cce23c85390c310ca63ff84170e2909864ef89f31302277c4c2833106520cd419b895d112a25f43ee826106620ca419a8333049215b44ba4261898e25dc31b845913d227ac12f82690ed625ac1308375075a240c483830d021a0d8c3b1880d00aa1f341da87fd07961aa44c1437592ee097c3b581bd09ea1c841b0811106e6105418687cd12ea0dd402a81170a310986194833112ee116431b87dd04be1dac19a833712ba09842478767045109864b98261075a0c3408683630ada1f744ba83a50806122411449f392f226044bb85750452215c47449ef9306249440989938d52189228cc70106c50ed628c83b507b10106020802a84c306f4130872106c20dcc1fe89930f9927ae4c28331066a0ccc4ae89a513061aa44f683ad037a1c844f58373138e0b0a4f5c1bd04c21c841b0837307fa27aa4f6c9850736275c1c949eb93261c6a4f4c5990451279624784f10991278e4b982d9054d0d860de836087b709841ed49c18552270415847858be21e124f0c08501c117ae08685ea8e0b249438249df9122260c301897c92d716fc1cc83ad12d5277608884f493b716a415344c78fa2254c24d8838865b25cc24787ff0ee2131a16bc9c504c626b416b867913aa0cb2410c9d10cc220824ecc9c5135a15643f184748caf195c15149d591fe32fa4e8c981130637a44938dea84c733a41318ce913021d14675426392fe098c675441d980210724e6c45307b61e8a4e5c985129e20942da44ef874e26141d685fd148613ba3d1c36713fe0d722fbc0a9091e1e8c11e42318bee069c4bc413f92fa08c409f8a350bd9271e09c871e8ae715cc099897487b713d41ed85be822f043408b468992fe1a244d349c5979216745e5485192f22fcc5ff8850938726141d3825f072510664c283c304be10621cbc985072e0e424dfc0f901c126f64668d928cb7196c26549bb8d3e1c6a4dccc07034a30224dbc2af13d20ab2155c2d901420aaa4dac2d901420aba4d9c9ad12e62c7440883049363080446b862a88ab13ac3e6429388aa0a4c23d472d8faa1f9c15842e5935a0b9439649ad95de02a4578498797ce2fec4c3459d8b3a25ea4d5c07f06cd26a63218cca934f25fc3ee84590a2d26961d382e70832275c1cd46c98e9e1b224d0c2bf01420ab24cfc3c308311b3e36586cf04010e5e4fa8396933b165c2cc820085cb0b9406d883b1639266e23787a4826f101451883c6826b04dc09a8362841f25ec31b820e92570a8c6088c2485770434186403f84e600fc13d42a3835e0a8a12bc1af0cd6300412b8c150ce630a433e82bb085e190c3438ccb0d5633843588cf512561e52265c1af099526660d782ba8ce306bc3384997835e095a16bc1af05ad199e0d78666865b06bc1964995904a230444b49938b7e13d425e812307b50e96056804d00550e861d083a5128526361d28224931726144a887510ae11f6660a841d0ace1f62306c60d12ed26264c0892508da24ca3d5c7ab12ed1cee669873b19a9261e6098bdb0ca125be4c18619147a18a235ecd9f1b4212746bd86bc92db366c6ce887712bd25ae088830c92d30324069877292cf25444524919810a2462221c46108852596253822892c70eb41d385b490b314242878436835f30cc0d78c308147216405189611751028e0518bc092c32ecc5da8ba113aa2e7a4afcd9b0c0236724aec8c11305256e4bb859b11fa1164088863709e91e7e1e1850784be1e7a282c5050a0e08124acc48f12e5255e09b804e92ab027412a459d8b3a25da4a2c49f094608024a1c16d02d2263a226c44d058124ce4c085bb1472181a495cd091b46347c6c9890d9a6624bc46648e7971a17045de8bbf0fc62e7c2ab48c385b21f4c11e47b193021d5c1db475b9a5e34c42ad8d130d290fae3d883ea8e0b260c29d88c30c311abe35489808d5b1d6c4c0466f9b3e12da335c66f0cd6301c6048bff17e627645f841578c26055c25f41f983f21c121a0c3410d5d0bde1a086ac85470a8c17b425184a22f0242cc0a317851abe42c86ae881b21646c24307881a34ac6a042f985f21ed41838cbc90b70be465c464385f232da206c40d10b50ce66a28338835f25dc32181af12e113ce04a84f2913b024c473482b812e20c43db897c8dc3025437047218e4225da12dc7dd1265033612d8982813f18dc066404f813e013a301c6bf0c051bee37d897a8db71d5c36d444f8b32113c3774407904a2614415840684ab003412a484d875a24323c1c04d125512863a984a08c030c9444e45938c0225fa22fc84d12e9111e2c9844708be0b02004c7fd00111d1e3c1897c8e071d1c381429b83be0a6a2e0c6650b8124ee4b9808501c920ce41989788dbf1b7c36e820083b7229c0ed493991fa13ba49bc91f09dd24ce22c8932926b0ff42f649338d1e24243c3443f887e2602498c68f12f916e64c28741123616e2497cd430671173648385cc844f089c100456385d20bac0ff42b385b2) (ReplayFast.packedGroup 6 0x1aa44b74a359a4234ca4e8c7cd02421d1a4cbc55305b628b24adc95b0619255624a89d091b3003c00889548ce3024404a88d885f319c417c467f932e0be2339c6710ce50fa64cb867286070fa418142e387d20b8a27ac4f50cfd28c627a8d0a8e4313d4684425184a21c82051c0a30e41266661589988a332efc28c49f593ea26124d2ca3513090ade15b897c933f291c4bd46d981521b624b4c74104da267a44eca3112f520ae522897a8d0b1cfc34245f7893617da263c4c712e1203e4d289848f6f03744b444f3812213ca3d1c08d11391b8604a882a8d3f025404b87b68b97024437042958d3e25ea08bc2eb022d08961df8224827f172c4bd41378f4625c2094c13713050086094813e803f007c09c8021101e08f2088c1110529190601a80ef02d6011c03344cb8c82132a18fc31d063e0d6a3e8c4790fa1297e2b18a3494bb097c4d048698f9e20e228ac97301e214544c7404992e603bc02445398a7221a2282cb331662141407f48ad84be0afc3c047b58f6a3672434c97908de22b233cc6630cf2341a0f0c98310d214c409b41c783c2071a52dc7cd0f32015409c80de94b3260c29c889494af04e43cc4a55825e04b40ff45518aa2132a4f0c31f063a080a2aec55d1b3524f64378d9c81ef25cc07b89e084d73074151419d92f22494324893c832f09ac52a4037832e00dc0ce4a5586c6158c08b498788da11e232bcc110cad15e62bc898694a7344412b4a519a22346a30dc35f0e1e186c102423f847e25c251ac3a704ca27b22efc5ed146a177a527c70f0c4916464bc85390b221792526c563072528666998a1894571fd43cc43298d520ca2304c11b040113e66038c0909f218224e4c43d04ad1f4636789eb040117363ee88a30b991b7e2b189ec84b70d7c12d447588ea170a320cbdb0aa1173632085cc8d1b1f4424886de868b10b41a2461b8d421a3430d465992f224942378659127b14ec41942fb85f60bfc0a4c14b13460522121c2430a31239e47385188ed7337c3b5469f891e192c51845798d3e3042208c93d1146190434843a3966603e4598434996662cc451580fe868b08841a283e90af20c0c20882c4861f0c544e4830e858f191c2e5422586920e8c16381ad0449292e17585630fa61c02524c0ef02d6019a523c49b1489200659880fd81f603f21edc3ad074e0f6a2e5ca1d0c1d171e3c285cb0b8e2002522ca1d146126b628087a28d3f159c5f9452f9b36367421b8325064614ba282c0050a0907664c1869f03b218920d2c1a51359219e4c188670d3e189208bc12d022d290e0da80de81a3037406480d301a114761918314834f301c60488d3034e069428e4a119b2620d435b8d7f1af612745084a3d925e233441a49fd82d227f251bc40d1b250a3e02a828e93eb158c4e14311862227d418549df93be12fa300c8770c0128a64ba8ba10fc6153a47fcb8d12ea2e843f18a2889f71dac47f84fa83cf331c51641d983ce0762519cc29133128c62c786370c1d28be5de8518945b33743b540c5818a03aa515c21d0a0928a62ab8474856f1f7415b4a03943a225a2f8c6c3140515765038d9c8a4314d443485210be21572513c6991a661aac50cc92f0f3904ae670868709ea1aac68486b11a3e2862039c0730255288e23a8be694431bdc0b247e98fd2225c246830c943f11d43284a1b8ca2196a205c40b11e528664688794942b15b44bd4a13919a375c50942a3984a0a8a509cd931423368c216882081fb03f44c74a0d90261fa2504c48d112d1e7635888cd0f3a1e52503c323064a080a15bc373056d28161fe856a9407204c4608a1d0fd1241e4a984a50ff6241a4fec1ab028d27ee41386028a2b06cc12c44258f060d8a08bc179022d0ed628a83b48813109420449f99b360c946ce49078f9e1b343e44903920e240c4c8446b8402113e235844e93ef20944a7891b115127ce331867893d71a0444c45938f5a164a45bc8b712e50ca627583288a9b261412f89a48463301c1188c08835f06bc2a68d130ab61aea2b4cd8b1b020c246c8856893d3022449945699b4a15a24eec31506220eb44ee46098c1226424f1c97b133a083a28bc68f0a2d20fe4c087ad107d27462d189d09247285c49149df82520d9a06ac4591212035244ac89513052746236844c8db3123c24d89e28d0b1a1436c466f8d62233433749c5896e20824d6c231040525ae4bd894f041d200e40185b292470324069843a8cdf364c6bf8da31b2219bc41041d983b21af236fc6df0ff21f2221dc9830e1e189421d869f0a6a081244ac92501990ade3a383fd056d217e47e89768d3b1e8c4be445d88ba0812020c3af0d3900b601680408ccf199c33c47df824612f23dac86f10e62642199c98306660802382c70513051af638d8a010e3d15562aa89808cbf21d4102426184c225ea2aac6a90aa9174e40980cc8b9f174c2e786188ad312dc330865f07d210443ef455593021ffc237892512650c264c18d8b1b221af2131c65f082109864c0897704c2166c47e894f112215dc2ba885f130508664e289ad124506be13189ad138a06bc18487b5043215a42aa8d3c84af098c4e88256869727441a5483593a220d23cac9d10f2919e61318678853f27144d681af053d19fe131867e885f098c21742cd935a0b32333c9ad138a199a329c9ad138a194a2a7c9ad138a)))) (q (q (ReplayFast.packedGroup 6 0x100c2f64a7790b21ed24ffc59b0c6e1c32403c25f05650fde46583f6884325c41ad84210405007e02a801f0e2917fe225813687ef201c1fb43c792fa27fc2ff41bf837e0f1a407c9850786203a512c10f02ce0522021c04303fd249e4c283dd09ed0c2e4c189271301017e512805f0615274e31b897a84a309445d980a310ba2e344e98bb4895702a4255428792e200f4143406d80da25c251dc50315111a3639e868c8d5f15b44bd469d8d3a25c22bcc2d902721abc1e545258a4a15e250dc22912f527de53d897a93d7025454a4955943625ea49aca7712f9107e3fa841e8653023419445fb811a08a20fec1fd0bf50fe61fc898291732a844ba4869902e2b123cbc93512f907060db81c08b1b16344ba42cf8e7a21a211ac23512e506b616781ac8b27164c4bf473f8ada25ea2dac73f13d510ae3a089f687232614215839087a326142da8a3b07a110c6218898484cf099c5674177837605da3bdc20d0ef51d2e3a58a90882323dc208475d8e862552227c743089d19c63ae867085bf0b2416f47398f2e349a23ecac7156d11860488097130a246c23e4175802e004c0ba440b91721ce2035c6f702910176129840a804701ac011805c888b11142304a47948e25f2551caa313091fde4c089250fed181610e85ae848b0914102434f869e18124b5c97b0b3625aa3cfc6eb0f3d2b661e189c585ce1db2184cd8b1b020c246c88da5138918260cf86088fd70af415a8942883f04e43ff841f136d055e37683730dd2055a3cbcd2912221e5a180c59b11f616d217fc301021e0bfc457803f0fd52b5e4b982d900a600ca036c97f057e01ec56a80cf04ee015c0364ad592fe0afc03d827293ff27fc2e4432991820ca2543ca8712f52a6616c8a98939f161c0aec9cf02b92b4e4c0892508ce24ca3a3c7cd020a1d1a568c6370c260d9c1fe84530e1d28fe15f89b4926f26144a88751126e28fc4234acf80f601d2566c9790bea163c38b4acb9a421a6435586b10cba0b14131842d1593368c6c988cd125e13065288d3486bb13041ae861300fe0b241394ac7945e15ec473456f8ade25ea3dcc7b30f722642562c683113115e62bc82a2911b22d421a44498b3622321dec4a9094e0de410083bd08912b0e4b881670dee0d6c210c07d019d0826104842095830d0c15d4abf80f6033a55ec1bb0df12ae647d8ab89577094c4794ab98ea221ea318c97b0c62191430743459b1636046c883091b4a0d1255bc66512ea2e845d485e4956b2f944288c010fb1248e4c188cf12452ace3fa86d50d521c52558c0a9054d1e1e22c87dd0f0d2abe09c87f90559052e24688a7029515e61728665175228bc5f3853f0af225da556cda3155710b42d242b3857e0aca554c599058124d63948934954f2fcc2a847b58f6a366a521c973010e290a16ac2dd05aa250a552c08901c127ce0eb86f6904725cc58e88110ab120864b887dd091117ee2fd85f8899f04e404484cf12e6028407a80e68daf32a44f945a58cc220841318a9305c5118623082c089cb25fc3a486d685930b2441141778112139406f4063930a16940bb405f80be018c4424aa38b4a15c24a6c985129a1d4427b4a9f8d86230454f498b930a246c4c54aa182d6012c2404a9f8d521ffc38a4a9d92fa1b0c24683431329088e129822292af082c2fb46d18da22322434c6c110d11f463f389c08f370f0c3cd4319869a1f42141c319063a03c213ec28304f9161e0dd85868bd32484401442192ae07fa0e0c1c1084217a2154c763055116360da858c953723f4219413b827625f241fc981124a20fa544c97301ee2a2249bc9850b4a24da54cc5a9055d24e64c2859b127105c60b8898e8447088c4c8446b869a11aa512c06100ca22122c3c1190b0e056a2f2c7e3145d178e2f185e5144a25e23cdc20b0f3504060808066952f2f9447182a2846b192c11a4a9586f2226248cc97301da246249ec93d1b35276e16c89da93272f6c5f2899312ed2a4e1e2894f13092a464168602927725cc076893a951f30444cc49e196662cc407c89e0951b036c1728b1d052a2c1a4f0c90f13c2200250bc625142e101229cc979124a14e2531c64314c52a2e4b883fd09fa184a1fdc97109320fea544c0f904052a1e247882a8e2f1c5c4bc4a8587fa184a4d9c971160e26ca51cc0151509269e51c89a6950b004c00b87e09507338427a4a818cb6159c4bb4a7d92ee194c53e4a7f85b632aa53ec5670cb524c649885d693e732fc16d89f294f7215c41542b985720b5415648e597ca239250dc857041d0c0e5f88a1b12f10b1618182c4837b06f44bb4a79875a23f44f64a778e521f3453ac1210bd920064008b3288831ffc22045939212164a424c6a90ffe2122539c37308b9164e22b859288e712942394a7186e61cd420983b294df34bc19c42b381420aca505c85b19952636698833880eb05ec03a41bd88b218dc0de41ad835a2632210ca0b084129b6599848b1661264e2e18578862f260c48d899285c70b8c18b4923930614ec52240d19306248c0684a6b8a6618a2534c8e505450fee4b887dd07f608fa533c737138503564bb85970c6e035240ec81d0d09299606d855694c7332c530cce10e411dae68886948e77021c2f04425814210941544663945a1dac39d866311a6196a50dc97717b6159c50d4a479952265a522c983124a) (q (ReplayFast.packedGroup 6 0x8a2241c57504010a6e57580a90d8e141c366897c83ab0034007826515d6085c4c087550152120c006800f15d6260414d81d5085625da0eac2171302075425484ab001a003c13283a703be2b52255c5510451120e4b984a5115a0afc55788c104521a9426d87b0853702a425284df09ba0974456836a83ab099c4bc894f09062094575821713021d5405488ad14ba04e411489950d4a2a843cc85510eae210c25581d50dca0a6c26684ac890701ec006800f04ca2bac10b89810eaa02a424d848f093209744b986c714ba08a435281390aa21d5c1a7848303be1dbc1bb8ad48bbf177c4be4aeb930225dc2158371070e26044be86c3023e2b540ef82170aa208a226dc4db09b21c524f9c10d025a0aec4f9814895bf0efc15e82ac957f1adc1a249eb841a1f4c2b182ba93a301fc25e47c585921f14156499b944a0d6a452c3a70a3a285a421c62b108622924adc8c10c31205e192895d142d124e18f84928f57129c25483790f56260c4778a588f571fd43a8859f1191068e1aa81a28eb71ae43ad475592362602279c229132a13cc370848d12b507f61b981fd0ea917f65d082510016090c5f5866b160e0b9447f8be7083a28cc17c867d09ea3384665885b13260a8a28bc9090a2d154604b83dd13d5073e0e781cd0fae1a0c4bf85fd1581141632d85510f5614123b5ccfd0d721daa342c9710ec62afa0e9c8170d0a074c301484f909e1c52010c97d07fa008425e446392f2163c325846292971f8c4ba44fb89f628b249cc97d0e52274245ac975128604c444248498d8625f2417c92513351e5e3ee879690170b243ee882f12e1120e05588b50bc1009e0138003101110c61d683a7086109de13b82750592077c2f6402789062602012c027004a117a262c80b09891836363820b10910e46185891b0721037606e860c919726143a0893882bb05740ad45e9919619544a585e8955b233456f4a979b262ab2434c6cb10d129ee57b898293730b243c049b18122023411448e783be29ea08ac11512e9236e35389b08c0b181439c48b39372349a33bc9810d5222ca33ac2bf0551193e33a867713aa332a027c04f1636036c4738b0111fe15b44bd44ed97b62ad2199c6c313061aa42da833282ff1d7418c404f809e2c7406d88e712f62c042b688fe818b061c0c580de809f013c58382e511ce2c0447f856d12f5013e027897b0c96123c2ce89770c6e04fa027c97b11b6013c4bd848f12ee18dc2ce864f027d013e4bc824311fe13b42ce817912ee25d41728b05026630741518bdb17ca05fc0da897b152e014c027826b000203141148aeb130103161b180a105b203144da44ed930625dc4bd848f0c6e2304276897c91b72c042b682428aaf0b942ab471984be2bfa276c97b0b3a04fc361864f09da13a412187c30e32236c39188d2952f05e40bd87d28bf316741e2860e88ff0efc1e0898e83fb1c9c39281fd08fe17e2345c68b12f90846108821304d5281636187a08d170dcc502868a8257190c33e8ccb085e04aa472c53911ad236e5f98bdb183a2a5a0a3c03f04e61bdc063814684d72394135415582aa236a472c6ff11c92c0e5d48a2e91c73074519417f831605fc5f98c0711c52c064c98c1d05452bfe3e98a3e95fb01ec2f04aa392361d044794a41930a253c5514595874e26144bb8595104a019230ec9830c3a290431441db92fa10040ed4afb92f6192c09f46638aa6198a572c62f0f7119465ff8c1483cf32fc16d81e6860732cc5f8897717b60c0c32885530cc72b943314af988b21322278c4f115d92bde3878a1695171ef45454af591821b545014a0d8d9a2832579c6f702c5045608a816702c50ece20983b285c325cc23282e115e306143034aed8c6e2bb2564c9971a0907264b9846f0c960722427c1270e3d091631b884e83932b243fc8183048906c64bc864b08de06c20e3c1c9038d0cce492875d0665200e4908655117e200a40dc81b130926e63dc8d2889fb13f41fe835c8a0b26e42824aef905a1a9434f4aed88a604da4dfc973008e26fa0b9c173131d0f463ac876680cb0eb41d383d080c30194030816295d7112c25041cb8396071a574c3a7140e1474189810f040514760eb851c95cf15944bd4ae593aa28b2571ca6b0cb5262e4c589828e63331c516873119a9170e5ed897717f6170c5f98ae1951a23fa535c23114d52b7e6c986b315591fee09c87fb136d2b76185891b072d29ae2b388d312f2000c4dc82028f4b21dc53545b5904e16d22b0c4670f5a1e9222ecab70ac2239a119c463020608cc22e49af93062494354862882c725d40b189af02c91b7641386dd112d2b264b9846f0ff2192c25282e0942f285c4c1431f863e03c2472c97717b6239240dc81b1591219e4c188c110cd2b6e2d780030e7122c61ee88b0959f1df41b9425b869a096a564c8fb07a1108615f8420918f01e404085e0917722ec46385f48f07084c3c1435186a20d544c7484f92ee114c42743b38e520eca563cb3314762cc23e1c7290f8524c64be87cf126109c64ba812f036a01342bf422f83ae08bc1384ac59306230418b47d78d8a1f5a3cacd051a421a6435586b115921e52550c091011a08a2398ca2d0cc61cc46694a9586e61c3c29a8860952328b46828aca9513244c3b5c76b1a6120761e3845306e502d6369881c816302c405a827294f7) (ReplayFast.packedGroup 6 0x9fe3698898845f04843ef41fd940e2b120eac975037604644e7414382862a4c00689710936123c24a849906f22c1417289810eaa02a431386210ada15cc2b282290aea117447f8b8d0eae0754454897683ab25cc4ba89810eae1a9c0008c1d07860dc41c1838705b2344467e897d0d9e21a434d889903be0c3c0ea829104f600fc0a7800f0381075618782e50cca028c5f58be7083a002c3358a3305f225cc16c8ca90c86193c2178d7b12ea1f8c5d08dab163a34ec4bb8bdb13260a8c65985370e42347c34c86ab03aa25cc4ba8053001e06d408b803303fe23040228a070c4907564bc8bf10606040c2b388171a0a14f456d82d71a36130411741c1822e1f4a0a7c06f130225e440b820300060f84233820512f2070429a861c828700344b884951302050c3ab82288287189c3aa800d12e2125424c83790c5a23cc1d68c1d0c42126c247897305b22c1417286650146002c58e8d3b1a222604054856d0aca08a42ba845d028625d45d088ff171a00043538beb071a0e3c4248b010fc62f9c33582a711321074105820d12fa32a40ef86830cf628cc6d586ff063219cc3218cb3061e35ec4bb8bdb12f22fc4181810319fa193c29b88170ace341429e842f0e422b6c16b8d1b0d0e347c34a876b1a6a1aac35d83070672360420681d48287189c3aa800d12e2125424c83790c5a23cc1d68c1d0c42126c247897305b22c1417286650146002c58e8d3b1a222604054856d0aca08a422e8975174223fc5c686a717d61f8c5f3866b083a28cc17c897717b6264c47e88fb054625fc67e8d7b10b608f44ab825f0c9e1b1c6d5897d195210bc34d88991966077c29b87211a3e1a643558143001e231c4bc8bf106061df4081896d0ace341429e82d709821a543b5892f122623346bf86b31b2a0d1435d8adb021e205c54e831082872a744f5412d91821c7a084c5bb0212054a08fc9810d5220b430186bf12fe19a40a9410982861b12006c575025a0f0c4c08109025a0f0c4c081fd001a04e43ff897314ba25fc215897682131ab43a887570e820f744a2897f021223044b989a10af225f2006c57513021aa43aa85bb028613ac4c086a90eaa16ec09682e7118215d41e1800d129e047c0a7827f0576082c3b642bb8286136c38a897302121e0c10080010dc22b040ff427f8ada25d212ec625036e09fa104c0910da615420fec12d0aea0b9c4c0800d0eaa254425284a709521fd446486d1077a25cc1bc800103be07f42cd897683fb0ddc436884b04ba0d0c46081df13021aa41d6884b0576256c10481fc84bb2b044ba878303fd07f62998153909e054a08fc81513021d5408f857507ba11244bb412d825a15b44ba412d8aca253c4c0812d0d8625f2096c575132a2a841ee8627075615cc4be89810aea2a841ee825d12e620943aa82cb07060e341be80cd12ee10ac4bf812d036a146c33b834f07e504b64c0842b12fe253c0968995104a1d5446086270aea2a841ee88f303ee188400486a904ba25cc4bc877d0f5607f44e38a5c859720943aa894f025a230431389810aea2a841ee88f3153a2894354825d12e602a41f281b508b6253c54e882501de03b4165885f12fd116e1328055008e0f2c09c893b0596217c4bf43e5929e04b4412874d132a1d544608627130215d455083dd11e607dc3108009153a1aa412e80a912f20f944a788250eaa189c4c0857515420f7442f88f287cb25fc1f281390f321ebc0fe43e592f226043548973114a0d6c073808907e61fc456689768773253c41289810eaa15d455083dd089225da1d5c84510f50d3e09c8a5c85972ba4562426584b204e4446412d84ba25cc4a78825001a26043aa80a904ca014c2ba85650c4e047c310857307ba23cc1d683ab069e0b641128a4b12fa0f9438c88ad025a045c086838907820d1c36185eb02320ee416582010112154424980e687cb26044bf842b12ed0d3e1d589810aea047c1ee85650ae61884313826504ba00343aa80a9094e23c446483e513021a9c33881df104a253c47983ad0eee25dc1a7897300a6292a1a7c30f08b625cc0298825130201bc23f882502720d3c3d7828b0c022574312447f92ba280c246899b01c6039c3be86250072180222dc25f115d0f964bf842b12ed0eae4128755129e26042ba811f07ba11244bb414f929e20944508376825b25cc0298a4b0e3222b4096810d13e60e242f58149029e2b5a1bbc3ad12c62a8c4bf429b95022a9a132c56d12e909764be84a3093e15d4100845b000226041ee84a5129e200c412800d0eaa02a418c86cf0ada21a44bf8565081615444ba825f057e077c1d388af007e0a043d9828912ee166c4798253000e0974456877b070611fc0ff834713e509764c08a9f0ffe13641f9422f9a5e1a5449789130d7623346bf81d59b2a2afa006c00d12fe26042158976801f25cc0298a42801b01ec006800f04ca2bac4c0875501520a6c0ea822f13020ddc57581390fea2972117c9730946129412e88ad057e183419e833512fa1fec4ba88c10d522a7c26d8933079a01543d883f307ca14e40bd807709020e9c11786f686ef099c006800f00f6099410b84ab011223641bb8977090625e441289810ea2259c35482bf07561b841144483930210ac14d800d001e09945758217015209744568ad506d6077c0848551090512ae10b87550f62))) (q (ReplayFast.packedGroup 6 0x7e393872511821d2c4bf86bf105a1a941e18213003e1c044bd81450c561b8c373813c828b024404b83dd130104f64a783f7000e25c441689770b36104419484ff00b9047e4be82090a6e15bc352882d123a0f0c09e821311820fe408f413d827a15ec4b883430786153c4b9820912f625f404a85370ade2bbc35f86a5105a18ac48e874b12fe0e9c12f82e7062a23044ad83390c4a0f9c08c855102a6137c09c89b715be0e3c15a81450e36015418381b302d2117a2bdc00112fa15bc577874b12fe0e9c12f8ad503fe02544be856f15de1d2c4bf83a705ce2b022b7c091012e0f744c045518c6e25da29bc9810eae25e4460897d15de1afc352882d012a1d2c4bf83a704be08244b982e70786260448d853705ce2b1443b830e8a6f137c0a9811f02720cd43af838f136e2b7c020839d07be0ad41d881190aa222d219cc53510ee2182104c09512fa1d2c4bf83a712e600042d482e71582077c104898083d707ac23d42cd8faa0b3204ac095012e0ce44be8537130115ae326889c8abf04842e444df89be26020a2c97d0dc605122a8c97112f6001c4b5897687cf24741f3438f812a29744bf838f12f9153e4bd856d12e9152e3ad876a8a6f1a0c36d413d827a15bc4ba453386c616e44c0451b983a28ca28cc9850eae211a28bca8309f61152163c48f0c660b1a287ca6108ba13ee4ea8cc6809325cc16c804889eb179c2c385e28807100c4be4377930618a41bb865e85cb0b94517851912c2155a279c56d12f5040637b8101040505760ae897485472f6c4bb892b0546159c5f98a1e89d719e468d44df8fea054a26ec80904e9136e68f86990d56130468d8acb125e366c6ce84c510ee244c56d8d2e89b325cc58d883b0ab113363f18a2e898b103450844ad935a25c2255c7ef0f961f22254c7e3143d07960ee81e50b91129e1de8850894726043ff8932893f155c50f44938aba1acc32e82c504c610b46d18d8b1b25120e5fd8a8e81b7036c517851912c2299223fc21914462e342bd894a88fb2c740d18b0685570ee41de866b10a20aaa22ecce30e41116e6718a3088ab338c27a444999c228c2221c85b0c9d0f9642d8ccc87c3190c32743cf98262662151cc13054509461288bea8017094400540a381462fa21dec0a317d50ee6051800a843308645f342e585ca17021d6c2e50cc9036e06d85c087572b444b842e18f82202a0acc81d12f900460088684804300844b8415582b20552028c2e11301007e028801e871f025c3eb427f904e09fa1c5c51712fd0e1e3cb897c86030c044c2437f95da25c21bcc90511550dde3d2898280c7018c4c243758e86110a1b8c37512e50d3e0488550865313144b8431b88d2168c37743179292200a188c6cb0b69023e0478328852302442fd40dd813603720fbc7f911ae1f220f7cc1d05ca19940518973163a078c408847d03ee19fc519829103de08642af8b8c8607114c4f242cd8d8220e20f7cba112ea25cc58e881113b1053e60e8ba104a225e45f8814f151a19fc55b81ee85972b540ff42a79742094412181f7183a19fc51982a715c20a4215dc75911d10aae519867e83df07bc51942a797d6214214dc0db0cc90a465f58be7083909764bc8bf10ace19420fbc00b17d619aa031c94f104a018a0f7cbeb17fe1f620f1c973163a204416641cf92f6068e3258a86829f2fc44bc800b0cda19ac2b38bdd17d1050e3a08980825b153c14d41098dae25f2007ccbf198e13ea006c20b055500264b982d9001d001e0548755130200344b8849b091e125424c8a0f06f2050c35486270c5a18842ba83dd040223cc08480070672172c4be400787160e0c100898107ba1aa41bc82e7019a2b14460856d001213ac13f811903c607d40db8975132a054c09981f703de04e43f88991055a001c4be874b0dca25fc22a8adf056a0154183887910fe2204214854b12ee0a3c2a081250a1e0a9a084c6270eaa00344b8849509320de431689810aea0f7447983ad040218840a186a90936123c054814f0eaa00344b8849509320de44c0857507ba08040a186a9141e02a41e182bb12fe097c4be86c50aa204b41888755001a25c44c08499092a0de418188c10b060c5c3aa800d12e2125424c8143130215d41ee862706f218b447980a9093608041e182bb12fe097c4be86c515de1aa42e5848f075a154409e82cb0606046412e897310a6042409c87fd0fe22b7c15682b5039e0c3c375829106360c8c190897704a6001c1a8898f110a06e40d186f706fe231a12ec9810d52222c12e811e862325d4467887d0b0214cc0a287cc829f23042b6800909d625d41dc84f3132a04cc1a783bf062204e43f8814f023203320a7c97f04be260435486e112ee23cc275899503ee0eb4187827f001223044be840b0d361b9402e8455000e01540a782b5060e2b120a7c97512e609ec01f806f0dee053c0da8164869f260435486e111e60eb4275899512fe25dc0fb830f12b604644be825f09d6265413f88c10816167c37281390fe2115456f82ad00ba015415a8007060e2b1219cc6c512f90c462cf897c860f25d44b9831b06460c844c781b9006628820a2c6e50dce25f42b5872906e60f3c23d8151028a12f2181c9810d520de44ad42cb8d52256c0db88c1062d0aee301897c825b260435482df0dc604b2153c5f50c5d0a4645e886f062d) (q (ReplayFast.packedGroup 6 0x287c32d8cb50a1e136c6828a46806f1cdc4c083dd071a0df4002c4110d861d344c081bb13062b142f888c112360f7c479811911ea059400286450c9a0aec50d85d503d62642002c16b036e046401b85410dee07f42a180050a5221e20d2c9810236188c2ba8927130505164c0814512fa25fc0e1857502360d343ee84590266188431b8983079a0a4c31685b512f225cc044819706ce02b414b857c828b26044be8621023615d412f8145069a070c149414592fa162c2b28623054e30745d084e905362ea426682510fc62e345328a23083a28cc0a281a485271f742e48459130218dc1e6836112f1070e4c0842b130506966eb8cfd04be2604310811b0c4615d42e58d3b09d215945c68a651b56307468889831b1617c46bd89c3074e013c4f6844312f22fc4217856717b6287c32d8cb507ca143c52383e71a0a1b420a2c9810aea046c1ee897d0d86188431189830be2230448d882507be10c43a688ed11e62b140db851d028a191432682bb143617540f58252828b25f42c581bb00aa04cc08c81650dee086c0b581671302246c2ba811b07ba188c41288f311ea10c4354825f0aca18dc2a085430a920fbc1d484770222069431e807f0896182414981450d3e13720d2c9790386069430a453193020ccc24c83cc898725fc3ee81df134e130a273c0f50c390f364c188c113021aa40dd80550c9624941998973020a0fec050861d01ea096421a813913d10d9e02a8701098e0d9c1d2865e8493082c12443c98476276a120c83b1a7635ec31b824104761e3c3968b050eca18342d08ca9099633f46598997085e143c2ff41f392e616a40e089da83131b0c4b985a904ce021c06f800902ae295a094c58b174213a414d8ba9099a09443f1897d114e2e345328a23083a002c3358a3305f234ec4c289831182362c451889b05d60ba439b8d7b1b56097c6eb8981037601540ae81d50252225406681f312f22fcc56e818917f61bfc0bd817d009e2f6c0978c070886287c0af865b02d632d41f285170792191c26884e708260f644c887bd0a5e087c3d38cfd07cd0f2669d88c10d52228c44d8d7b0d8636ac3f189730b52230c36c8a5b086a32a465f86ed091618742e343318246049c1fe884f0dae04e44d0835c805325cc16c87d3015600a20cdc7370662075406641999302260c35486370caa191c27384e10826105c1fa86bd079a0fcc1e487250e4e066c298825303321cd236cc52f0aba213c09c80328daf077c1e346918c6e24fc47b86908da72b2c368c9f909b500a601480de8d971ba416f871e8b03126c2c043d792fe1d041eb458192a21602362c76311591afe3ea869c838300240e043e38afe080c0e585a887570f8c1d546ad92e602ac05689850ac60e9c05082d9026615fc341811706d216a407b81c714761bdc0708165031206441ca45c38c6e0abc51f87e7080a170c10246a5960a132a226c319069a113234ec6cd03ed1a164c283a70dbd1a0e1148001022e16a20f5c9810d4e07ac3d8467f94762a9233dc05704f1199636c8664879f2fcc5fd8603079d19e63dc860688bb282c22e46719966143a332c7d1097d16fe53c85be86c329e44f683a706c1197e26889728ca3105c235464f82720b643cc898282e7349c694860505120a040b9454f9446153a0ccc1990a4d190e4c187af149d13a658e84e9163518d647d886a8c6702d423543e390c621941f187bd06f118b62278318853f28b45ed829e8c57143c6598ca88b6b18844fd85b48b8f33f415185c68b9b33f460e83f70b8f32cc28787310bfd06fe4a085cc820f171c31e8107037e0442314c6e51405143e1f2850e8c3b1f74165460d9b36367449e890b10e62a2a18ec3a30ab100ee01d827881fb1a744ee8a3b063a03f2301cbdb143d17fe67e87948bf7282c2a845db8bb617544b745cb91ae0b322e4c12302420b2a2e2cdab05b617c43888d7b197e1aac4d485518d6229842a8440591d60dfa0fcc9830816225c30c8405114607e22e1c12315090c064c2881506010fc609883f08b8325cc0bb882a8b77375c0038dd48b731ff43f88acc8b6b08a430f844c8b6725cc04280ed0869168e2b183148b07082c56c45818ea20b322bdcd0509b515be1e1854c8a23216448585110f69117641b845c8aa3347c4688aaa8a9f2fec15145379a3e1a4c69986ab125e2ab228fcd7b0a961ae44898d351afe28f2278c73713150fe6352884e87ef30744ba87e30486288c2e182a284f709ec457827512e201fc3f38637097d0f9e654897d0aa6265c22e879487af2a6c4bf4399868628921c7c8c115650da631b85fe86730ad415e87eb131e0d4c0af430784ba2f7455a42cb8c6e2be2123c3a713d909161228976841322fc49085b2828b237c47088fb0d3e0c3a09ec97712fa229c1238369040a1e1428f83990c6a25ea08fc01f1305025e4c082bf083e10fc2e2871d0ed229d204ac05701cd007e00f897c81071a944c08757010502462788970810726043ff87f6803f1d2c4bf825f0d7e047c04a82e70a9e1a941e18091012e230435e801f01061d2c4bf83a704be0b9c000813d0122025c1ee8980827b2bbc56082ca8107020c1ee8980810725c439187290e9625fc1d386bf105a1a94000862b15de1b8c373830f12ee274c1eb8453040a21dc041839d06161892041c59d0dfe25ec4bc864b0105) (ReplayFast.packedGroup 6 0x10bc0308cfd12fe25e43f1858b174213a45c68a6505362ea42668a2317e62fec15181bb00aa15fc460873711da0bac1748d3b04a210745198d7b1b5632a4659850f1a3e136c34c8d050d56291c03d883b09962c143b18a4b00ee2b540eb82f500d501ee17582e91a7635ec4b985a903822b5c0048563005a1ce40634061997e282c53084db1a0a28b46638cb31951009e02a858b12fa00dc4c08a93130615d4460811b000a375c31085cb1a7630745d084e905362ea426682510fc615945c68a651446107451982a70be235ec6c589f11b560b6c688807b0c9614c44b98cfd004e25f44c185f1130200dc54988c100f614c44bf83a719fa192c4b980550b1615d408d80051bae18842e58d3b026630745d084e905362ea426682510fc615945c68a651446107451982a71af6362c1e083bf13e236ac16d8d11037615fc65483e1085e01844c1897d006e260454986c30aea230408d807b0bb2225423c8217110626bc2ee85f1022e14c44bf83a70c9625cc49280550b16001431085cb0d5227c40dd870b0e221f4c38c86d70c0e1ab41b4830f030a2b5c3004061997e26a453084db1a0a28b46638cb3009e0eec1d78193032a05940b682d5100222dc5828524804f29a4221842f01f61f8c274858b17420a6c5d484cd14ca288c5348bf112fe0e9c67e8981130624942b38d3b0266046c128841d146635ec3548d8b0d8636ac68881bb00aa1c2c3888ca91966143c07e888308f21b5c1e3846d061e02bc303806103ba009c26d853d115e3414582808a81fb34ec3f18d7b130623043548d8b1b560b6c5d081bb112a23b4452811903aa059411d81670dee28fc26d890f160a0a7c68240fb997e282c5308ca91966331c5168d050da5031e4868492811729f4523407b80aa162c4be803713022a4c4c18575023600146eb86210b9634ec60e8ba109d20a6c5d484cd04a21f8c2b28b8d14ca288c20e8a33054e17c46bd8d8b13e236ac16d8d11037625e45f9811717f60a8c221807b08b21f742ad85c90c5a0d3418c844d088a085c04484370116375c6bd8d8b1b56031c4b982d90fa61ab406f40c7997e282c54186870d561ac45558da31b2623344978d331a3e11245168cc7196632a2045ccfb0f6e10bc46986870d561ac45558da31b2623344978d331a3e143c65a86030cb501ee01b898112fa2a4c60e858b174213a414d8ba9099a09444c187e30d8615d42b28b8d14ca288c20e8a33054e25e45f98bfb0546110c2f88117037604cc02a857f023600146eb86210b9634ec6bd8d8b07820efc4f88dab05b634444bf8cfd074e10bc6548cb30a1e136c6828a2d148e331c65f870b0e2201ec385897d0be225fc1d38037152626044bc81170b1606ec3618575118204cc02a857f17e6188408d85cb0aca2e343f18c1d07820efc4f884e91742123447683470dae11e418782170116278438c86a4811725cc2688369057e22bc139803f00de031c3f0407b81161954323883b09c2132c58282bf0ef601ec10b87d303fe07440e3830d007e1f840a0814680f725fc1d388c113021aa4361822908f200043a68a0303fe1bfc451807b077609e41858678811725fc08b81330afe18dc4b982d90252085c22587d30e3204dc35682af04b228ec07d81d70672022c07e412992e60b644bf83a7022e04cc1148683000207041578ad7001207fc3f383a5005a100c473820304f6041e037830e800b2a4c4c089830aea04cc310838906f620941ee8004806f260401b86230236260c032c575124d00de310897d00ca0f344c0898300ca249401b858b00aa066c4bf897d006e0d0c3618249074e260c460825f00ca192c4b98981124a193432286a902361884311858b037618dc02a85650aea224444388950b961894198811903aa06dc147845f06aa0cd421189c107521f9c15f87eb06420eac18a81df02b2041a06ac0d5037a096a032c03705ce15d44bc8983006e04cc08d862112fa260431b806508b21f742e4834d03860c6410b811706c21bac1b3819680cb25fc12f898112fa188408d86230aea172c01b888b110e2244361897913061aa42c58637101e01942c18ac507be06640db854112e615241988429051d00de2ba811b130200dc1a6897d0fba11640d281450e6e1b0c0998621037618dc02a8983079a230418c862d0b6a25e4501821712e6022408b82e90ac616a407483670382296c37684e7047d00de02a858b12fa188c310811b026615d40d28145006e375c4bf825f19fa1b0c39b874d0fc613a45d0829b175213342b28b8d14ca288c4c085cb1a7636ac60e82db1a22094400581bb1306362c2f886a9118235ec50182e905d6228c0fe85670c961914326889512e622cc09481190b520f240b28cbf02d632a414b41fd92fa1b0c0d281450e6e260c4608a030be235ec4c086a91b1601542c586230c42046c0998575006e375c4bf825f19fa30745d084e905362ea426682510fc615945c68a651446107451985cb1a760a9c6d582db1a22002c0dd897917e615fc5fd82a3088610bc0fe816b0e722f6c50f837d0caa191c2688413025209040d3852f197e32a412b437d99fa0a9c60e87e30546110c21782eb05d225fc12f8d3b12e607cc2d48cbf0db232a42e642978db2095a149c973051e16a4093864f055907f66c589831bae34ec0b28119019a2b740be8bdb180e))))) (q (q (q (ReplayFast.packedGroup 6 0x16742cd8418805b00744bf897d0d86260c4608813113e097c4c086a90be2001431b802d05ce0e9c088839b13da0c2c081877d0c4a0dcc42083c6823f17c400f822880d3253c40d401d803a189c00e859b130a163c4bc859d12fe097c1cb83af0762165c4be84190d9e26044c18add13860bac17487371b56375c5f98d7b03fa001431b86a9118203340d28c1d140604642c48541114e2e841218549171a0944428842910ba28cc155811f0fc625fc12f8d3b19fa25f46c5863703e61b1441d841300d22c14048890b1636132c6548525196a154c1f083e508aa0f9a08fc1450b5206d4365811f0d7a0cdc0ec86ed0605047e17582e904be01540c4856314aa08540b287eb05250246069809080d316a4461825f0b5226e4104405f80aa04642c4845e803b26044c1819912fa18dc002898312fe26040fe801d005a1b0c46086a905b632fc6bd8d3b1a2233f46c5805504be0e9c17381111bae27b420c843912f22fc418585670efa040c19b837312e62c743cc829b027232a41dc866d023e02a424c8ab1136e2b7c23c833d06560cd415a80cd0e0a2f6c08c8ba1183a028c0b0815b17520fa412e80690372133433e88e3087a0844217862b1966347c6638699145a1aac68286b10982346c49788cd1b26368c2d284b71b3e36446bf89131a5e349c56d826f00bd06664c2894f104a1184114411f8c6e04fa088c11f045100b64ab813e803b07f4688898112fa260c00287e311821b0c14681b30482260c0fe80050c6e04fc24c84790aea18dc002897d12fe260409f848f163a260c46086c31406229c5c680db183a02a4354825f0d96123414d8973036a0e9c00389ed0b7632fc16d8dab1af634ec67e8d8b00aa215c000802d0222249456e84a7055605ec37f804f11c619f452a801d141632a42178a611966331c51685ff1b361b6417886f0822318dc002897d130204fc42b8001091e2c7414d898311821b0c50188a7171a036c1de8c1d1146226c1dc8973036a16ec0548cbf0d520b6c3f18dab1af634ec6888cfd1b16015430c81a50c4a16245d08a6514461074519811100060fe436c81390fe21ff40ac84f9195209c456d8256822333f44be82db197e18dc0028981027e123c58e829b171a036c1de87e30b122e845328a23083a0ee433582f90cfa10bc4c180070b7612646888d8b0b5e0a3c3438423084e185c1d48545022215042e881990a4e07d44264199930216bc4608d3b1a22281421b85c5195100b60008cbf0d86260c46089810d520b6c6bd8d3b1a2233f44bf8d8b0cd2141c3cc884f0b3e32a4376827b124a2b743c4817b0dfe34a452a802d033106ce4bc89250efa040c12483370366209c41489f683672c7414d83b9130625e449281030efa0dcc3618799027225cc65f856712fe097c46086a905b636ac6bd8d3b19fa362c5018705114e226c4518ba104862e342dc8a6504a202243c68a231a52096c05485bb15be0ab452d8c1d056a06cc0dc8ca91391096e31b813e849325e44c180050492209c41489f6849300144c1897d12fe1b0c1248ca90476279c4c08979124a040c3be856717e2097c46086a90fc636ac6bd8d3b1a2233f46c5863700aa280c3828895114e2e841218119171a002c128815d0cda0974339813f0152123c2dd88ad0f022b7c4b98b1d183a2c1415a81b303722994519843d14460f84534842f0c5632cc68f83e507ce1a6453e86ab1666048c12d428d930a253c4128461045109ee4c189810d5206942428453097a0544578425b9b16260c2d784371431092631b85f7027d09064c08983048225fc0fe811704be001431b8249040e07cc247813e849325fc00286370bee04fa120c985129e2094230822883fb07f44be8597093626044a989b10b9508fe4ae83570e3d0826043826709a626ac2f041fd8936001431b813e83d3126c4a985750236172a0eec59b130907565f9854e83871ff410441a593061aa44608625036e03320cdc7e31445042e086810a833314bc095416d8ef6065a0b3c29b094e1f8c03d412b894e0aac519812a82b3045c52181fe828f167409f414592e607641964141922a1e4c28083708253180c32d40fd8b36254455c40fb80f6159c54740c7919a1ac46eb8a9680f7288c1e7406184160f0c4e240058c3e001202bc973014216ca01bcd8b13061f543ed86e91a761ed466a8a90806725cc2d4800903fd009e4b98085006610d41468026800b260400280371526046c03289828077077c2ef4005806e0f0c002402780ae00ea002c037130225f45498c1d13e21b0c6d582db1a22162c5d084e905362ea42668251037601544c18d8b0be21aa42ba8565118235ec3f18b8d054e2994511841d1466188408d81330b9634ec0028dd7004e1cdc1b6838105d20bac3a68a031146018417582e9130225f401b81bb0c6e015422c87dd0c5a0c642268973042e02242d4856301be0a641b3406192fe33f4030864b0c8a19344928895142e25cc459811903aa175429a85d90b520594534816b088610bc34386ab00f625cc02a871105b208ec303825903d2170a03dccbf0db217ea030c58b174213a414d8ba9099a09443f18b8d14ca288c20e8a3317e601845fd82a3088501864bc87e30b162e842748b8d14ca0a6c5d484cd14462fcc5fd82a3037601542bf8d3b04a210745198d7b1306362c6d582db19fa) (q (ReplayFast.packedGroup 6 0x298434987e31a76260c492868f121212746c581431bae1b0c6548bdb1966287c32d8731021234142a586b91a42244c69a892f068210343588d930ad206bc4098867027a2e320a1c9830d52050c40a8593118229ea08fc9790b1e14e4328411d930625e449286a90b1e24243e7873d0fea10cc08880af0bb61c4c384811c812f260c4bc89250d521a3c12f82bf083e047c04d81270242104c4b98123023a270436380970ec217b208fc2e7057e097c20f898312f2249435489c312d2230440a8561087504763608798819b04c44bc89250b1e01541ab870b019a014430d40d98242049c347889f0276177c2ba8311023a0b44235800d12e503364bc81110a4206ec0b783f0811b1b5444f893080a325e42c784670be613d2022c98112e225fc12f815b00a202341aa895d008a0afc4c186a9072225bc066805112fe25c412f815b011a104c20b897f057e097c20f89830d5225741c8896f01b22054321819f07b9036620c897e819b25cc05081b513820ae402f832702d20e840d68351075e0e72046c2ed05de0cbc33a4051930201544b8811b008a056c4bf825f13061aa4046804500aa056c20d841312e225fc15f825f00a20bb4177833b05510146098897112fe0afc12f841f13061aa41c88813034a033443381190b0e08140ae81b500a2001c20c408d92e602844d0826701b21e7c46083910b1a16244b74081929e047c0498634808b26044bc858f02b625c44bf82bf04be260c354841f124a01144b9879b13821b1c040895d047e291442787230e4e14ac29a82050efa119c32686450c0e0fac0c0863901ad02064bf825f02b625c402289730f3625e415f89c10426268416e80a10572260c49280d901020664046811e8333097c4b989a105ba028415c898312f224940cc808081b325c405082bf05de135400880d904a906662c7894f0aea18d2040c13104be260c1c983a10102174a022c9830826118c387804483131ccc1bc840e806f235c01b415b92fe26044c180fd083105065ed86668277049c2af412592a62324167412384160aca08dc2130e01037e09d85d7051e1024143408b870e1a0442b401d9306022c4c0897d003a12541888228812b13543758700811725f400e8983000a18dc2ba813f0236166418c89808103015408c858902c101164bc8983118227bc4c04037888e0802013c475054500764c08983004e00dc00e403b930a13dc3ac828c806f2a4c4c2859b09ee1d643ab8228804f00744be8983078617c401b8627006e166c6eb858f17e625e42cc859d000a260c00e8a9313020f0c0e1897d0d8623046bd86370aea30746888cfd1b16046c2c28565045211e42e58ba1171a090c15380010816280c69d87e3026621741de8851114628cc04083c3114625e408b87e31306230447686c3081600041538243171a2e842ce89810d520b6c4bf83a71af630746d5825f1a22362c02a85a9036a009c2bf84d3008a21741de8851146634ec5f9897912fe097c67e814519522c1409b83e10aae16b421781d517b630243158cb3143e00ec26d40458d7a1cac37686e90412184c26481ff057e00bc03f870104e6292414c81d70406266c022408192e62c6c500841314ca1dc40ea890b088610bc040897310762c6c3618a031146045c3f18b8d1b5633f44bf8ca9196619c468f8acb0d3234143558a470d62132c5558b051b461dec3b18d9303fe233412a892f011234cc1b884ff116502062cf833702820692022c08501d500ee32d8ac8806f00144c1801d152626041e181c312fa1b0c46086a905b635ec31b8575183a36ac6888cfd1b16183c2b281e90152123c24c84950b76215c2c287e302662e3412182a71a7625cc58e84791742217453283bd081623b45018a2311461074519802712f22fc40888a69124a110c3be842f06e602041b98981130624944518ba114ca34ec3f181c30d862304354897f074e35ec12f8d1119fa1c443158ca9196600dc4c189250ace1aa46bd8cfd12fe362c175810d06262f6c2588817143e011426d4037806e01fc25984af096a09dc2ef8485039a04941db843f0b9e2b9201bc373130623044c086a9142e24944518d3b03861b0c4bf83a704be025401b84b9097600ec56a4037995233f4582808b0192048c092822f0a7a1f6c53e85f50aa618bc01b408b99fa362c4c1890b040a2b2c4388d0514da022a04ac7110002097c3e981ff0e322a641d287e7080608bc13d4081997e1c7c50585b914c202044ba848f197e1f8c1218ba1163a2e345328a2314d22fc416d8567012a28b46638cb50cb62f6c50f409593020c443c68cfd1a2234a423840818f1a347c4898d290d3234cc355892f098901e64b9897f010201e404a8278808b196c3318d04804f30745c6885d04860ef43f18ba1163a2994511841d146625cc69d83c3130626044bf8d7b1b56097c6888cfd1b1601540da80270afe06244b981b5022e00044bf83a704be260402a870b0e22070416c8033028a2a6407180df074a01143f380890806080c2ef81cd07aa0edc142891502b609da0c4ccbf0cfa10bc65489a914c2136c6828a2d198e0fdc659415b891627420a2c26715fd00b61098783074a02b420183d3097d007600e84950b32001431b813e803b26044c1801d005a26142cd88fb1236272a088c979124a040a016c97f130625f400e85f1005a) (ReplayFast.packedGroup 6 0xecc4bc858f124a07820dbc649174105860b08aca83470d0c15f801906b627cc00886ea801b00344c185f112f902ce5c68bdb00bd02c610b811708a207fa052c0a50ef625fc12f82bf022e0e9c2b187630fa6071c0e880b1007e09cc37b80b28287254c1044139825e0e92091c7e3144630745344105971a090c06d82e50c92041458e410b94ca11f42ab4105950e2c1a053c57707b9011645680a7008903f609c87f514b901a64be8ca9036d00364c0800d078601a2072c7c30f4101063dc821e801b091c4c1897d001a25cc4c086a9118201d402080688173251c32a860e80eb1ffc1e5400d930201a41738981001a260c4be804101fa01d43c1810503a6042c46083630af20b0c272822880eb00343c181b50142260410589830082042c3758363010e01d41b581390ffe107c05c80e4820b26044bf8983038625f403480fd857e097c091826f083e1aa44608714801b260400683c300d10036123898112f2224c006810501fa08e44c14105930a247c46540fd814200344bc898113061aa44be86c3020a1eb422b80fd0b260e2c3a282df15a504164bc8981001a260c020897d020a227c4be41059182291449c8535028503f635482bf04be107c569400d92f226044bf80fd001a25cc32581a30ff2129411a882b0209003610582bf001a201c49b40fd930225fc15f889312f2260c07e825f0082096c4be426f8d8e1b044e0425b8d52107c46083ca847315544b9411192f224940888ace8347260403482bf0c96082c4c0825f0a0e0ac405481a3020a08e2020c01d0081058665981e71a0905065838cbf0281057e0b0815f023206ec419425792e6204458e8c1d14f9042e0bc810a846b25cc25282348493254c166857511ad091e4c0806100d1084e4c2856f12fe0f0c1738213032e16fa120c9830d5223044bc8925112a06944528a1702320dcc10d877d0dee2ba40dd804702c908fe4c08983003a0e3a119c97917e2159c241422f892a1e8a108c5770aea1b0c208894f0c9a191415d824d04521d3445886a311ea094c1ec87f10e39083e103820d0065082622785750d1907f624789810aee1afa0fac9811306007454f41f394ee142c28840979af6375c4c28d071a4234cc49788cd027a35fc48980971a5d07a64c2825f048d037e4b883fd01bd04a603f812883c3192c11941d983ae0a0c18a41cd9af624042ae855083870074082415b9af623346c58d930d6e260c48983090cde1aec6cd8d9d0d2a21d4191815a837332a44be8cbf05b6298a04fc09f0c7506de65981e68367163c32586f8835f036c10c8a23160e29941078ba0835b251c2b5419f925615641d18189034d02464b8848f019602420cdc24f020101ae17a82f300d5066618284a88037112427d845a8033006c00c801312e2028421041899666144c598408b92fa1f7404589de8303110c08d842f0a6d05be6038c0901ba1844539415b95c604220a1c3731376081209ec835078a0d2a08dccbf1416046a09dc71b0c4a18640db8156825304dc28180ea824f112c33240df8a260ca2021c7d30085003e58382e50aae288c534897112f2159c5f88973163a204406f8a7d001d047e08f8a24824307fc0ef8ad481bb302406e8c06823f257450440b38166053208ec97917e2159c040411b94c229fc338410580822604034c9850b3601a207ec985123a0c0206fc129196903365118c1d14d1025e6888d1a812b32a4523855308b502360888177015d01060208061130617c44be40818ca6307432d4041930601042ce897100aa02340bd8179012e105c4be85f10236025404089810aea18ca040c97f130202044d24097812e0104046817902f6260c4b88973014225f42f8879f0dd625fc21282c912fa227c34783ed020a1b0c06f4097812e0104046898312fa25fc4a988c1141a05ec2ce897100aa097c08d898115721a1204bc9830e0625f406682290e92241a046c9831182204c4b8805512f215d4046897f01fa25f42f88131023a25cc2098417012d047636185f1057e097c4bc88c1102629744e0898102720cd435489250f32213c0288a9481fb260c02088c10daa25e44a988130b3a26043fa86a9124a28ac4f7884f14f61df4326864512fa1c940c44037919200da046c9830aea01042ce897d113e1b0c347813b12f223044098981011a1aa449283190e8e2a543838ad281bf15942b680de81b30ef427688e281a324bc6eb879c819b25f4366889f1262041434787cf0aca161406f409781a21e14325858f08c61c5c53d8469100902364c089250d521d0c2368989107e02bc383861a80bf2c1c2ab8971143e1412020c04112f901164fa80a5115901064c185f11302260c4b88045011a025c03086a900aa046c1738197044a2b7402088c10d8625bc08c858900be260c0e986a9082e280422786510e5e078453884650945017e4b981b50142017c0ae82b902d20d4204bc981008a260c3818097130603f4046825f101d025e2728228811b2604022898312e2015404b81270242023406c897912e2163c098811b05ce260c354868f11821b0c522871f023217ac29982e11269025e583897112f2248c5d08983008a074c08f8823163a25cc04b858f023a03342ad8cfb05b632fc58383ad12f2248c5d08ba9099a0ef44b88811033610741dc8bf10ace19b428d82f90cfa10bc60e8a691416))) (q (ReplayFast.packedGroup 6 0xd0c173822501420afc1d3850714ba00644f981a305ba1bac0ec801080bf093c32040398072288a022ca1f0073299439f8ba0806b25e4492808c802f2604148817e801725f44bf83a704be002c2b2877b013e045c00b859d0b36166402281330ada08a405280e700020e540ff807715aa09540eb818d03222bca00bccfd001a002c4bf8a1d007215943bd8ca9183a2e3442e83b9013e097c08b81451636036c1de866b07d2020c4288a3307c210bc5f989831b1634440308dab044a1f8c69d8d7b130215b45d08a6503aa19c46598d1f07ca1a643558133014a22b41e08017022e25fc1d3825f1302375c2dd803501620f4201ac5770aea0f7441282290d9e00040908898802f02dc6828a4700be18dc247870d022a2f6c50f865b01ba06840d4823115b6073400b804b006a22e447c8237020102de6bd86d280bf2f6c02f4083943a00e42b28b8d052a15b45838ba10aae0fdc4c08983124a287400580390aee11bc2c7831700c215d40418dd70b76209445883dd0df62bec2db831b04521b3c0f580ec810700344bf8a1d001600e42b2877b013e26046bd87e300c2260c688825f022e051458d8d8b0266029445680e70aea30745c6885d01b60ef42c7856d17420a545838557144610745198ca919fa19c465985770ace36ac11283a7016e001c41288b107ba2bec2db831b010608a205bcca9183a21741dc825f028a2c6c06d83bd0cd60fa43f18ba10aae288c20e8a3307c210bc69d8105115a0f0412f814516361dec05b8115020e097c0bd86ff0fa62f6c0e380ff1451041e1ca83af032606540b18afd12861f4c169852c820b02dc32d8115148e15ea076c40b04a5039e4bf83a704be158c1c0807715aa01ae0eb806a816f063c0c38394813f00340058a1d00721594654898300c236ac5c6885d0fc6307467e8d3b1af626044bc8bf10cb202dc4bc858f0c9611bc38b85390aee375c2dd8825013d02de2b381051742053c6c583bd021609745118a3314d20f843388cb3085e02dc6828a470fc6196c5ed8a1e816f2b2c6cd8d9d064a047204fc8b10b622bea01cc00b12fe097c4b980a1147e07044bf825f001625cc16c8013014222b460e8b1d05360ee4654879b1b5628fc50e8cfd1a7625e45f885670cda0fa44c18565171a04143f183bd04ba28cc1f0842f0e7e2e845328a2314d219c465981330fc625e42b38bf119fa25fc01c8d05148e196c5ed8a1e80a3041c46240399b1626044bc892500a600346bd823b04560144320896d02a62b2a00ac9790ace2fc460e865b17b60662009c973014225fc076807d01ce00e441e400b943a33f40068d7b130232fc36182db130623043548d8b013e0c5c0478a9f088207d43ff83b30d7a070c02a8ba1160e05bc39587250e4e15941d68b8d04861f8c2ab83bd1952307451185fd083a28cc0dc800b143a0a9c006811713021ffc047897f19fa34ec6bd80a109c6099c320879f0a5e18141fb85751b5634441f9815a80172c6c09985750016166c003891b104a074a005c44104861f8c5d08b8d0aae288c60e83ad077a089435486bd0e561c8c3ff83b3197e25fc12f8cfd1a76375c2b78dab00160f0405b8013002a005c01a8a39069204040d58525087a058205bccfd0a5e0fdc0b0400b9b56375c5d0800b05b625fc1d389ed0e6e23b40c0816b006a28e4033814905ea02da0c0ccfd0a5e1814529409f9b16260c46082db0d8632fc50e897f19fa00344c08973163a028414d83b9013e06d41338565171a1f8c08b8ca9183a1e7c6d5818101b600740f083bd0af21f34335893b0e560fa4320867d085e15b45d08a651446107451981b907ee32cc0f38d0502a605020c0c973014225fc04f8267001a28744c18565022e1e7c6d58c1d130232a43f18b8d163a0a6c4088d8b05b632fc67e8d3b1af62c1c0f185e5077a26cc10c81ef083a19f4519842f03722f6c0138cb303ce341469084c102821a6449782f71bae233448d8825153a04cc6c9856d034a289435b8ba115b604b4084876b12260d1435d8d110d29056e6eb818082a7375c4128a9d158a0e0c57441419a7635ec5658d9b1b3a0c9408ecd1109b5027e58e829b12e620446c5898311820b6c3618cbf143a33f44bf8d3b001a35ec4c089790b1e1f8c654809f003a07843e683c30d5e1cac39481111b56159460e82a70c822e34121867d0a5e18840d783bd085e084420e823314d2375c104409f92e602844c0898312f2249435488c10d8628744bf82bf003204cc2b285750aee04740038825153a2b141ef83ff07ba046404f838301fa054a08ec00d12e633f458e829b160e078c2f283bd04ba20442b28b8d043208cc0dc82db197e25e42b383b917e219b465486730cfa10bc3f1856d1742194c5fd86571966079c6828d210d3235ec26082f7143a375c08e8d3b078636ac60e81410a3d04766eb8981001a260c4b98cfd163a0a6c58381e30bca0ef412e88110aca2e3410c823303720b6c65f89790ace0ee45f8866d195219cc33e842f0fc615b45d0865317f6195c65981e71a0a348434c8d7b12fe130417b8d3b125e1aa446086c3143a03f43cc884f023a344439581090c821dac3028c1d02b508260dc8160813f00342c788a515d22b0c4cd8047013d03a64b980e901ce01542bc41e184be0afc4c080fd003a0dac4e041d387ba1bec55d41c38ffe) (q (ReplayFast.packedGroup 6 0x35ec07985bd085a02f4171810b8442362c35a4107922e10b46bf85bc820b32fc33e8a7f07c104066938d290e720a24140817081fb10346ca40f5919a1aca079c8cd1b2903be6908d3481d3347c34b40e7877219b2061c3b90cd503066eb865c817f375c33040bd9bae098a05dc07f058102e630689708117022c4b840b789221afa04fc8db0401025e240815e80cb287403240958b3208ba046c0b912f5020e2b2897a810306b44bd405f85ce13c2022c0170a7d00e62ba897a805f15b44bd402d8ade2612011c2c712f5005e1728218802300143e6400b9302002c4c2894f0b36260c41284f708c21d64114400b92fa002c4c180111302113c1888228802300444be401592e603bc0238264802300444b981b50142005448c805305b2096400481c102da1dec52589b502b202f406081cb0dee15942b9814c802b260400589830622004400a85750046215c01686c30aea260418889f10aca0f0411288c1074e00bc00e8016805f0afc2ba885712e602844c08229026616643a1822f088a022415b80e9043a03cc05d80c3017e0d6c0a681d704fa250a016c2290fba116431b89810d5223043618973036a02842cc8743045e04fc044800501d2296c38a80f50f1a0b2c373860a80472f6c4b9800d1302260c005842b1bae00541e283c305b632fc58381ef0cfa307458e829b0aca2e3406d83bd1022086420e8a33195226a454187e31366009c65981e7003636ac6c581411a0e0424096856d1741005e4c0831110ae1aa446086c305221f3438a899d0dda005c226401580223074006898113062304361800b085625cc58e8ca9002a008c4c18985130215bc4bf81bf08b2018436183c3003a0a441738343026218dc46086a906221f341e5899d0ffa0ed4109833f04c2130c53c8197005a15d442b402383c200746d58cfb05221f34394872b0c8214bc2b28cbf05b60a6c5c680db1bae156c69d8d7b1b160ccc688812a802b25cc0068011130632a460e82250fc60b6c65f800b130210ac6eb8b1d05360ee405088110ab634ec6bd8b0703c613341de866b07d219f400a82e70ade04c43c18cfb032e34446c5842f13da1a1c1cf86ab17b62ad45f28a330372347c699892f119a364c35b8565171a26cc0138cb303ce341468d8d2f122635fc2b485bd1b221aec2d28695096e04246cf812d1b3636745d0832305f60b540aa4017899e187200acb07001a00444c1800b130210ac2ad8d7b1b5615945c689b3002e12345ed82db197e30746548b1d05360ee40f184cd077a19ac1f4867d12e620445c68219083a28cc4d48a83044a1f8c6eb80a11a76009c00a8cb319f6079c12f850714ba07a4133868500360ae468882dd004600bc68f8d8b13fa10f451340178aca36ac0068011130630743f188c10d86002c4c0842b1bae156c6bd8a030e6e07a467d8bdb002b34ec16d8cbf19522c7414d83b903c613341de866b07d219f44b98811171a086420e8a3313522a0c0dc86930d56009c65981e71a0a3484699892f119a04f46bf89131a5e344468d4011801626044bc8983062200443ae82288023362c5f88b1d05360ee44bc85670cda32a42b28b8d01b60ef412e86730022307451983e1143a1f8c01c8a6919660f9428b800d00c236ac0058981130610ac6eb855b1a7635ec00a8a47012a1a4c355805f001a35ec69d8bf1163a0a6c1dc89790ace19b46548565171a036c1de825d0ce625cc0088c1d14660f843f1803914d232cc1f285171302002c2ad8983002a025434986ab1b16005c1e080611b560b64112842b1bae028400c80450d622aac6d18d93119a24bc6998d111a3d017e67d8d051a4234cc49784c5122634bc6888d1a808b25cc0298d9b1b3a148c2ae832100be145200bc00d1af634ec4b980a1002222b467d8bf1163a0a6c1dc89790ace19b46548565171a036c1de825d0ce6307451983e1085e2604005855b0fc600e453486710d261aac6598983085600544b980a1115a33ec0308dab1bae34ec6bd8a471a0a3484699892f119a04f46bf89131a5e344468d4015983a25e42b38bf10cb62f6c0224011801625e44c18011078615d400b800d1af634ec16d8bf1163a0a6c1dc85670cda32a42b28b8d01b60ef412e8673197e19f460e8a3313522a0c4c0855b12e620443f1803914d232cc0f3801b0d261aac6d5842b1bae02040848b07002902066838d21098224bc466813d1afe244c6978d111a35005e4c0829102fd00465f88b1d05360ee44bc85670cda32a42b28b8d01b60ef412e867305b632fc33e898113061aa446086c30fc6002c2158dd7124a28744b9855b1a7600346bd80171a22362c00889851302018436189790b1e0b9c1a181311306007449288c105220ccc3e6897f0a56151c448824080232c1c4d9851b024626a46598a8303ce1a1c00d86ab1a3e34cc49788cd1b261adc0088cfb1a0a346c69789130cde0c246cd86bb0d2a042412b8ba1033a14ec20a846706ed005e5f88b1d05360ee44bc85670cda32a42b28b8d01b60ef412e867305b632fc33e87e3001626044c1842b0ab634ec0068d7b1b5615d400b8b071366146c09189a919662a0c0f3801b0d261aac6eb8d3b1af6025c08480830d8625e42c7856717e225cc4088b1d01fa1e6404081b70221020e67d8d051a4234cc49788cd027a35fc4898d2f1a22346a008c1310732) (ReplayFast.packedGroup 6 0x25f2006c9831302002c0248003001a25cc00c897300a60ba4175809d12fe0afc12f8a4b05b201e200cc97f047e0062006c0031302002c4c1804905d20bac4b9809d12fe0034133856314aa013440686c70ef6260400589830092000c2b1821512a61cdc51587f5118215d457a897d11ae167c37488c90f91004e682800f8292366c6ce8325007900364bc80031302002c4c1804912fe0e9c39b856504be04cc0358ad50ac625f43bd86cd124a28ac354857515ea06944d883730dca1b2401b40039306002c4c0800f000601840244003805a00344bf800b002612944c08565001e25f44c1804904be000c15f80a500fa15dc4a985750d7d00b600189810016260c024800d12fe097c097811712fe0e9c15f803f03a21bfc3b1807714a900362b28b8d10ba014458d80db077a030c006897f1302002c4c18049074e004c2528953001e25f4366825f005a0c5c6d580030fc633f46bd8225195230740178d1107d22e845328a23083a28cc1f0842f0266012c009800b1302260c02480030aca003c3bd84a512a625f436685750aee235c08f8981104e11e44ce80b10ecd012e07f87e10406268c0d981ab11722f6c1fb8bf31b160d641a98cb30ce215d407481fd160e02cc5238d051a3603bc17b804b087a169c35882d70d2a26344de8da3085a088416280bd0ea2166c48d882511e612ac37d80ec8097080c025819a80a3000c4c0800b130601244bf8267036a003c029800d074e097c01686f7022e1dec3e981ff005e1bf409980510902080c11686408027000c007897f001a260c005898100920e9c02b801304be00b2009c0030026003a02bc973036a014c02b40518ada0452024c9850b36253201ec0e90d56346c077892f137a1ad40a480c11b3a0b1443b80bd15b6041a009c973036a02840248203026615b408a4003801e25e4001800b0b1e260c4c080611299000e00589790006192c4c084a508de260c492858f0bce06c43fc897f001a25f44a98595129a097c016803d001625fc006897d12f2163c0018983130214e400989530b2a253412f802d0032002c4a98003094a25e409989831302163c4a6856502be003c4be86cd0cb21bdc10180710ea6125c028403d83921a8401e810b0ea61d3c114403d930626043508565001612944a981b30266057c36687f90dee080c0a6810f12ba00f40a586dd03ca08a43a9882e8027254c4c08291016d000e009800b001e260c001897913021d4403080628027260c4bf800b0006254400689790b1e26043a884ef12e6003c03182d904be01b401680130ded01b60058983001e25f44bc8003026625cc4a889810ea2018c00382d90b1e206447a88f7104a15b4366840b00a62494050806f0faa17043e4806d0bde0d92001c985001e018400140718aee11e4038406d8bc61c5c08c81bb02c5000e005856512fe0034007897d0d9a254c4c283a712e6014c4bc858f1306260416c80a104be004c016800309360a4424b813308f201c40364003801a15944bf8985074e097c016898312e626044bc858f001e0b6402980a1006a004c005897d0d9a2494099806f0f8e23bc038820306b6000c12c81bb12ca1df4444407192a62894246895d112d01be006897f04be003c4b982d9002615941d3802d0dee0284005895300a6163c036856d001626042ba857711ae25fc006800f12fa1b341d3898300a208a423c809f0d4e077c40b830e80db0d6c3f08abd04b101462b28a25068e043c4bf825f044a02843bd82bf074e014c4c18981124a163c005821711aa11b405d8451012e20f4067827303fe0d6407882fd022601ca016c97f03ae014200ac6c112f9003e4c189810d52002c3fa895311821b5438f800f094a17a400a87510b36246c412847303e223cc0f686fb04a500564c18981001e023c00586a90daa1fd4460871f071e01540b689850016129436a89831182254c4bf8981005a07a42ba82a103ee25f438086e915ea1b7423c899d01621282007c00b1306260436a88c10d52003c3a8891b104a069426f400f8016260c4c086a90daa1fd4460871f071e0154006800f12e626144bf83a7057e097c11280a103d225f4150829d07821cac38080e30c8205640e8830f063e0bfc038830c801f00344bf8985074e25cc005823f1306260435486d50fea230438f856504be0064050800f02620d0c1cc897d0f061cac320820300da075c462806f0b45003e4c1800b12a61b5446085751b56260435487f50e3e25cc0b080a119fa15945c6885d047e2c1c17283bd10222c7400b841d018608cc17c8105085e25e4492800d1b16213c3f18d7b183a15b45348ba10236003c682857711ae005429786050d2628d417b86b101820b1405e842d1b4626f45378d111a3505b64c18981011e002c4bc858f08de2494472867682c325e42c78983130206ec088897c80fb01f44bf415f801612940d98133147101f603e867b019d04ae24d85770491042e4bf82bf025610fa079c0f30b7a10b405e810b0589056e3f18b02823b35ec68d80ef125e04744de8d7f0d6a245c0608d2905c61eec05e896d11b9055605e82c4820305cc0018100824303040904153817a0b8a0a4c0e91a361aac07781458d6224bc50941418936172a09ecd7f023904ae4bf807d051609e2068c6870f521aac068412182420b8a091cda3058a048621680bc823b)))) (q (q (ReplayFast.packedGroup 6 0x280c533860a806725fc67e89c304be10bc39b8add034a14f40228c1d151e01da004c97b12ee00cc00489810856260a019c97112fa25dc024897b00120fec4c086370fba11644c18311133a01bc4b982d900a227c40358093042e125404a89550b42131c30780890ae625d40dd8117137e083c02983a5022a03dc2b18079006501464c089710c6e0c441fd899d00de25cc3ee845900a201ac0498217092a25542d084c713be25d41ed8133022e083c1d281970dbd01be227822880d70c44114405193020c443a18228809325dc4bc8971001226044bd875d12fa0fec4c1817f08f22962004c0090e7e01844ba402f8d862652004c00912f5002e0ed853c80132604004856d12e900264bb80090b3625fc4b8897d0c6e15d42bb83dd0016045c0208973041e0b6402981b51306001c0218259009204fa005c97d12ee25fc004802f12e625e400585770aea01441d385770aea25dc4b8897d015202ac05682bb1436158c367824d000216a40868983069e077c037830c80a300dc00389828093166c1ee8825123623cc47a897112e60b64208863702ee1dd411486cf069e1ec420580b103f6122c37a86f30c25010e2b685730afe25cc16c825f12e218dc05580ad0b52158c00081c70452112c3ba867f026d01062bb857507ba25c42cd8637091e0fd411486cf12e20fd412683a70822097c011808d13060d3c436840b03be23d43de89910a0212b41ae87f300d61b9c020403792e6014c4b882d912f20f742cd82bb105602043188a1b0d9e09340dd88b111ea260c34d840b0f7a02d2017c979052a25c2005c5770aea166c47d886b1305002601b8cfd19522c141d68bdb00da028c2b6856504862ad433989770fc62f945d08b8d0aae11d407d83e1085e002c4b98053005e06d42b9857f0aea25c44be8b1d12fe02fc1488d8b130636ac60e83f7196619c404f80490ada25cc02981b50ae615fc2ba89710522045c6d5858f00121f54366849b11ae267c24b86310f92176411484790fda1a9c46081f8801325cc0da8d8b1af625c431b8d3b0d560144054885700122b5c000804300e1014669d8973036a014c16c825f1b1601444b981b500a60b6410783a704be25c405580ad0b5202ec2b181c714760e540ca80e080a300240718ad7017603e4038404980922fcc4b981b500a6045c1078b1d12fe097c6c587e3015602b434285631a220212024cad7001e050469d40378ada25d2007cd111af632a44be86ab00e2003c1d18d05025a265a005c97712fe097c05f802f022e33f46548b05075a2f6c03680a30ada15941218ab50ce62e845c685570fc62f9423a80fb07c210bc4b8897d052215d405b8d3b012220ec6c58d7b1b5630740e783f717e632cc338809f0d56002c4b881cf091e25f431b82d900a606d402480ab006d002e58d812d148e3414050892f001626f46bf86b5014a030402882c501ba08c405e895f11b900de04381290e7500be067897300a60b644c180bf0fc62f6c67e8ca9160a0eb4036897701460974339856d0aca090c5f2823307c210bc4bc856717422e342ab847517e2287c32b8671196615dc2ba8b1d12e625fc4b8897d04be36ac60e865b148e341401b8d3b0faa1b3424d88d7133e125c0dd822908f21a6c05a80ab015a0a940174037813e35ec05082f719fa2c144b8892f001635fc05282d7121e012c1d1855d006e344468d40cf92ee25e414a8970817f25f42f88982810b0b644bf8b0512e216a415281c71a762b1c2658012809335ec4be8971091e13cc1488c1d160a0eb45d0815b009228cc6c581b500a60b643f186371b5633f465485730aca15d408a8b8d016e155c69d81d50ce2027c35580bb0a06135c09f899d000216a402180eb010a01c205dc7d312e204dc2258201000207fc54c83a50fce100c1944073995225f45828971001e34144cb807314f902d64b989790b1e096401a840501be0812059c0b50eba08a2058c8c11405029635c8a8881432944077409f9a2203a201bc693122e1aac01b409d94aa0e9204bc3dd088901de4958076811f0064254407d8b561d642b840798396080a038cd11130235ec39c8070807b35ec07486ab1b1600f203bccb3198e017c5168900807b341401e4073921e012c1d180718f5215740a2406f891a257444b406d8146030a009ccb51af633f42878a470025017e6c589831af61174009403d9a36017c51a803c80d7077c03f877904e9018e6c58d7b003603a406886ab00bf362c4c18d271222156c3df811c80a32c144b889731636014200ccb0509b225c200acd7b0d0e1aac6548cbf125632cc0348cc7002a034400c831d0a5d015e6bf892f0015014641d82d680970e8c0c4860480930944428403f8ffe039201ec92f137a1a4c48b86ab1afe1ad46c88da5024100de07a8d7f018203f409140199af603443d4852f125e05d4480800d143e28b400c402f874e2932016c0bf02a5006632d84eb122d0056224801b05b624b2006cd7b0279002e6bd80f28007260c4c0800b000615d44be83110249000e00589810006003402f82e703b900364bf800b001a26044c1804912fa097c00a800305d60ba415f876300fa1f54247898112a615d4148869c802b002c4c0800d12fe260c02480030aca005412f813300d625fc1d3877b15aa158a00ac4a512a61cdc04780150aea2bd40fb8a2b0dd2) (q (ReplayFast.packedGroup 6 0x14c58283ad1742056c1de80c3195230741f487e312fe02ac12f80951a7636ac67e80090b3a25e45f883070ace073c4718b1d07c210bc4c1808f000202a42fb87c5000e1b0c01a820d040e002c1358bdb196619c450f865b148e344401e400192f625c44bb8975001225e40e7802500a618dc2ce813f03760004014805b04760572000c07512f6024c4a080ab004a260c4be897112ee25d4148808f006e25e431b80090b3a04fc32681bb1af6362c67e8b05075a2e840ad83bd018632a460e83e9060e238c1f0842f039e2c745f8898105b21f8c4bf825f012a34ec6d589c1047a0af401880ad009200046888059171a013c6598671007a265c0258a7c8093092c4ba80531a76276c52a826b00b619c40ae816506a60d640b48101087a0122049c97b015600944c1807512e225dc4ba8291011e00dc0048d7b1b1633f458283ad1742056c1de80c3195230741f4830711c60f842178979039e2c745f889810fc6025469d8dab15ce2e340278cb30ce2027c3558d1100e501664b889770c6e25f42008127044d00de03a897112ee00244bf83a712f2073c4be8975130221244a78575104a0aec1ee80370402000444c81df00b1023e4c1807512fa17c44bd4025960a0eb44ba8ba102b60ef40618ca9183a0fa43f1897112fa25ec03a897712fe02ac12f80951a7618dc6d58cfd001216744b98b1b0032073c048848f0046059c0ea897917e604fc1f08cb30ce205ec0bc81bb0caa10bc04f8bdb011e260c6c5802512fa01d44bd85f1130500966bd83a701721aac358804114be00b40978da3137a24bc0508d05132e196c04980c9004a075c535404192ee01d44c0897f12fa253c02040ab801216744bd898100e2260a04ac97112fa25ec4c089530aee021a01cc97112fa01d44bb8975130200242ce857700f625cc16c80530072235c24d89530c6e183c0dd80950d9a1f544bf8497045200041d3898308f2226434d81df00b2031405a4059806202b42d4856300b223043f4404b9666012c0f980d080172c144b885570ab2002c5c6409392ea301c0d3817d02d6058a03ac97112f601d44bf83c312ae024c0308974812725c44bb897b0c6e00242ce813f078625ac324854d12f101ee4bd803912a602da03ac97b0ada01d44bd898512ee024c03d407592f625e403a8980814f28dc35a80a7005b0304216802d15260552047cba1011e25d2053c9291b45028e3f1849e8133260c4608a16801300244c040958b022612004c977001225ec4c2859b129e00ec4c1407d930a02544c2891f129e01f428c8228812b215441882bb045101d64c2891f112201d2049c97500a606d41ab898102ba260c2438119104a1aa4460861880f726144c0859b129e260c412846112e225cc1fa822880eb26145208575014d01c6148806480cf2c144b8819f004d018e2638138808f25c404c80d3139900264bd8a1d001100fe048803e808b32a458283ad077a030c58d801908fe1074339807b07c22fcc6bd8d8b12fa075465983e50a2e018c06889970ce2132c67e863f1719009627e8970802f230408886a90e350026004856d12f5002600b89811306246c019897112ee25ec00b89751306001c4ff898112360024354801d00e218dc4be8025002e00240388983003e25dc4bd89810b3623ec43d875904510096173834311821b0c1e587cd00ea1ff43f887290e561c9c1b9815712e6011410d837f080a06140a881830a121a441d3847b0446207c28e8ae902321bdc023802500cd01c64ba897712f6005c4be800900bf26044c1891b0d8626044b886371306007400386a9005e2304412813a8023055c008404592fe1f741eb4033930620940d2401792f615b401983c31b5630744c0897b12fa002416d8cbf12ee32a458283ad12e225d45d0815b077a030c1f4867d0aee021c69d80170136032c10e87e3008a33f4217890b1306362c00e86a90be2230403a8d7b0aca25cc58e8b8d0aae288c20e8a330372027c35586b101820b1405e842d1b4626f449780a11a0a01a4292890f074601c2022c97112fa25dc4bd89750aee002436189810c6e1f744c1801d0d5215d4460831106320f2c3e6834d133a215c24480950ffa1fc439385a10c1e1b9c3c681c512061e1a00bc97112fa25dc004897b130200cc1e189750aee021c69d8cbf05b630746548b05075a2e840ad83bd01860fa433e86c31b56005c4b8897d12ee25ec4ba857713020024046401799fa10bc4c1801d0d5217c446080750f9a159458e87290e462e3429e88d30fc6005c2928045083a01a45478d1100bd02363618983003a15d4460831106321f344ce885706ea0dca043c039028102162ba817e80f302cc4b8403380f225ec4c08033083225dc4c1897d12fe0fec4b885750622215c4f1408192fe0d7c3ee84590ee608141368a790d1101e64be86c312e225dc4ba897b003a260c4be8009130200cc20c80778d5225fc1fd89710fba116431b88c10aea0c443e683cb069a0c644ce885709121dfc373878d0c1501462ba817e80933444068403392f615b4688800912fa1b0c6d5898112e225dc4bd82db197e32a458283ad12ea2e840ad83bd0186260c35488c10aea17c42b28b8d0fc6155c511841d0ce619f400e8a9f05222acc3e683cb163a34ec394872311a600cc4b8863708b21f7418c834d1042025437386ed0f1a) (ReplayFast.packedGroup 6 0x1a400d809f0d560054549808d0aca33f45c68d05025a009200acb1d12e625f416d8cbf075a056c1de80c31952261460e83e90cfa2f6c55a88e313522a0c0bc817b14be02b40268d11018a2fcc00a4013801600444c2825f078600244eb8438802325d40098011130625ec0098007001225c44be8001130225d44bb859d003e23043618575003a1f341488229012e0dca008c98312f6001c4c0897112ee18dc000800912fa1b0c460894f028e00444ca401392f600242ce8981130600364a7803a801725f44c08971001625ec4bc897f0eba260c1888228801725e44c0897b000225dc004859d12fa25c400586c3142a25d42bb800d13061aa449288c1020602bc2ba8005007100364be800105b632fc4bb897b001a2a4c4b8800912f2004c50a814f0cfa32a458283ad12ea2e840ad80d913522a0c4c0800b0aee008469d81cf163a0e243618dab17e2005c00280231af61f8c4c186a91182021438d856519fa1c8c5c6804f037214f4034809f005234143558025821202840528056804725c44bb800912f2004c4bd800d142a25d400b800512fa000416d8cbf1526053c33e8ca9160a0eb45d0815b01b226a45418981001615dc0108d3b039e2c741b783890d8636ac12f8bf10c6e17c403c87e31b1a33f42b281b9171a013c04f80691a0a02844978341014e0294084802916662cc429e850d0e46008c3e6401792fa00044bb897b12e2002450a897513021b0c2ce8983003a005a006c97b0ada25dc4bc8975001200044be800b0d8626044bd859d12e200d40028291001a260c3548925118202bc2ba8038801b25ec005897d12e225dc4ba8009000226046d58b05075a25e42b38ba102b603646548bf101ce0ef4183867307c200940188035000a0a443258b1d1af61f8c16d8cbf13522a0c36180371a76260c49288c10f9a1ca4391852b06e616bc29e84670ab21644066817f196601a467e801b1a0a027c05086ab125e003448b8d111a3500e63e683cb08da1e4410084790c5209fa01bc00113020e3c4c14035930625d44be86c30b3a007400b4031802625d44be800112ee002c4bd894f00bd00a660e8a7c804b25f4005897b0be2260a011c97d113e1b0c2ce83730d160f1c3f387e50fb6077c45d827300fe035a010c953010d00665fd8014801725ec2b68975130600644b8897b12ee00740098981000225f400488c10d86070c3e689730b3a04440dd89790a562494148802106860b9c4bc89250d52086c23385e30232002c5748891013100861b981a5130e02ba00cc97112f625dc00e8001130225c44bd897d12f223043618a450f9a14d41228372802726044bd8985001216744a7803b1305003e4ba8ba10145002e4ba816b111d00064bd856d000225ec4c080090016004c0bd817912e225f43e9800f078a0e041c289770c6e11643ee859d12ea00944c1831100de25cc03582d900a612543a18aa90b4217e404481770ae603dc4df83e2802725c44be800112f625dc1fd898112f21d742ba83191305003e4bd856d130225f40008983062225ec4bb842b00160024009817b12e205e43e9863708b225d400c897112fa25ec4c0800b12ea01846d58b05075a2e840ad87e3000225dc4c1842b0012003c60e855b0c6e1f742ce883b0286024424781cf00460c5c05c8d3b0b4204fc26b8d11008900664b980190fa625c42fb806314bd006600c857510ad0066004817b12e225dc31b845912fa131c00c809d0dfd00664bb897108b225f43ee863713be00242ce82e904d229e40de80470101004e4b8897d12f626044bc80010eba260c1888228801f25f44bb83fb12e218dc22c87dd00121674347802112120352005c001130226144bb897b0856260a000c0010ada25ea000c971001216744ba897b12ee18dc0008a930016009400781330229003e0048cfd00ea00044ba897b12ee2604549800b0032260c0148389183a2c141d68ba102b60ef45ed8ab51466030c65483e907c210bc2bb897f04be05ec0bc803117ca2c743f1803517e62fec0338671013e00dc6888565171a32cc6c58dab001e00044bd897112fa2a4c2bb80871301003e69d8013001e243c096403792f625f403a85f1130500d64ba897b00020024549897112fa25dc2bb801912fe002c02989830052097c0bd817900621f4c1c082d90b3a18dc01280390316031407080a90b5215cc2ba81c7022a28ec05d403192e225f44bb89810c6e00242ce848f026601ec09f857509ae02ea014c59d130215dc032401992ea1f8c4b880090b3a25ec4bb863700022a4c58283ad1742056c1de80c3195230741f4897d00ea26042bb8dab19fa25cc58d80191076024424782950df6020c03d81d502ce04fc5f98b8d1a7632cc33883e10caa132c2178a47013e3414050892f0682260c03883891b1600a42f8897c805335ec05c80c6804b06d44ac870c801725d43f18cfd160a0eb45d0815b077a030c6548001001225ec60e83e9060e28cc1f0842f12e201d44bb898112f201f41c481cf163a25cc01c8d3b17e22a4c6d589831b163444005897b00ea17c44be400b9af615945c6804f196619c404f86ab00e500064bd856d015602544b8897d12f625dc4ba898112fe00242ce802500a600040bd8179036a1f4c46185f7015a0a4452f857500820f74021400192e225f44bd807512ee25d44c0802505b2))) (q (ReplayFast.packedGroup 4 0x25dc000897b1302002c0098015025634ec4c185f1118236ac35482db197e30746548b05075a2f6c03683e90cfa275c00880dd013625d45d0815b01b22f944d48a83002e25ec4bb8983002a15d400088c112fa1b0c4c086a9002625c431b80090b3a001c208894f104a051c550802f0e9a00141ee83cb0f9a1ff43f886e90dda01740e28328802f005c12f84071b1600740d28a9f079624944b98b1d0f162fcc6888d290031005e4bd8977130615d4000897d0d8626044b88637001225fc03b8311000a215c0a34015800226044c1800b0012004c0bc801112e225dc4bd86370b3a25f400a8017088225cc17381e90ebe25fc22c81bd14f209a41b181350b521b0c2ba80770622015442b84c70055005e4ba897112fa25dc000897b1302002c00880131306005436182e703d2007403b4015923600ca009c97b001216744c08983001b00344c2401192f615b44c1898112e225dc4bd863712fa00242ce801112fe1f7422c83fb0d860c442ba806b069a022c42b83750ee500464be800105b632fc58283ad12ea2e840ad83bd018632a4004800b002230741f4867d17b62ad447189a915062f944c1898112f625dc4b887e3002636ac2f886c3118235ec01f8973163a362c00e838f05221f342bc8d3b0e521c8c2d788d30a7a156401384751966) (q (ReplayFast.packedGroup 2 0x30744c1843700160e241e18bdb1b5617c42b6806d025635ec4ba8ba1000e0fa42b28d3b0aee056c65980690cfa2e3406c8cc71352116c5418d8b013e1aac358802d1b4626f449780a11a0a341c67e810900a2196c5f9800e801725ec4c0898300121674006400780122b9c027400592f615b44b8897d0012) (ReplayFast.packedGroup 1 0x4bb800112f6000c2b6897480032c141d6897112fa32a40048001197e0b6c4bd89810022026c06580dd000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000008000000008000000000000000060084010000410200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000008000000008000000000000000060084010000410200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000008000000008000000000000000060084010000410200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 58, 76, 86, 91, 101, 102, 171, 207, 235] 0x80000008000000008000000000000000060084010000410200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
