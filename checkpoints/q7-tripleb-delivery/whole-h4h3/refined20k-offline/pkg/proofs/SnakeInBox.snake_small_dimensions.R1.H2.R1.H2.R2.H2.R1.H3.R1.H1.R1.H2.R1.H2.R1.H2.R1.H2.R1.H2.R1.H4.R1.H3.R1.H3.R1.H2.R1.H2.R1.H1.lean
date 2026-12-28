import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742a81d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a472869)) (.fork (leaf 0x15623c45883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c63897)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a452889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c457891) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca354628c3)) (.fork (leaf 0xe61ac33863) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13625c49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021c436851) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a433849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1c22844f821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1f61ec3983b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb4561234)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x10aa13) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da39462865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1762d459833) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xda1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5602c)) (.fork (leaf 0x10e1a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12622c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2d45683d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a23346288d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea394718c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622b448831) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1c61cc35863) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc29833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c45782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21a432849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de39c63867)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb8569236)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a224446889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xda19416825)) (.fork (leaf 0x1622b44682d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234466851)) (.fork (leaf 0xe21a433865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63cc758e3)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d232463889)) (.fork (leaf 0x1ca1d436865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d439865) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x73066)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a473869)) (.fork (leaf 0x19224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc157b2f4)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239464869)) (.fork (leaf 0x19a2444688b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12222408809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1a433863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d639c71863)) (.fork (leaf 0xf21dc39867) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee1d439833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5588f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b635469853)) (.fork (leaf 0x1d21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x10ea1b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee39c71867)) (.fork (leaf 0x102a03) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb6565234)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1021842c821) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16224447889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622b45588d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344668c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43b869) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1151c7)) (.fork (leaf 0xd219422825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xd219c32863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x18624c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbf57723a)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63b47586b)) (.fork (leaf 0x11318d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646b899)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62b45588b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x128820))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1b432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1cc31833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xba56d236)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1822844f891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb255d2b8)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x179eec2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a453889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c64869)) (.fork (leaf 0x11e23445883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xc357f23c)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x14620c11803)) (.fork (leaf 0x1d22c454889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d639c718c3)) (.fork (leaf 0x108175) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e22c457831) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334648c5)) (.fork (leaf 0xd619c31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f636c6589b)) (.fork (leaf 0xf61dc3a873) (leaf 0x132834))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x16629c51883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c63867)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842e851) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63ac718cb)) (.fork (leaf 0x12223c46889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x106a0b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1da3ac668cb)) (.fork (leaf 0x16a2cc51833) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1101c7)) (.fork (leaf 0xea1a432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c5786f)) (.fork (leaf 0x114197) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1b23542c855)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x5b036)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1141bd)) (.fork (leaf 0xbe16c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3ac718ab)) (.fork (leaf 0x10e18d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b42682d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3346284d)) (.fork (leaf 0xde19c31847) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e26c4781f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2d4598a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219431825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae15429813) (leaf 0xde19c27847)) (.fork (leaf 0x15e2ac5382f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea35469855)) (.fork (leaf 0x1d21a432849) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb956b236)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xce19431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a228448889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63746d89b)) (.fork (leaf 0x108a0f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x17a2b44682d) (leaf 0x167ec829a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0xd219c32849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x107145) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844f899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c71867)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb155b2b4)) (.fork (leaf 0x17a2d4598a5) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1b232462889)) (.fork (leaf 0xea19422825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d439865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c63857)) (.fork (leaf 0xe21b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc53827) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19226444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11e88c)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 52 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x19a2b44888d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15222414809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d636c6584b)) (.fork (leaf 0xd219c31847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xf21dc39837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c456891) (leaf 0x180efa2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca33462845)) (.fork (leaf 0xe61ac31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba15426845)) (.fork (leaf 0x1de2fc588af) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c69893)) (.fork (leaf 0xe21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16a2a4528a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1021f43a85d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14224446889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233464851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1101f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac728e3)) (.fork (leaf 0x10d1b3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1a432825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc05792f0)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15e2444788b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239462865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1da394668c5)) (.fork (leaf 0x1762d4598a3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca19431825) (leaf 0x12581a))) (.fork (.fork (leaf 0x10613d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0xe618c29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d452825) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043f841) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbc5712e0)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16625449883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021c437831) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc758db)) (.fork (leaf 0x14227c48821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0xf61cc3583b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d236464889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d439855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a452889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15623445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc3d802fe)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45a839)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15626c45883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be35c63857)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12620c09803)) (.fork (leaf 0x1722c454889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d636c668cb)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc48831) (leaf 0x17d6f32a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16629451883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c638a7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842e859) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15e27c4780f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x10d1c7)) (.fork (leaf 0xea1a432845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5a034)) (.fork (leaf 0x1131a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbdd742e6)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0xfe17c2d84f) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ba3346288d)) (.fork (leaf 0xee1bc33863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1dc39857) (leaf 0x114621440))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x10f1c5)) (.fork (leaf 0xda1a432863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x10e1ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16eed629e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d21e434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021fc3783f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb8d6a236)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 54 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18e31461883)) (.fork (leaf 0xce19431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16228448889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x1da2c45682d) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0xf21a433865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844f899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1722d459895) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0x12689c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x202384688a1)) (.fork (leaf 0xf21d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21b43584d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x79072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15226444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11e80c)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44688b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1a433863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39857) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622b454831) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61cc33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61d439863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x20230440841)) (.fork (leaf 0x17e2c45788f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x110a1f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021f43a86d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10218428821) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e2344668c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43a869) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1d239c728e3)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1a432845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4688b1)) (.fork (leaf 0x1722644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1101df)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1766e55c8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x18628c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3ac658ab)) (.fork (leaf 0x13e2444788b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc558a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce19c31847) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3a472865)) (.fork (leaf 0xee1cc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e2d459833) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xca18c22825) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235462895)) (.fork (leaf 0x1d61b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x16a2b452825) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f861) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10c159) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13625449883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021c437869) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c22844f891) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba)) (.fork (leaf 0x16a2cc52895) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d234464889)) (.fork (leaf 0x1ca19422825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f63cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae34c63857)) (.fork (leaf 0xda1ac3282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22a453889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1d239c54869)) (.fork (leaf 0x13623445883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc357f2fc)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2d857) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2444688b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x18620c21803)) (.fork (leaf 0x1d22e454889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11419b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c718a3)) (.fork (leaf 0x10a175) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c4568a9) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31843) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f636c6585b)) (.fork (leaf 0xee1d439863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2c4578ab) (leaf 0x16b6cf29c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c62cc51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c53867)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb5d64234)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 53 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021842c851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14224447889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43b875) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1e62d459893) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1131c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x114a27)) (.fork (leaf 0x13225c4a889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec35863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x5d03a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c728c9)) (.fork (leaf 0x14624c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11d88a)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63b4758ab)) (.fork (leaf 0x10f18d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762b45582b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19a3144684d)) (.fork (leaf 0xde19c31827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be27c4b88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ca38c62865)) (.fork (leaf 0xee1cc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x16e2d459893) (leaf 0x184f02602)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0xda19431845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61dc39863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d21a432829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043f87d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb9d6c236)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a22c448889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63746d85b)) (.fork (leaf 0x10c16f) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2b44682d) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x109145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb1d5c2b6)) (.fork (leaf 0x17a2d459895) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1d432845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a473869)) (.fork (leaf 0x1922a444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc2d7e23c)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x10e1e9)) (.fork (leaf 0x19a2b44680d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45588b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1da344668c5)) (.fork (leaf 0xee1bc34867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4781f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c456891) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac31823) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc31833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xda19426845)) (.fork (leaf 0x1de2c45788f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235469895)) (.fork (leaf 0x1d21c434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1de39c638a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb7d68236)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c32863) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45588d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234466891)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1161f7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43a839) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1141b3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232463889)) (.fork (leaf 0xea1b432845) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c4578ad) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x72064)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15224444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15e27c4888f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239452865)) (.fork (leaf 0xee19c2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d459893) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xea1b434865) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1726dd2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d61bc35863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x4f01e)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043c861) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619431823) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a625449883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021c436869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822844f821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11a804)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c457831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13623c45883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc4581300)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc3ec43b995ca1f8c5cc87da87431d7c5c9876087132b8439d8b930e710e1e2418b51090908966b882251ae508fe11f8ae686ab0d54576423b84762b9a1c2caeb066a2d541984335866a2baa1c1c24515cd0e062b38af286ff0b8c16e81e280e301c43278aec86fb11fc2438083096a07c21bdc7870f1a0d421bcc1fd0d9e1c54364437787820ef40f84375901a203c57f437395ce16f40ce823a86e310c42b7436f8b32158a1b1c95f12c62bfa1a8c91106a10d764a9894d15fd0d6e5788a9910b227cc4eb4355838223b41a8c91503ed0d1e3b48b8f0ec50ce608b811903e10cae54b8a850ad50ca62cd8562864f158c192c36706ca078a0e0caed11d20704476432195ba0ff403680e6863b1bb43778ae50b322bc218cc35d06b6078a183c33b068207c2182cfad1f7909de13b8dd4860309dc6e942fd84ee374217cc2771b9d0bde13b8dcc8203040467342e982023392173c10119c50b960808ce085b3040466f42118422336216bc21119ad0b561088cd485a7084466942d18422334210bc21719750b3e10b8cb8859b085c65b42bd842e32d215dc21719650ae611b8c58856f08dc62b42b5846e3152159c23718a50ab610e8c36845f08bc61342a3845e3092118c231183109561188c168433302412a821917f50a6612a8bf6852f2b6c430429395b6217a148cad70c250a3e56b8610851b2b7c044828b88320422144c36303c50a1e3748766850b1db436987408507043456f427d9bce37a413dc2cd15d509de6e480011b9508e665e86db197d08ce3f387e90fd61fb40fb88af11662bfa116cae504e6088637987da80532b7c0848029021d086e0368068811b19840468ae4842f32bc0fe8cb08423333466781658dea1bdc572816515e1083665e8b33197d082e6748ceb031f063c3898ae08203336c1008cdc81eb320c07a8c848017002c64a8c83190a082c0058235046e32540808c4918b231ac0058c9718e631f2105cc5d165a317a080cc85190630fc5918c40801709dc080823718b608d46268233187a08bc6168211041a085c10d82210416002c7dd8fb91779002e0058bca8417082c5ec422184422f8a10dc21b17e1085e10b8c00841b08346084211845a307a080c237046a0874117823118de31c462e8c5f18b231246258c3f188230e46138c19020208641088bf917f62fd45f4813b17cd04066048c03180a040411c427798e6320212ac25517ca07e45f3425584222fa211cc69115bd08de62781ff18a108d610e82331875087611a8237043a08641088c0b181a30145fc8bfb17ea2fa409c8be6846f08c460d4235845e30a2119c233046208b460e4233845e30aa118cc1300063052117cc2103f6308a116c20d043a303a106c217041a2ffa10bc21b042e2fba10dc22104362f82110c221045a3ee47db8bba845b002c5e4422184162f5a10ec20d04322ff2106c217041a2fb210bc21b042e2f7a10dc21b043a3edc7da8bb8843b002c5e3421b84162f5210cc20d04222faa106c217041a2f7210bc21704323ed47d98bb68433002c5e2421784162f4a108c20d17b6084410b8fb11f5e2eca10bc00b178108461058bce841b08341088fb31f622ed2108c00b178508365e8820b95b22f32005cad5177d00260048b79001508260048b770015081e0048b75001508160048b730015080e0048b670015001e0048b4b001500160028b0f000d08060028b0d000d07fe0028b0b000d000e0028b09000d00060008b07000507f60008b05000507ee0008b03000507e60008b01000507de56d8ad715f507c656c8ad515f107ae56b8adb15ed078e56a8ad915e9077e55a800a83b325cc00541d792e2002a0eac87d000d073643d8006839721e400341c990ee001a0e0c875000d06fe4398006837b21c400341a790de001a0d1c86d000d0686435800683371c1c00341918e0a001a0c2c6fd000d05fe37d800682fb1be4003417b8d8a000a0bcc679000d05de33b800682eb19cc00341738ce2001a0b8c66d000d05be335800682db199c003416b8c7a000a0b4c637000d059e319800682c718c400341538c5e001a0a8c62b000d053e31480068283189c003413f8c4a001a09ec5ff000504ee2fd8002827317e40014137800e17dc0024107800e17d40024105800e17cc00240fd800e17c400240fb800e17bc00240ed800e17b400240e5800617ac00040e3800617a400040d78006179c00040d58006179400040cd8006178c00040cb8006178400040c78012177400540c18012176c00540bb8012176400540b38012175c00540ab8ba60022054c5d10011029e2d58008814b16a400440a38a7a0022050c53b0011027e29c8008813b0b64002409b85ae001204cc2d30009025e1688004812b0a240044093850e0022048c2850011023e1418008810705ec002407782ee001203ac1750009019e0b9800480cb05c40024063827a000202fc13700010176054800480b7029c0024059814a001202bc0a300090156050800480a7027c002405180be0012025c05d000900fe02d8004807b015c002402980a20012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c41845f78e862b821c6c38d15d917d600088348be7275c57845f193be2bc22f7c9d915e1081e1038ab68bdb275457845cf93ba2bc2104c2090b9d17ae0ff867a8bd323bc57645e791d62bb214ac001052917960458adb0cc5178e4768aec8bc3229457445df91462ba22eec1fd02850e2e1c58aec871f0e3c5764395872a2bb2216c2030859176e10087088bb307ec03440ef81de2b72073c0e715b903a60748adc86170c2c57445d783f2009a184c30915d10b6e00282da894b129457845d3895a2bc2255c4ab15e112a62548af08a8708142a141b7836e2b820d8c1b115c101860018060835b06b457041b383662b820dac1b515c117460fe86c88447088c572432f865e2baa189c31315d10c461888ae8861b0c3457445cd8e7e2b822e5c73915c117263a08ae08b6f1cec57045b1913a2ba22d7c8a115d10cde19b8aea865b0cb457545ad94fe2bca2d5c7c715c5042e0858ade8213042456f45658aca2bca2d4c24115cd090e1218ae6848b091457345a78d562b7a260c1fb0c8912ee3528ade877300242ea42cd8976130457e42b595ca1fa41dc403b95c21c44520873e807300ec01c8ae90c1e2b82118c2cd056a328c6528c9b193231cc56e811f15be320c6448c770462161e62e868318bd0ad615a8c830b0e2b746398c770462317405a8c5e8b3b099c12341af835e2b82177c2ef05ea078a2cacd1d0eea347a087c10f15bd16463b682868a130d1c284877103ed163e492892d15fd0cc6575832d06620afc02581f08aa3154460342b5856a32321eac3d51ef916261ea8f7a8b0f0ad4647453f8a7e30ca29ec53d18851616576884912ba23a22bfcae30c9a15fa2c1c89f15d115fe57187eb0f9515ee7a78f510af614bc578457d8a52146c57e457b9e9e297c7a843439c760d0c71e456f9ae21fbc6b945699d1a245c74745618f0607d40fb855f800a07c22aecdaf04d636b22adcd7f1b0235c46b98d65169235722acc92715fd15563ec8ae48a8b0c942a283ac861f0c3c57445278a4e2baa2a9c2cb095913d6574831316260c3a253c913121e2bfa1dfc8bd11820dbe1b78af281d7193c56e80ef162603aa0c3c525030e13ba1ddc887069b182c44e43338e2a1c640f5427395921852135c82315ce09ac1398ae5105a2b7a15bcae7049a1112156cae7049a08f211bc6f30ebd08d601581ae843b0ccc5754217894e2bc2108c52d09e908360fc860482271c8c38e81ea8203231c46181ea81eb2b7c1418b21022503ce1df83bb15f9033e71d834d1c79002e1068553020208441178ccb042e0adc156800b043a08d411b8cab193232b462e8c7301e6317464c8c2f019e2b72079cc37189603d462f8c5d1936326461f8c4101e61a2456f40f598b2311c62b8c6d18fa03d464842ad855a319c6398c7a856f31cc15b8c7d1926002c6564553841633d2106cd091a0e154c67b820d19f1154e1178cc705ae0ba4167c20b19e508be1678553056a324c11782b718fd154e65482b5191a320c6428ca719362cbc64c42b5845e31cc63d42318432318a117c219055a31a210cc2b50aa6155411782310aa208622aac53f1869154e29e8c448aa3154456f8c050c46300a2a8cc03009e30122a7cdbb000e36f22a6cdf5000a37da2a5ce03111a38122a4cec707ca3b222a3cf43092a3d121eac3d51eee15ec7ba43d587aa2bca2a0cf9d04123e7a15ccfa500123e9a15bc2ad18da0ae429e823518910ab615b85410a7e0ab22a0c53d188d14fe6178ae3186201c456e420b99d2082c573872719d5087e10f8ae48a7b30fc0458c408a7707fc0f845398dd21d9229ac57b14de15b2295cf1f099e3c82290ca3b145d14564738aec8a231f1457145098ebe05f43b145039ae235cc4018ae289ff3a347478433125e2bb2144c35f051113f62b48af2812f0eb404b83b2863b059418e86ef15e213d616584a289e725fc4c081ea89d31cf4570418f831e1c5c57344e782c2087a26dc4b5096e07c2227c0b70172078a226c44f089a078a268c8ad116e07da264c3070619131e4748aec898b15e421b856e897f290452282ab0615128678f89eb1e41126e495893103ed125e1838334892b14445218ae8892712dc0a58484891f2b9c1368183048912362a6823a89170b2c57540c395be0214061810e891312b459a84a687270d4c1c9404f809e2baa115cd71045635ca032c06503e111f643f81ea88e73dfc2d18f8087ab3dd47bb83d5150e2bb2237c6f315e111ae3b38b7d0ec911a64f689f315fd11864c3898503d5116e1988aea88af348c69c4455908607da088c11115bd114e4788aec88a310c41f04445847a2b9a221c4d315f910ee7ad82051eb910e621b856c88673a341e18e8e88573c7c79089f913f607da214c11315bd109e0fb884311e1109641288290505108e1a98568821b2b7c58f810c811b1c44517408b8116023456f44219cbe39d220eced504063b5a1f4cf8507d1106e56f826d02191056220856288032d842b543f78fc62b921fac4370ac90f2e1e58f9087d30f2c7c7439187222bb21f3c9e513c62bfa1f2c41b15d50f8e441889c87c315e42b643df93b62bc20c2cae10e7a061439d43c5878a2b921c9c5790acd0e461c88b5107250f763b7876687b72ec451743d98ede1dcc57f43d79e3e12e479043d59eea16047bb43cb9f12081c7c543c59542) (ReplayFast.packedGroup 6 0x1c5652085828e2729042d7c583173616ba384c64d11e51c1e573823b167616a2382c83d02c51c0e57286e70fd218120cdc19b02fe1812213cae9147221240b1c5b102c617821aacaed06aa0d4432684268e030d440fb88430bd11bfe27d81868dfb2bb44248a93098d1bee28b84ee8df31c4439282b715c11bde573824b04c2091237acae70496097c2d446e595da07dc1a8864d0bd1160654b858115d91b8e576864d0d5d1ab63568ae48b0b2bb454985848dc3166c57246df95d2140401b830a8dbb1bac30241b795c206c459881b68d972bb415483bd072904ce09a813315f91b2632987f30bf51b1e0bb81790bf11b16305820c8897262c579844b13122bc2361c30d169e0c4235dcaed0c961ae654986af95da212434946ad8ca61fac1fb8b910bf91a7605e869c8d57279c4f481f688a3114457946a98892111c0f146a7835a2ce40d741dd83ba07840f846a595d20aac287830a8d3b09941268183048d12262448af08807100c4ae8aec87ff1a744aa83ff15d91a764ac8ae8855f0abc4258ae88d373a6c74e84331d02398c736469395da2544263468d95ba03bc58e80e88d132bc42cf8161094514fe791853e8d0f3be478a46859df23c3a17ecee91d7a0bf231ace931d4d0b5616a8e828c6739a474146319cd239f2317ce411cad18b613e8e2a8c57385c715454f9c2e38c22a5c54f0a9518a66bb8d8c8c4f35dc6c946258a8e358230ecd4b1ac118666a58d6685b30b6469c420b8416345230accfd1a29184e1058d0e8abb33f468745498a92157431a8eea8a93152477d455d8aba0bf43198ebe8abb15343188ea88a9b0bdc3178e9485ef0b543168e7e85ab0b543158e6a85ab0acc3148e5885670acc2ae8e42856709f42a68e2c84fb09f415982d505ee377a13ec27d1c310ace30982b30c4e3692309c5a50c4a363a2d2c5610c3a35e22b0c5470c32358a2a3c5470c2a35322a3c2d90c2634ea16cc2d105b23492168c20b05a2344210dc1fb00260c6410d420b8576082c67f4027801e00340fc804706fe009a2a0c77b03da158221dca6710cd0a66565886485032b24507427f850209fa03cc5a500f1086610c8c890532151c65042bb84320aec2a08c8a87ab10ec1ea463d887618f231cc6390c791a0678e8f308cf73c6c79846799e3a3cba33bcf1b1e5d19d67788f068ce73bc478246719d6614f2337ce8b1d4119b67448ea08cd73a2c74f46699d123a7a333ce5f1ced198e71b8e4c8cc338e4726465b9c72393a32ac2f91c4509de6cc82768c9f366c13b46499ade360a322cd6d1b05190e6b78d848c8335046ab42e99a863562005c00b1a610b5e0058d2e84330b5c10c8c6485af318463c42b99f260ae2167cf931f3108be1178d18854708bc68b400b845e002c68d423185463402117c641059e0ba416b8231045e3322320c2a31a0918fe1518d0285733e5415c43cb9f0e0f2a1eacf7307a918f67b883d48b133dbc2c4463b9eda162221dcf41087518e679f843a8aa33cf42a846379e76154229fcf390a7d152631a8ee68a7b3b1429e43019d860c0220ecec1083a1524767441d883a3b7231ac6330c6a3aec2a48eca8c6b107476c46339d4a18c6748862f9cf618b6733862b9caa18a671f855d9c52153613e8e1485f3379417c42e79bc60b9a172cde105c9152e6ee82d484fb0bdc2a5854d1bb609f46f5454d8a9a37e22a5c54b1c0d09de6d5827685a736a416942bd9b4e0af22a7cda305650bde31382f70a9e36842ae8db08a9f153c6df46279b1618966ba861d9abe18666a486159a6e184e69082d99a1a0b461058cfa8577327c14c420b8a8e082c16c82d11982327415d420b841633b22a3cc870a83318463a425597ea0952182cbf304a90ae618282b90a823e8a15cc2b91f550c1618285470a823e822a3c2b91f5110ee21d8f590a8e3d3221dc43b1ec915462a88f570a8e3d2a2a8c43b1ec514fe29f8f550a8e3d2229fc43b1ec114f629e85491da514f620e8ee086030c042a48ed08603107476f42fd85fa152476642fd883a3b6a17cc2f905fa09f46f942fd8a9a380217cc54b1c1d0b9e17382f904fa37c217cc54d1bfd0b9e2a58e0c85cb0b94173827d1bdd0b9e2a68dfc85cb152c70542d585aa0b9413e8dec85cb15346fd42d58a96382213bc27705aa15746dc42d58a9e371a169c30105a615746db42d38a9e371215ec2fd057a15746da42bd8a9e370a159c2f9056615746d942b38a9e3702151c2a305ce08c466282d48547082c678429985320b9416982bd19850a661058cee84ab0acc29e853f0546095414c85508c2300e456e460f9d723adc3078eb707fe3ae2307c95515d90c9e5798597064d1566579859b064d154e7468e8f09fe156229ccae7031a0ada256c76d0a7110d657885970aa5050e0fe84350292050a21ccaf30af210e21c9caf30725122e1c98af2810f29745788a63091612b2034c1fb010e01a22eac1fd0326057c0a145bb946a29545174285850a2b82116c267045909e6135827886d32bcc1b4832888271dec0f68c9b19321adc2b0812b15b900262918009082616ec2ea4609876e2c841d8424195ce111459e82408acf2bcc2b3410d821a04422b5c56b15e5158e2b18af28adb15b457944a389462bc2302c7e115c9180e3ee8ae48c031f2c57145ff8f922b8a2fec7df15c917ee3ed8ae48bf3))) (q (q (ReplayFast.packedGroup 6 0xc1c187407180e22b72448cae10a022242293c45b066a149c13d85ec9127000c1e681f0912300dc0d744c995d20b84264487d82be128a43dc00303ed21e642d85f490bb216c42e85d28d0721dc014809703e102d605a868315bd072e2f08163039607da43bcadf022e01fc087487581ce015c07443ef89e21bea194caf306510d3e1a780bd081e0fba439cd1d1a3e07b40fa81f090e3106404483ac80ef06bc03b81b090df059437982168f87046c08e8afc8ed702740f8461395c21b6451d85b687eb2bcc2bc83f48bef00bc0c581ae8577086415d87dd19050e2e576838b16be0e322bdc20103ed0b662bd87c284ab08e46858add04aa31cc309845710060b62201c57b08061dac2fb477f8af61dfa393c57b0e4d19c6201867085fb1dac20182fc8a7f15ec29f454984721dac20187210c1e152478a441d8806107231fc2390c7d152e307854a84fb08e4307872104fa38c2172c60f05c9169611c87210b4a364a173c60f05cd19563078654854708e41514231847208c2105c7210472082a117c239045d18b639082390c1e18b2312c2390e4218922b0c2390e42158217bc7210c1e08e417b42b38e4208e430782b31cad21b639082390c2521ae39082390b4a3632434c2390e420b62168c2390e420b4215dc2390e420aea10cc2390e4208622a3c2390e42151c6b3464180161902174c00b05d10b5611c860f0e420b5231cc57b0c710f562bd83d48c7b15ec31e45518af6154231bc57b0c6d19d63b586748ce71dac339430188060c0229ec4031d6a14f2433c76b1dd90ac63b58eee855f0abc1588aec90cb2b7408c803101dd21860b085dc85930b241d6403d835e00f40da485f832606540f14855833a067c0f148538ab635146a74801946228dc57f47fd90021ff40fb485195be10640878283010a011c0f1484f8c0e10b457e484d95c209340c681ae8d87179c5cd85e281330f1c04c81f0879f2ba401686c2878f0f1c1e78afc90972974578407180e22b8a422cae703120ada41dcae515421bcc302483995ce065c41bc26504851f9e78f87e71e4120d65738267016216a2419c72104720b442ca84568c370ffc1f8894a8c0f0cf419f8afc841b186c303820c9063389c5758e491c9620be1a18e2f1c22386a416ce451c8e0d0c708862a904717ec5cb855485af0f94196400b84720b5c4168d0b1052208c005482d8546002a414c7af19ed1dae771844b1dc908e665e8cbf0ed608e4571476b829a2b822bdc57b15d51c8612a8adc8c1f1c84576876a88072b74307840315d1208e118822e8e031c0457647318cfa196426043bb849a1cc43888ae0805702c40c5802a837f2ba430583bb037e160a40ac18d1027147c27748078cfe188436248038b2a33e23ffcaf10596147c25147f78dce1dec3b347f584a60c142d547f395da1934498851484230844578445195e6165c22847e7941628240fb448f95ce02c424747e583d6044c3f1c67f0c4208323f0c8370fbf215c2fa47dd9936047c64c41bd837a173a1f7c3ef07d51f6e165840f076d1f6633e867f03d51d56576875515d11f46570877100771c4401d46f183d6118437883788f9f038406d838c8057011c01585d6827704ec09c84ba8b4f169c0a084ba8f9b2bcc55185ac8f97160c0df85b0858f2b84388828480f70b1c14a406b80f601aa0dec1bd0bd91f2635a86b315fd1cbe3b686e70ed117de7398e850e5d177e2ef85e0868b0d140f8428595c21db4369828516f617da3e3c4f115f91d0657382650e811f163b681f68f873c6434087270f833cac79683d71e123c4a3dfc8390be91eee2ca8d268ea32b8c3f5864d0bfd18067368e811d2d17fe57185ff170e180210ccc7304310c16126875115c50956182803904a91ee672287b59c3638ba3d8cd1d0f16347a1e0caed00de0f041c847af9a3a079468f47ab9d1a0f4c74741dd95c207c40ee87a7806206da3d2c6e90b9e06443b344ab95e2085c5aa84aa8f473bf478947a18e721732398c253049a1cc23cfc2cf0571053e11b86f3029d1e7668e87831a3d1e6e6a38d4e8f272bc471d80cf062e136c2e942b5856a2b9224dce8d09363a3a3c7c17102da178a0b9c17902e6178a0bac45302ea131a15ac6e705691e36129824d15c2290414242f385e60bb40f147859a3a1dec68f477f95e23c2c1eb86771e2e3cac393476b9bae0ac46ec44039d6e100c75c47219bae0abc6ec44b389661c823aec84913611d6e6b887fd1ae51d66128824b15f916b65d885ac8eaf1bcc52e8237029f053c3b3472f8cde1a6c3388eaf0ce60c0439747478fce1d1a244c48915e11d5642185e10396114a2efcb7b0bbd1d4e42181a708a51b7657287e90db91d4636c8ae08e9f192c0f5474d8b2e2a9c578412b99363264095813103e1122616484888e9307a42a147478fda2bfa3a2ce851d3505a60b481510ed101ae03585d88e873a6c7574741832e08ea2e5cae10e722b842e58ae68e7f099c11d473d81422bf20a9c5b702a6172239dca35147e2bfa01dc03b0e732e1c274473594ba08da398cae10c1a29043b884e88e5f19dc77787270e5b3c04395cf171e551c9e31c8637079618ec16783e90571123e2478ae68e4312c457e448f849a123a38dc7eb03ed1c661378afc8e171c2c38781ea8e2f353c6b245cb8b961734129818f04891c4e574860d0e25) (ReplayFast.packedGroup 6 0xda41a9897e93032bc457286f314ba06f228acaed0a2a2ea42f3497f95da25442294885910a0c124becba7145d21f652e8977145d201612c88050c911aa657886a9059621f22eac6a90ba925ee1ef8ba10b9d128e1e6892b094521c6165859f10e1251e15e8d7b1b211fc63f885da85a7052423f4059871a01641ca416182c2050a15ec675057909de33a86431ad609dc6bf86551b2a198c1698421102219a471988eb1c9219dc72e89470e4d152e33a854a92f319d4169464f8cea193a316c67504ed15ee33a862c856719d415944a38af607c216ccadf0162047c08741f59e122bc420e8f1705b21a0477e87271dea1284795407595e20b2c21a8075094500c601881f5036115de2bb820887030c941c048af95ca2094379865310450ede56f8089115d01561db8055075925d671a883092e72b8401b884c8da3260436849718ad239e23cdcd7f0ab615bc3cd496f95be013407a48398f56126c00184da8ffb1ff4571474195ce20e459487408f2334743c88d1e8eb71d6c571496d9afa351430e48df82a6237c2e445ed95e217b45d585f292d725944b546c39e4e3ca42508ef50d090d1678f8f2113f61b0a067ce3b1c7a033c1a2496b8fb207ac442894a829b0534571470181fa041c380496987fe254436f43638ede1dcc1b1406795ca099c1118067043d259e0588ade8107020c24349638c4222d24afc267043d0cde3b685cc80fb01f4214421d95d60cdc58c821c89a338ec2688e3c92bb1b4c3f4876d0bb505a629d8168913f101444f495b8316009a378c24d15c22a4c37846759b3e09646ce422f8cea08bc4ac8d12845f08bc69549599a3a347c5a18d0a86af394c728835711922bb2361cf1f0d863c82252c81d104a129457349578d6e1af40fb45a78cbe169a4a9c3eb07e60fb457e44a581922b7a10bc013001e2bc4354859902c2085a108caf1042214b41658b69094925262d585dc928f39c47958e851e2e3a6c48b889c8f5f33e430a8ae11a4e34a43d78d0b0ab9251657380bd049a08f6573823c8e7f1cfc573493d907a04042fa493b82261d7a47ece971d3215a473c863091df29741d0462395c21db436a85c8809f188c0278ade919b2bc43798a5d0bd922f61ab88c515d922d641282368c932b9c2228b2b0485190e32486431ae235cc6b48d5d1692356a226c5bd089a158a453c5ab0af2159a2c3cadf1906161c10c46c99c7638f41a188b515d119ce4df8ae507ce1aac4e186c88ce323bc57942b18ce20ac229ec53d05610b9629e8672857b0af417242a3854634aa33ac22f1a590ac61588674883b0ac478142f9883a3a4c75642e785ce183c17c8e2490cf0b9c710481185ce387a20ec41d10cd0c0675883008efb10cc576849b0f021df42a9452f8a5e2974578452f8a5e2baa12cc81104b22b72408cae110222b8a293c3850a4d201e27988bc80f7005403d40e381c623323d2c7a515e11c3e07188fc860b1c3c4034253849a094c18285c890f729745788aeb059614bc2514753849a094c18285b68e3f1d4c57646f98e3e1be234ec5bf0d390f864c18af313120f8210dc00d0435035e07280d68d87135c43d4651914e2b9a323c6c315d913063cb86470ca213022d7c5af15d101ce0388ad500e51eee3dd86158c7e185249cc01f00320dda49ac26b04ce208e4118ae48a17222c44481ea8a0b142c2828afc9267093c57e492f95e616f42b24921889a0a5248ec44115e124664248ae8922f3abc18049118896260c2b24909832a012602485d6917b07ac08986ed0f2a1b4203dc6a900f51f3657988bd150a1e643e646d18da21742480c1bd03ed23f606a88bb10b623322d6c5ad15e523c642c875703ed23be2b285d90b551fd606b81ea8b5710f421f81e28a232b8c28885aa8de32b8c40886d90a221fd206bc0d7019a1e5437840b5816a2b72476cadf021e2c5c08848eb8ce219ca474c4a115e1239e46588cf15f90b46168886908ae1ebc685442995be043c58c842891cb3a5c471c8671d56107220dcadf009a106a3e2c7710f89237e0c881f691bb008400f812b15b90886552822091b33a143a1c743060123561eb842b15e1233e71d88c11c79233627988410be9232e71e8e3b06922baa1a5c34906962bf2460c34b15d518d631a82fc916f23241a98aec88fb221423e460395e615945b1856a8b8317045638ae68bfb17f45c686028b031604571415d95e212dc0ae84aa8dc3194c37048af95be099c08748ad8312062c0f14511972e1442097c4b3025204bc26d409b813607c23e5cae51ab615bc396cd651af50aee56e8c73057508ae31b82b10e59078601881e103710896115822515f91f1e3b686e70ecd0bae0cf800d05d600b445142cd82360474166833889ef13dc3e3455b9b02156c6ad8d6482d3160c3e5816903ed13161a9859b0989229e1218b290475229635585ce88b72bac10e8b5308b5228e0f1844f0bad139e572859f09cd1b6e05f88a088873c7c790852b088513266b887fd1ae506c6570824d036107ce57484f9099107be0f781f315f905360a686db15c1228604285d890f712e426a8af103e227e443d489f87f22bf244ec2b11e01226e0b084aa85532bb4154838e82170424593810a87630ecc5a983b080cb06d401e8064871f2bb41ca8b1d071d226657885f1171e17ba086c043021922565748145006e)) (q (ReplayFast.packedGroup 6 0x1d620b5cae515e216440a786f302d607dc3c785fa8ea72b9c3a9848b15c91d4e12c8ae30db21d4c50081530c2219343cf86ab0eb91e7e57483f106151bbe42389b08c772af4579458982162b7a29fcd710f7635ca1bcc6ef06f1023e11d808f08890fa6118822f1396354c6898d27138e353c3ef85470ac235f46cb8979102238cc72489c11b220af470d8e2f1c8a27347398e851d36245c44e8f171e560ba4321864f0caa198c333866911d619dc5728d5d10d6152c315862f1cde3a0474b88e31dfa3c4c793855107aa0f2c3cf83e90c7616247b3853f098a1a1473189ae92bf2afc573472184720bdc73c85690c691b0e7848eff0d863c4c390485792be2b923dfc8570f7d174637685d093fb10844fe462395c21c4451d86228a1316440fb861f0a111c8679687208ff31fe457f4a0984d61942500ca0115c5281e3e180f494032a4c36c851093fb19a447549f39a1627ca3dcce2715d62ba470983430f711b4638e86ed0da127ce436880293db1eac0f883cd9d1a0f34747480388ae200c168482d9c4e2bac70e8e2f1059224e7468e8f0f56224c24d49eb9082131a4f3c1b50f071dec3c181f693bf18840f549dd9ae235ea2d6c799154216b24eac9d515cd0926573824904be090a4edc57b0c5d21360a4884c93b33a341e48e8e93af27c44fb8afe931f263c57849d584920984121499f93f207da2ebc14d0e790c8e574802f0bae0c8c187477f8866398a390c5510c7a18ec1e583e90f3d1b0e5788f091e261b0a33ac63b07d1183e2c68aea84432b9432f88250441163629186068a9b2bcc2b8858d0ad511ce2b8857515f90886572881304422bc21abc96512950aee4cf82ba83eb11cc0fa42fd88e610743bf42d19a66267c168423986ae267c699867505fa183c39082390a9a3a9a13bc35708e609da12ac99f1a660952419cd33133e20ca201c4730805273e239877e8e4f11cc393454986ae34cc4cf86750a9118be1ab862e84fb34cc4cf867504f916964cf8d330b49199e1ab866688430d5c210420b933e082a2bdc99f1a6615ea312c99f1a6618922b0c99f1a66158217bc3571a66267c33a82f690db267c436486b933e34cc4354869933e34cc4344219933e086222bcd3308ad151e699899f0a8d19066998640801734cc0058d411ab10b561ab8d33133e19d416a43cb88e60f2a1f4c47307d127361ab8e5a939734cc69f49c79a6634f24e0c3571cb926f60b2876693772bcc2b8858b0ad926b6310893a8e371fa438d4995805e009a4c8c1490bb9263e55288cc82af055c2ee473d89061cf423f80a70905029657985710ada029424342b39a660d5c4cf8e270565001e0038afc931b35f46a3861c8c4f189c15e498b95c200dc44c498187ca25941d7489995c2052428781ae80b728ec4be404b80b6012c04d4417882e0ee2429c465095d202630681f68fdf21244bf414582b205142ee47e395d2143c184447388e61f8c5788f7f154e3e02239c47315c91f8e7bf85a11f010ba66998d3f05d11f7e6b5855a8f771fbc1148ae48f67122c0d38ae50e9b165c3a688cc8a2b2b946ae8d6910a50d66579857906b21592245caf306c209ce2cd81a795e6263c2b1416b834e26044ca8abd04e6122c0b585150e6d1eb674d89908f53227478b448b8f5226b424547378e6e2bca3d4caf102f629740de4737886e1eb2245c273157a2bcc4c084370f662af4579827315e226544c08a5d037a1bcc21b898d09f205940d389bd0e6e1f7c0f581f915d60b842cd848b12fe114c1ff8ac30b822b9c301855912be06742ee8adf08ea1ea43f147b395da1eb6579859b09151ea6308830a8e6f2bcc2e08368851f0d742294273930234cc5788a5d037a1bcc0d38995137614540b589ad02f62bb44de8ac315ce059455e87a915e6166c4af85870c7e08bc69f8adf0f5a09cc2e08809145e262c7098d5d1e663da407e89c116d62b8c6a283690f6619046b986451aa618b46b486551afe36544bc87df0fca2264308828f0e6e34f467b87ba93832bcc2cd84fd0c0623241b385ab03f21f7c0f549bd8e46044c08087de93772af457989810af21704211498b932a2af40d3898113162af457989810af21704211498b95e6262a046ca41011926de4f38a4b136126ce314854a83e72ba40f8803303e526b64d68af093530aac4d948999ca6226471e81a71d1e2654731851508a625fc3d989371c2635cc6a28ea31022353c3308d65084235ec6c882bd1c3625d472e8e710cd626a47368e5b1c8a389c71749a9834e3a3c7c0810701fa2bc42158f091d0e3a6c48b853d0cee07d439388e31e563a5c78b8e81113a39e477a8859135126ce2bc848680d3078c227832500d126be3188634935b2974285817b037922660d181cd113126ae6b882271ae51cb61148d451ae6353c39649a993ce2262123c267031a093405885bd048d069e0d381d51131269e64d8c990d821afc57f49a58576267e62e80b518bd265e6a88d6512d926560d081c9113126364c0898d0b8215e453d8422931b2ba44c6889903aa260453d898a8847166c211495f8112257a4c9c8111c65264648b822a901336244048d86910f220444381ea931b2ba44c6498f96d613f24c6c9810b36069c53d898b06a615e42e084fc9317166c57685c1131a2dac4c584fc931b0da44bf498b919225fa4c4c5bd0652) (ReplayFast.packedGroup 6 0xc8e57482e306451d7601c80370b611cc63cb873083df3a3474789ed07a20f240f742db86760b6a3a7c08507591d067178d91057a386a26cc4d91e411cae37589e90dae1c9e3f485da8dbf115c6a846c388ae1872351c40f15d51a0671d8e3d0d9222c457f46739d1a3a3c3d584a28c770fa4471462f9c3a38ba251c9310945184e74086119c8a2734736460f813e028c0da45ff905a27322fbc14f09c109e6055852f04f1175e68e8d1f10e614de0ff87828a67321464186a3116909fe6a885d684f3028c048853304f209fc29b45dd8bee2b822ebcd5b0f9635944c645b79b220af22bdc4571aa2359228cc04f116a2b7a033c08900cd0c461888ae8852b0b1414a44e38f722732188c313162a0c421f3ca3715e220041f38a9b0b9d13863d2890089bf19dc44e872b0e4d136626a84d703e10206040851f15d50fa67378e8111fa1dfc74b437980fe23b218dc84914720c6a040cac30101009e016802686bb0d841f880bd07d5042e044810a848f0c14318422195222a3457f41c98af60acc31780a586863842047cb7f06a90206040852515d5020655e84df09c202042c086028103020457886f309c62b740478ae112d22b9c1268abd0c76137c26c84e509c214bc32884450c92180c13580bd017202d456f81c9048e2b8c0528ae30102091c27084e515ce2b740478ae1049a192456f84e312d2111405a8aeb017219441358abd0c762bc426f84d903fe1ab445784c10f2a2a9c2b18353064a28b40ba82210e6a20f44ef40a5814a220c5168a290e6a1d9c3108697104615e45538563064a07f40a4860f13cd02962718add15c22ba436f84050ae22b8426c84e515d2029401b80910361091e27284df09c22b9c56e808f15c2093422280b90ca22af410a85590bba0522040c4e315ba023c5708969057618fc11789cb0f5e271c6aa8ae7049a2af46c4863b09be136427284e10a5e2b946ae8515128a08f412382491b2a194475180b7017202d456f8c8312f209ac0558aeb0df607244b28e790652166c2ac835315c602044418a2d143235141bc82bb0f5e271c6a78d651cc6180c713863f045e0ba44e58d550c8618b41738add15c225a47b48f09020a03b4083864d093613242f18d7b02ee364464d82bd04aa219c30e8e330c52196c418854b0842270441686691ce227347428e6d0d363a0448b8e970a7a238c20e8f170d021b0c31a8631131615342ba835c86f3262c0a48755036a25243c189bc86371b5c4d8408195c22ba427a86df04420c6c2028081078e26021aece1111ce0c16315862e84432b84574889511210726515894a834320f443c416b904a1ab2047cadd011e13942708650811f023c2c08abd09be1384301408f811e1494575408f84d62aec55c808f145228b455e8af109be14bc2c881a115ca053c37987670ede1dcc3a881f7037a2a9c54d839307b20d740b541a184d6023c5148a2d14562af4573863b15e22b7426f84e10a5e099c12f8adf0652180c1a98ae30a9a15d40528951060a05ec28483790c1d05ee571864d02e617fa0b5c92308a607240d083de81272bc455288f11199023e55e84df09c2023c2c08602811f023c2928aea811f2af427084df15ba05ec5728ae3172e180c3cb879515762ae42728651015609ac5148a19145a28ac573863b15e2136429786f30ece15d42b885790a322af427084df15ba023c0bd8ae515c62e5c301863b09ca28b450c8a290f2e2bc4328826b0e6a15e473185710aea36242b782bb0c7e08bc4e58d451aa6356c6b48d7f1b2a25e46858d130b2a349c4e38d4f0f96364415e88670a5e1bcc3b38591029e126c17486430c5a0b9c3ca8abb15723a8c5158f6915ce3c2426c84e30c422bac71381eb1c66196c4188421138239c4335809315ca1e5c3ca8af10e6a18840f5814f172e1b640718841136219cc4df894d02d5024e77a88eb07d22ba470980a50f720d0c04989cd193239b47438e9b122e227478b86810442098c64142219ab6095430e86290a9618ac31786331d2e238c36186350c62088473c451995be02c44028263056e14644a883e902d607ac54d860b07b2184c2db82030bad146626c84e315d213d42c68aea87d325443f0883d02ea1f120bdcd4515c6023c55d8ab91d46139456e84e10ca202ac1358a29143228b45158abd15ce18ec7848af118e6137c271852f0e82099c12f859115be320c194860306a60d9c1b2854d0aea239c0528951060a146477a817b0a5e2bc45168a2909ca1384328826b0a323bd4515830512a2164455d8ab91d4628646c48ae71e12137c05a844f129607f44b289611c4e39e4307850902ea0fa441e874e82f70adc222825907760d5473c861115e2210c38f860f131205ec0ea83de8c2314240ba875d0ca22b9c1338c830e8209ac6c4864d0c8e249449683d90ec613a4713804f0c220fa4451475d907a1d4e3ca874f8f2e07aa307c7e10e9e07021f4c5951a1603b432681750936191c0bb892d19360f643b381650bba053423281490b9a3c7c67b88971c220fa228cc6d910921b8c4db8508814b13642718ae90c1e13d2047c4e1157a137c04785810c05023e49b84e50c762b745738ae309c202f40478445056e1944055826b145228645168abd15e2137c26c84e30a5e1d4c1ac80a509c2122a052cae5172e0d842b180a5154e05ac28c8953080e)))) (q (q (ReplayFast.packedGroup 6 0xa2412682410e0e02ac135872515e214bc57285870f321bcc31d843b046e1a8c3d982790f4a208c27081bd0b9e013c49b827b0b16022c0b8864d0ca6044456f84d70f1e17a42c08a8d107a19c414b80dd10c6082414087c301422832307c0310c1e2b9c2e38abd0915183e0188ae70b8e2b7457080bd0c1e09ac383460f95c62b740188ae70b8e2b842978af115ca1bcc5728af10c7610ec30287eb0c1d18ee573824d017a26241208725029d183e57886dd120104f60f5813d127516b62c788f28b0f2bcc54285ac88772a9c550827995e60d840d342778cca09ec21d829682cf0be40fa414182ce05043b041db8402033a018cac303863a8c7848af119f208c411789cb1a8a354c73c82e915c214bc7998ae71b122af45798f690b82076c2cd8031157a2bcc2e081db04f100c62998ef5034e0d4c1b383651cc622b41248add049a20d415b86510172263456f858704d602ac13285ab131605244a487af0a9a15ac708860f02ca083c71389c70aea11cc3b3875f1ae2353c47389d90c3e09dc78f84d508be00c220ec56f1ab909e667c8231045e0ba44e58d451aa6190c6c4862d15ce2bcc4c089c71a9e1f7c6ca897905ce2b8439282490b363da47518e791e662b7412682b70ca202e405b80ab1c4e069c2d58353064a15342b58e63131605244a485751c22183c10a820f15fa239c4088d5d1ae227643318e331aca35ec2108e491b2219a44e082bd1ce2386c7428e2f1d36391448b841c83b72af457985c115ba09e45708ae70306076c3284533947225dc4be427995e2070c44182790d723bd46858add19f208c411782e9139635146a986431b1218b46ad8d6915c62b942b78d7f1b2a25e41738abd15e617047b48ea31e1239e4570852f1e662bac71386c118e60aec3d7855d138e353c3e58d91057a219c719865b10622704333863b19f208c411782e91396354c321862d1ab635a4572856f1afe36544bc82e710ce389c719865b1062270433388830d723bd437989511d463ccc45a88250c3e18843b384610e6222d464185330d291cc629d861d0c52152c41689cd08063c8421586ad115e1e544df893d03d518ee56f8c850fba18ea29dccf911fa2b8226bcaf30af215942d5806d1141135678f8f210856135c26a853a8d83389c5758d0b19f208c411782e91396354c3218d890c5a356c6b48ae50ade35fc6ca897905ce3a8c7848af11cf22b84325873105762b7c64287af0fba271c6a787cb1b220af44338e330cb620c44e0866718e618ee12a861d0c52152c41689cd1ce6100c7428f1f1e4219bc34d89f909aa23ac48b85d703ea072431d46b9947221f2260cae10eba06da13ccadd157a2bcc2e0827915c21c9405a82b684f32b7450b87251a8a2b8c55e8af30b823da40e186c112a2220c5708ae7049a1c946c48ea31cf23ccc13c82bb19f2342c2ae8231045e0ba44e58d530c8618b46ad8d6915ca15bc6bf8d9512f20b9c3d789c71a9e1f2c6c882bd10ce389c719865b106227043338c7315d62b8412689511e122bc4325873109822b7c64280b10fba200c30e86290a9620b44e68e731d0a19bc34d89170a7a07d447183e90392347468f879d0a821e0c21581171086100c3ae8ef50d1a1ae213cc113107a19443ae81b704f21922400c00512ad1b060ed86508217042c56f41c3957a070a300caf30b7e069a0e1cac315e6070c5728ae70b362ba45708add006e09342e081a706ce0d9445686008d6f06240c589b71159180644c898c883b14f40fa89cd0c02238a114cd5d1af625b44d784c8844f35c46b984c90452089c2af43e7883a3c5a0e1cac303850d7620782df06b9070e55e8ae715e6070c2df8ae915d6103c16f835d15b9070e5708ae90a1e3a8c0e18ae30ade2bc46a28e790a5e3ccc5758add18e60aec01b87af0616271c1ff83fd1a9e0f9c2e08af287cf0f9c24787dd1266321429988b5174e1a521f3ce6315d22bac1a18e271d463da46c4856f1c263c245788cf9046208bc4e58d5305d214bc7998adf190624cc64d8c9911ba1af435b813108562aec4a286bf0d822bc44bb8a9312fa268440083e708a624a44ef49459dea09dc4a28e8c8d2b1a544a549df8dd6255a499ce1319f208c411782e91396354c3218d890c5a19547138ae915d60d0c33187df1b2a25e44088e331c9227043338f6915e62b9c57082d10c3235ec6c882bd0f7227347398e850cde1a6c48b853d03ea238c1f489bd0a9618a430e8d5b0b36069c1a9836706ca398c4568e6d04923a0474b8e8d1d1e1eac1e689d907a221cc2b08d0b124614c428e8933048526f67098ae915d6389c1a18304936f0c9414a49af8f3a115a0e1caf30b822b843928ae715d22b7401b824d056e194432480b7017206dc4c585ab0386156413c498d95ce113c15b498995ce02f415b4981934a1eba09acc9b026a32624b4ca0715bd25162518e8e87933a3474783c907a22bf2491c1db1a1504b6096812e91fb115c16884131a391776570850f0bb90b266ca89788137165c0f1832505910146028809a862f349c4e3430b862e0c2a476c0b9064522c60c4816080f70dfc03d474f86ce1d3a1e9c07f07a60eba44ac5411a3d224640388798c961cc203dc32500f6078a3ddce4513991e7e10089568eff34742098d1e862f0c5c18447419af61d021d8c55d08ad014e029805d0761) (q (ReplayFast.packedGroup 6 0x7544b284d7016a1f640fe827f15e62b9c2cd823d034e062c19241d595be20d40fa8ae5119a242c5718ae7049a2b7c41a8ae50de602c449a870681932b9c0648af306c2112c245807111420754575448b95ce032457985bf06c2112c1948ae5154a2b8c488870706b2160449a88f90bc50ba65798ae715e22b741748ae504fe2a944668adf12162bc43798ae7017a16fc383893515c50ba657985bf091504f613589350cba04f215dc9650fb2135a13fcaf109822b8a0facae7154a241457284d704ce1432092cabd15c62bcc5748ae715ba04941ae8aea824b00c42b48e131b1233e4118822f05d2272c15d87af138e3554321862d0caa2b740928adf0fba2b846398c8505a235443ef8d9512f22044573824d0b0e20d413f8d91057a386c71a865b12ea2704333859d1cc639c43358ae50ade356c7518f691e661ee44e68e6d1d0e3a6c48b853d03ea238c74b8633137a152c3148d450c391676574803707fa143c1858aea8b0f1704579412580622bc42608ae915ba04942e08af28a772224387412595e62b9c2cd8ae107a6069c1b383650249143605a870689c32bc4552885b130a233226bcba71295131e47a88f70bd913065728aa50cbe20943798822800f27640038552836b2b8422f8465036706d458881b28947391c4e64031958600c21aec5bf06b9100e44e89ce87d322b42ce43d395c209340c4898a858710746bd42818e4a25f2018c031157a2bca054cc850431012e025833905861822018c03101522b9c2df83610b2e10c455e856283ab2b9c2df828081532b840188ae7015217042cb8abd15ba10c42b1836706ca22b44c68160838722b40b0898c824b22b44c640f788ae001439688728157326c0928c98815300c4054843107ae3bd46a28ae30156165c73c8aeb0a5a342c15d85c11d4636247998abd1ed20e4c55d8ab91cc6389c67c8231045e0ba44e58d530c8618b4572856f1ab635a46bf8d9512f20b9c78587af0aba271c6a787cb1b220af44338e330cb620c421089c1080639c44e68e85105a19bc2a588eb0c52273c30e889d08ae245c68f87850efa3a6a054c0a9157a2b8c54988491472220c4a88d451b122b942b78d5b015600c42cb8ae715c22bac165852d0b82342c56e82bb049a1d743d789c71a9e1f2c6c882bd01ee33e44418aeb0576157457088491472254456e875d15ce093463982cb1526165c7998abd03aa320c20c80b10386109c21883930dfa1fbc03883d310ca03bc25180f9075d07567b48cf9046208bc17489cb1aa6190c6c4862d1ad235fc6ca897905ce219c7138e330cb620c44e0866715d63a8c2cb8e7915c2127c30e86290a9620b44e68e731d0a19bc34d89170a7a0bf447183e908620e4c7318e6d1d023a5c74683cd05ee175c20281c881ef2b7c20c80b103861d3c21384310726075437e87ef06ca01c41e988ad0ca2219407784a301ee0eba24fc4570a76347a054c0a915d5101664d8c990f3e04aa054c03115ce2b8420280a90312062c24840a9880a00c45738add0b822af405444918b822af419341c38596165c0e1848788321d3a054cae1049a02a45744405806210c2144c88b1112201a140c989108a0a22055cae701560a041b28ae106ce22b40188add0b8226340b0429795d200dc202851306150a062e080ab0062126455e8328815700c424f859715c62b8457280ab06c20a0420883ad01160a5a17bc843125625fa14bc6f315ce03242df843b126a1c1a144c2f30d6d0a0656f8aeb15ce02ac2df836115ca00c424f84990b2e2b8c20783ad0de6209404588231542158a055caeb0b8202ac56f8031093e12642cb8ae715c210643a78abd15ba02c40ea8365115a0ada12bc487166212020eac5970ac5070e57380b1006e256c03d884482cf03144ca40ab95d600c45728add0b822b8c43c849109322b9c570852f0a5a1bcc412816703860d9c1b288ad01562e9c5708ae7049a07544a88ae5104a1bcc5d38879142e1c8c38e8113107a1f8449e84c113a622bc41187830ec21a5c348894a83ab14cc5178495090605244c641c3957a165c2b1416780622b742e08abd15c22b9c126849915d2059c1b38365115a02a20b3c4990b2e158a055c985135a1182054c50f131623b41934031958600c2051c64d1262191a050c5810af2131a04fc50d0aea0fcc12b820880632b740188af119f208c411782e9139635146a9864315c639e4570852f1e662b9c6c480bd049a18b463982bb0f5e271c6a787df1b2a25e417380a10896260c4bb8af31ed23bd41b085bf13760ca45728d5b0f9615bc6c882bd10ce02ac3cb891104f22624383824106b210ec230857501521c9413589231cc608dc35186f3009e18844118adf190a2bac713808b0fba098c1ae8e330222239c708865b1062046408e87c31c3610844e0809f014638bc738873d1a3a3914742814b05ee07244e6866f0d3627b41f4816681572b8c050803103862b74570852f15e2260c5738af30b7e02f4055826b0e0d02ae578898315ce112c57985bf06c20ca457286f315ce2bc44c18af30b7e0d84225895106522b9448883590c7610ec2c086050e36210c38f80ab08a5059e172830102cd02ae0ea85f281432b8456e803103862bc4571852f0c1e02842e38ae6814326243928883145e1ae424a8a3301422af424540a195ce02f442289890316) (ReplayFast.packedGroup 6 0x1d213acadf009a09d4381471f8cbe0d4442c8aa51219083610681ea8e1f164c57e470995e2165c3ff434d95d22ea4463810108fa0d3220bc593082d061e28081868703166c1c0469d95e2165c34e407d95be045c03e470395be106408545a58b4a3c7a1f5c40f07d517c66bd866487bf17c45c883de83bb006c0ee4701922e0ac20eec019003a077237ece490ccd1b464d9856f15c5189657186250ade26ca360c9190b61066e5788983033502a6054855c878b02c415642ed85da0a5205fcae7017e1c1a0cdcae515e22a8437983c51076053c0b7819a800f3a3c1e880068967033c0ff84d087db0fb425944a584d6129438346938b6e353c3e541bd86a21e04253419b8b9e06f40cd81f684ab095430e467f8b020d52313c83d0d25107603f8110858739b416141ef95c227b40f787a6838f189c20e81c68cc305d40e5845286033a5c180462190ce38ca30dce990601076e0ed84d086472b9437387e90645156e19288a0893f245438444918de6053c3b380a703ed00c60408030815b2b7c05686c087f301dc0f842cf8de606f215cc2cf05710fc637485f280632b0c01840f781ee2772191c3f717061c0a18fc7cb0b6d032664d89571931029e3bb877915fd00c656e8031014e03242e08ae113121c9451c852f11060f6c517844b042d0c4602787648617188427942fd8c9a195c2f542df96de1592140c44b06b100c6053852f019200c42e08ae115ba0a0455e8add15c214bc573824d016228e432488450df2062c4be844b064d0a0656f8a390b0e02d433f867d056e13cc14040a79586029a0eac2190ab9029e0538add15c217040ea8aea852f3924338421786c21b42053c0a715d506ae5738183106d029e1fc8e131586362467c8231045e002c064852d1a16344c01889a50aba168c6aa864307962ba41a182fd15be320c639849f1aa235ac2ad82c9102219844b2832315ba2af475185691e6617040538e131586362467c8231045e002c064852d1a16344c01889a50aba168c6aa864307962ba41a182fd15be320c639849f1aa235ac2ad82c9102219845d38ae31c4e38cc7248667104a197c2b7896506462b845738add049a00dc55e8ea30ad23ccc2e08d450c3235ec2db8e1b1c5e1eec348866b062202dc05a80b90c3612ec16f830b0c4226f444889b3000218740f188ad036e356c0d58860814f2b946ae859906de265c2b585b716c2386c73189750ce22b846a28ac315ce2af41b785990ad62d8473184210cd631cc2968d0b15d20d0c28d8b550a520a5c01b8d89174e33e47138e2f06220c7c3dd80b50312085c43082df0c36029c4de830b0266152c0d58d1c863f2b0c573831101721242188cac315ce093422288450316124217ecac30b822b745708ae715d203241fc81670162211424842df9ed239bc7438e9b122e14f417e88e31d2e18cc731859706a6158a0eacae7017a2ba41f881d48267326c0998c9883ab0b7c188831f07d60752368c5970ac5161604e82bf075d03be07780e90d1a01c42c246c1810a044235bc04f0ec11aa602180608d473a1c74d45e9907a0282114c95112fe2dfc2f440f79aba2b9411480f712d9182674387ac893b225468e4499915a0912239cd1d0f06347a1fcc0c908610c8e064849d0932146c294803115d22b843048abd174e17042878add006e0c2c1fc847315d2143c01b830b15ce093424c883515be259430d80b506462114193447395c62b8457384c115be02c4573856b0e0e098c239469d8026003c3544695802625222eac0130ba9193e43f80e512790bae008800f05d50b9e32782e68c5b18b417346558c9e19521e5c62d0ca90b3e1e582ce8ccf27043334691938239ca338c9c11ce10a8e15189ca845f08bc4e546659b2e25e22d1cd29138d16862d08af1154e168c57243e981620fa20bdc17b15d919764538af2889b1134579463b8a161f92051c0a315d90bde17b8aec81c70354071425b84b2096a314c8c710f1027e2d9809e815f1e543684027815e009a307c97b15e10a4e13d82928c132af457941678316059a191c18b064517b647186331d2d043656f811902190fa612683e88baf129c3fd89f5040d171e64d8c99100204aa049caf1154a024a2dfc9d71e41032656180c88a9721ac2a544d989b23c7a2d2c9f11e4116766bd862685873a1c3a142bd8586265a0e3c5a5057903260188ae10192071c56e859d0b8e2b9c132824d03061a7424785bf0489171e55e8af28b3b00c4572859d0f9a2b8a2dfcadf016a161a2cecae115ce2b7412680c90b3a02d42e082408b3b071c0188ae115ba03242478adf15ce060c2c385bf1311161e4a8896509ad14362d585648a0715e430141c795d22b8457380c90306071c56e824d006e06da049c7a50125122e08982450cba24d2047c08f0e01115e6b88d730a061fe21b6ca8d040d0dae2bc831912210ba60c885f284ff115c30c41f58c3a175c22b41d586da0dac09ec8ad0559049657382670e0d032655e812515e200c4570813d05d22b74579836115ce16fc225832915c6130456f8ae50de62544064413d824a2b9c578803115c214bc4a88add049a07544c38985027a1704579413d95c60aec56f80b1106a07d457286f3027a2bc457286f315ce241c49a8706827b135c09e870683ab2b845738031024a2b74126888312a22bcc57881a10b82))) (q (q (ReplayFast.packedGroup 6 0x190c6a28d52804b00940f1414382be050a2b0c5610da1100e77a866b11d62364201475b8f561362368c6d10f050ef60a481b285532bb41de82a88d072b9456f808904ce019c34143f9901a17e21b4c8c506d101f656f80b104ce01f2086cadf01620432152cae1054a14041fc437186c20dc22a5c9b30a961d6c42647b990e62b9238acae30c9a2802262c7b909891b3e57488870e2918ae4528af08ba322dc45e8af2894707ac36785d0883f128c713862a8773107c29483b883372bc452e819a83db06b40f687668a4325dc29048ab845e269431f48a985c2065c25e470982ca1bcc2e1c91d0e1105860b081e2869f170c1a748a784b2202c2d448a18b8a0ae23fec1370ff9226e74689271d1d02967138aeb0cb6198c0528810822b046402181149133063411e48958b7a14e2448c5810bc5222e68585950fa915de1d982c88a631ad42f54513957a2bca223c19102fe1d9212ec25d0c390cd613d8334882f14c420b4011802e00445798447064d0b0657882c1096a04ba127c24f0b6a144c2bb425b86a6078c12d465b8cb6389c71947cd8832022416287cc8abb26942ae481b822e01fc08a4031820200c207bc0f70b6d1f56689831680cf019c57247d38fa61f543af445390360f72073caed08a6255407344eb95e616f40ce819f09d6156243ec25f04d22bf21f6c3f307d921e657688b908a521d657885ef175e17ca34ecaf10a5a1a72352caf30b2e10c41c9413b85c21a9206ac0d515be209431d8965027521ce412865f104521ae6b48d7e90d327fc5028afe90cb1b9c4ae445195e60d4c22848638b42173e578897714ba173a430cae50b36215a20ac41515e51e2e57886eb15e227a44bb85ee88032bcc2cc840083cb07943c58ae0909b26ac2e3455f9356157c26445038a062bca409c57906e11a9627c881289872ba41fe80370d4912f627c852509dd055e15082ec828f051c0ab42cd859a12f426187c28e17052c0f842cf859e2bc22e8c70b0ba120264d986058a7e2022220caf10a3e110421a45558b56078c1928295853e0a521b8c59706e110562cb841482df18140b7855490970fdc1d885fa9077168454f81a682a307dc3e281510ec911fe305847e901315bc2648ae5000626ac0f843478c3e1dc41a347a195c220243d043f193f60fc23d6c7ad1412208a41bc95105751c9e369872685fb1c6c1a882fd03ed20ce32685ea834326140d0483184d609b43ab482d8cae24544864049817200b4024481f866611844be40c78b72105a060c0c7018215f420b43df87be2bc2104c25104111fb654987ed1252280c10347a195c21c443e287a08bcf099c085423f84d6207411f446f95ca16842cb846f1045010602080f481cf179c03880e690072bc42cc843102b9094e51d8252900329742c847ff95ce22b415b47fb91c610cc74b413b8cbe04ea16fcaf305be13f2387c7110f1d1156576845302da1152358c58b0e1d1a2657882cb0d1109764d2825c85a320cc1688ae082f30b2c358417182f205c42fd402f95c200bc03b47f9820e04143ee80c915bd1fbe36a8a0b13610a8e1518d1d045e08c467c8cf71682347a148cadd00720a42147c28f15d91d3e3a78aec838f071c571423b84762b9a15ec8690579012600880488f6721a43d9438187022bca18dca9306351f9621b844b0862212c0464795831a1e520aac00f02a9061e1708186842f085c57941a1917606823a1c7ef15d91a56007869488032bcc20085628bfb17f4572406b86ce02dc03546db8e862bb22eac00f0ba9193e06a864e803b007400c8776803f008c00f87768d63167c1d746a78e221482201cef5080508a61148aec8acb290438883da8a6b1a9c57044bb8b0229cc2b244a98b4214d21d8c5a114ee158a12ec9f3076104be57885d3166e12a2096c6310f5d049e097812d024e136a11dc2670475096e03686da80b312ec08f86b080a30164028839480f3096c03c825c8fc324840f1460195e60d8430047cd802e0044192859b07590ec66858ae119ee16541d847cb95e2166444d478f92ee1e3a205c0d5019603344b5410f95be0474205810e8f7316f44af435f95e20d7c0f8437d83e20a9c1be47b3857a16da3d7ce9911c5107656f811708391eb6572881f10450a3e253828e8f4f2d5c19743e395d221245748a3907c51b0657084fb10990a7614e87a684671b0445482328f4f0dfc14a479f849a2b723cdcadd07fa21d23cac7250f1f29744be470d95ce113c38344998f2a1742024c85f00910ece6a785151ad61e6a1bbcae7049a12620c7c01f003201fc1bb83b280b7063c02d468d95ba1d64346439785560e5a02ac2cb00a90af64d2863f1a260c5c6a88547057a2b8a142cae10e1a0a120b6c16d02e2191a003c0071d19071e2b081c686f32b7c08b83788f0735742a545bf8b7e3c7a0d9c1b315c11e0656f8c850fba21b219acaeb065e2d7419a46bb95da231c35d4779957a2bca3bbc8730b2a2b823a3c88701c607aa360c747115608ca23fcae914961b021afc4db0582174a041c08308fd0bb61af82ec8ec31084334471984c21c623a7c34d0cc11d0e45c8a8912261fba2e6c7710b991cf646f89b08e63065c2e184ee8c27238c3098e96830b182c0c24155828e055434a449f9172127a029c05303e11cb6045821a8bbf177c57444cd899a150a03acaf10b2e) (ReplayFast.packedGroup 6 0x106a084cf2b1e4e159c3e088a081c32af45618adf091e2bb41a9857905522b9c13680b100822b84084824515d601343b5896f051607c43e780db01be0384042815505560a84451839115d222341ce87e507250426576835315ce2b7c13680b10af2064c0ca825b002a0a8432e838f039e0422158ce6d0e8a3a0448b88e505620f9c33b867087ab3bd41ea45d78442175c57f437d8a1e0df21bccaf10a5a2b7c3fe841906f2136a479c04915da0c6447943ab95be10641d585888c1318242ad482990521f52468c55b057111f60aa847c861300cc1a08308913b3a0445f861084170864414820a8f8315442ad43d59dfa0f5226fc6690e8a23ac26f46718c723cac33882b8845718e448b822b057119c631b855a845708ac2ad43d59dea19c43e086370ab60ae41ea86d58cf619d4344c3d71e111a1677e867085f33a5c17c46798d0a3ca233ac89d0cf119c644e8f188cdb3a1c74e46459d0a19b2321ce851d39186630c86448017002c322463d8016190a31ccf690c71159e7b4863c8ab73da433a41bd801a156a09dc90f037903561a98566819b1a24579405781b6015a065c0cb019a035205dc42f027502ce05d80b28c2b1b5430a42d1862e0b42237c18908dd012600680488c7f19c45754317892618fa105c20b062d22a6210866a8bff143c2ff40a981521b0a240c2af09011dae20c804d10350d36468834c8d37220c57488a915d510e6579835308711856375876a85170a2c56f456d9cf2185222cc47108b215b230ac69b0c2a3a123bece790cda19a474284331cc61142167ca5d059d185630a86908b6713fc44d877c88932bcc2d985750d11051622481448efb029c3be47fd95e210c421a40239ae61ff46b840218046008406748bf81da03ec268401b820e04dc26840198032006c067435195da0d4445f490599ee15823f8c7f115d11e9e3a884bc89bf245c7b484de85af2bac1f287a705ad240600f85c68fc731cc2ae8add0d86152a261cae9006e0ff415584c316ae1f8a45fc64b117e191a47ec65310951cc65708cf70f621cc203cc10100f1236620f8e6c89d3344c46c42e9949213a20bec17d05d11f466ae87d08ccb095c2b785f0853b0d4c00b843d0539095e36f8664813b027412b48f78f761a42332cd5d1aca0e6c33248f388fa0e3657683fd00da0e32338c6210ce120be4a3853f0b6d114670d84508fa31b7c3e8427f8dbe09fa350cc850d42320a0abc43d02ad1a262cb84310ad9114644c8688812b1b0c04a439b9a8a1b0a084c39b073a0422201cf6915e2100c2288e630d110b4e21f82d2872b2bb4155857907290e3657682ab0af20e32355c6ab136119c614b882f0ce11f466b285b68cdf18343e8441191720d52085cadf0822042a2ffc2ab062915ce70e8e270bfe38bc73686911d0e19bc1728e9b1d3a15a473c8e808acf162c2b98566901703c46a383b28b07289450985828ebf013c3af40c1886e03021d7c3af16c60ed2142cae110160a122a7ce1d0a9d23b646488c50ac50e0e5738383167e16a201ecae109f600f202ac59700a913462688ae906862baa067c0cf15d5238e30a866691bf124c4458cf88e63075436146419a161902344c6710c2b389c717447d8092078a014cadf011200a2187cadf008e0a3204ac59d0f6901ce5748607061d015e02b809500e501e623e87bf03d501ce03c80728c030bc429287308b3f04a421644eb95e6166c300412f95e2167c165842f025e147c3448abd15e6185427585bd0ab215ac17a845f0be518565618ae68be716f421b84ee8b4723142e8841480832b7c08c804087e32bc42f983f1133d124e30a83170b4625642ae437d89260df22dbcd4515c6251c2db856f1aba1b0a377c1f70d561bba46cc3171052086245ec6c310521872097caf10a3e04ba3afc04d0ebd11fe23f8ae89177165c1658486837b244c05381bc916f163c3e248ab8e6e1452103c207123e246c0fb48a58aba1b0a145c04d05151fc642489510bc11dae4f487870fe10b6e15382da890b12145a78480810726a4041876a8433086418b85a312b20752320c1171a26168c4458cf903a915de32085768d07186439b864301e21a0a433c6190e6e190c28a86828417045c10546719c9619c2348ce4b0d21199e72586668cb7219c32d489990ce38d2408c8110cb519966be86648b6f35f42db48819ad23602151c2a31aa5204e1518d5480170a8c005422f845e354a39bc22f1aa91866117800a85a30b4430c461d85a2187231fc2d11aa118564d286148bef269431f4219843218522aac5f715e112f6525889882c322b40b044a38ea6128a14ec0150539030617084bc816702cc06042bd86fe15520e3c2bd038d0d3e178834e898b131439b429585ba0a522f3c353102511be21f899087e30fc457843fb8bce2b7a024c2e3009106062cd846e828706040a1424f87f6093a0d0c881034105560c981548ffb03ec3fe462795da2214080862703d5151e56f8c850fba151a44cc6d90d56212454989b0910f0cac1aa48739a2614fc18b484d84621f522bbc6430aed1e4612688988f0722ac6c487831aaa18b41648d4507651a0e164862c8aef15dc316455f88321a0a08bc2190c7d03c65728d5b0ade21aa037c11700de03c229fc53f003a1e442af46d195861b423c1c00b1aaa190a368c9a50c7e08bc0058d890796)) (q (ReplayFast.packedGroup 6 0x1b473184210082084420d80d3130a230c06b86290a161efc0fb81851cf2194c02d8ef50936057c784835d1d463ccc26f84af1e423c7c4fb85a5130a230c572883d0c9e08a44df89c3157224941368170830b230c4b28aa5023b216c416405b930a230c57280d70c52142c5618ae70db22a4c51d884101c626c44df89b91386016c3d640d384222b9420d80410c521fd4069888515d1034e5618ae715d60d74751834315ca106c020862904221fd40fc815f1e120ccc06b850b1576389c79984270ade356c30c8d891a8a08bc07882c905ce02941588b29016e0af42d581930722140c301826f04c2398c2ba85710842181c1cb811d020a10ac06985710aea0984137819312ee148430a872b08e2119c23c85bb157214bc0f286950a86074457e820308122bfc1978a9b04f61e2a069cef5061239e426f84ff13b2226c33983c90a0a011401982050a3a07a41ba874900c2118c23280d303c20614179411d9586362402084271c4e2b9420d862904221fd457583431a8a2b9c15881f9016e16ac2818e63072e08bc078856f1ab6186416482e7014a1084301858106ba3a8c0af8f091e66126c296804115862b9c572841b0c5208443fa81f915d60ac405b82bd02aa171c24d84271a8a08bc078856f1ab618646c482c905ce02942d585031cc6108430185810162320c1ae8ea302be3c2406b87d91576389c799864d073a2b943f5841b0c9a0104329862904221fd40fc82bd002e0ccc06b850b157625dc38a84790b762ae4406811d0b1e2a6c2988374873b3bd40e9814d08ca05242888f1f19ee203c10c8c731a9e187418f89b30c4218fc2b984df1cf213c41ce452d885607dc296897706f514b62668ef50a590c26572865f154a0c22296ce7909bd0e5e11780f105920a5c4c988851c250dee36c852c83a72b0c57382bd0722064c0e9869485632b0c2138d45045e03c4572856f1ab618646c482c905ce02945738aeb06ba3a8c1a1841b008218a410887f503f2057c7848e271e66035c120806d04b209347318cf708420e5c08281850856384c4c982970b92398c14b8137020a093467b82591a8a3a8c57286290666035c2858abb1e6625dc5498a3b0de218541bd85bb1572236c47088d30aa6124c15d866b1a9e39e418f82b08b933bd42e48a3f146a175457286eb157622e432f8aa50576208c4a688190bad1756115831f0926353a2e4c6d31d4618a419980d715763ccc2e48ab90f0e1e242a984df1cf222e455285d7129a0aea1cbcac3084e351411780f115ca15bc6ad86191b120b2417380a515d6106c020862904221fd40fc806d1cc61084573835d1d460d0c0af8f091c4e3ccc24d83971c26264c14b85d515d60d0c572841b008218a410887f503f201b47318e27158636242138d45045e03c416483971c26264c14b8ae7048209641ae815f1e121c5425745d5885607dc2668e7909be3bd44bb86d9152614b651d86ee899b259445c871e895f106c24d8ac3084e08bc0788ae50ade356c30c8d8905920b9c05284210cd63a8c77a88eb0fd601043298ae70482093467b825904222aec7998ab9073a39e426f8f1f1e4216944fb87c91066163c3b784cc873b041c24d8ea315ca0bf435a86b3092616fc6a78677063e18e427184ae872f106c57280410c52084444287f4823b01045618ae7057a217c08e869484372ba44a88a4101ae18a42858705065901b61a9827500da069a0afc5970a5a0b2c21883270baa057c429856a830b290419981850fe901b61fe857906a601b410d839d072d0b0e2ad8d4f0c6e0c7c79584e305861ea2304ca3b0e1d106e5618ae715d6106c21f843d11e62ba444187e48b0f1064044811488372af42e08aed0a05016e0cb805a84232af4108420b8926106c105421195862bc42e080110b2e2b9c2c3836710be194457581d30421161e57885c10b2e069a278c8b90b0d101e27884f7080e254a286c3c9040a154a266c92515722aec2c7826d0d8d12be73686090571109e1188117083733dc2478c8287ef1a5c34f83f6882f20a4249440d9e6618da1bdcae112ee1b6439e41e78a3a079c266437995c21b4c2e48ab915761e241bd432d81ae0136285833300990c2657286eb0f590bce1848ae885df3574455887310d509d62bc850c84db20644158afe81c31544070420d85de1bfa0adc133040a269a08ec1650f5903862b388d0809b1f6410640418b822b0c56f8ae704da0104328404b95d225dc2138715097901065618d89190a045c56f848f19ee086457582750d061cdc07882c9081a38444088ae7016209b46a28d4f063e386c44c88e30722105c3b5804115c20de40708ae909b2220c4a88ae5157a0a2c042896f0236106408e804d032e065442f8f330b560c9400082c51376106c77a804b15d62b0c5738adf016209b414580850722065419285ab157a01341d585628097012c16282f312a61474196404b9d46389c3d38419009a14b426d8597095e0cbc0ad804a8f4f3c2411588cf0eb2090220dcae9152625dc23f84270ea61e9a206c5c115862b9c575804915be02c4136828b010a0af41c8cae703261942158ce630e860a5c27182b086f72b84253880d06f617221bccaeb15862b7c573826d016201041bc42df8af20c6416f422b8c42386c3be8e2f11d61eec33b856d0455073e78487a8823b2b7c058840d023a) (ReplayFast.packedGroup 6 0x6d44738ef51e3e0302030cac300122b8457381830559012e5758ac31b12109c0048cf915c2123c641821915ce09340d586830e6e03c4164815f1c2220440368183008207744dd8d451a9e0c7c70d889911c6061405e80b71d46254405a84f11cf2012c30181711e66389c06985631dea362410c8d4f063e386c71785791cc615d43be889915ce060c2cb85931e12275447387bb0ada39b448b80610a7a0f54115875b11c9034e5708849147211e423880d282e32b9c570818309f608341c8846f029206ec0d9404b817a254475180b715c20934578869d0096165c066820d0f5605c47998402830b2b0c0048ae115ce060c15b417195c2212422c8a3908f2034a0afcaeb15862b9c024800902be02dc0ad415f95862b9c0048ae103060ada0adc3d3057904d63d480e19e6619c2036c5c100da2b0c57380e1017202dc2d540e1958600245708ae7049a0902036c5c100d9034e3ae853480db2af403640c18cd623ac33b82191a9e0c7c26f87451e66245c0c387a91c223cac70d80e11c5e3c9c3dd8f131cda3bf403088e480db2bb428140619d02130473c404b95e2165c570824d030607740a184db0912113a022c44f055900262e08ac315ce002413286510b3606541c88325157a069a004cabd1586109c572856f1ab6186410880d7083601046c48ae715d601140cb85bd0a4a10dc0608abb1a8a1a6c5748e11043608bc5208951079603c471382c9014a034c4618985107a06842ef85b11cf22ae4639803900122ba452086d91526012c4d884bd101a278c32685ac80133bd403686510a06180c13782610b0215d42b880090e9e0d2c4ec86730792143437584f70f0e1d24267872680132b0c57385bd086e1a6c0cb80c10bbe00247518e111b12109c6a2822f01e20b244c985250422057c32885030c063c241308e630b0215c4210874f02ea239c1a58669040210ac14b88eb0cee1d1448b87a91e5603847938f131dfa23947408e6d0f7638bc70d831f1a9e082c09a812b0266071427b806081a72b0c57580450082084420d8ae515ce16f40cb80c115d218a444287f480db02e417a890880c3132c2a14009886e2b9c2de8197017a0d8417886010dee26ec203859304de0022022c5c10089016e0988060808b389c7998aeb1586109c572856f1ab6186420d8211008236245738629008a03ec07680fd065a086c064800100920d740af8ea31e12351411780f105920b9c052805b0c12084202dcef500b602c405b80b5089e16ac23e83910a06180c449826b04de098473185750ae210840ad806d0a06398c5618d89084e08bc07882c90c7e0c7c6a78c73041501b626f81711cf1016e561842715ce01246a2822f01e22b942b78d5b0c32362416482e7014a057c784835d1d46010407e80fb0192000c0768e27048201b4128824b1cc610840698e8d1d1e27644f683d102aa0c940d3859300b61ac2069c18515ce092c12880491e3e3c84295834509a601ac15e839104de1c6444f860701a506160c2822f01e20b2445f829713260eec70941858cd6137c4758e790cee068431c8c730572082c161417192ca169a0adc6070a560d14221889f01a70f1c204859e80b7181c28281e6808b084457280d708360104314850b1576389c7998ac3084e15bc6ad86191b122b9c0698001130a01145748e11148225440d0883d0c9e0f2c73c85b118e6016c082817108563bd40ad86eb13a2271451787290e4d056e7848185017a02e405b844f1d4616ac1c88ab91a8a140c301826f04c208bc73185750ae203c447382c90cc6264c21082970456137c18f84ff1a9e056c105418595862ba4573824104b20934163405b88362b940208629008a2ba44a8821101ae034c41e89850a16230c3df81f70c9a02843f28602808b0844069898500022bac57280d708360104314850b1576389c7998ac3084e15bc6ad86191b122b9c024834306ba057c7518f091a8a08bc07882c905ce029402d81050da610ac0b88ef5030a02dc05a844f0b56217c1c885030c060c2413782611cc616042ba8e790842064c4618e8f09fe226c33983c9008a081428e83750a22236c46b85f5129609ec16b419389be0a5c4c981931c250616108841b01a6016c0b88ef5020a10ac5618d89084e2bac57380491a8a08bc07882c902be3c241ae8ea306862b944c288c301ae0104314850b0f7e1c6c7138f33048201b412c824d1cc607445618ae7049a096457286eb130a230c55d89650cbe2a94184885b0bf6066448685ef1032077c0c2837883a339e40e8829713260b1c70941d19586109c11780f115ca15bc6ad86191b120b2417380a508422b9c120824d19ee096432288eb0cee18e415c855b0c6e3cac3d489170c863a0473682c709c60c7c2498d4e832729740464185921e1cea0b8c6d3020a26145498a3b10821aaa02dcac3084e2bac57380491a8a08bc0788ae50ade356c30c8d8905920b9c052815f1e120d7475182110836034c4c288c301ae0104314850b0f7e00047138f33093607dc329805b1dea061473c8171016202dc2278c830b56140c3018e630842074c23281491e3e33dc26f82190d2618fa0b8cac31b12109c5758ae70092351411780f10592389c120806d049a398c67b81710c7e0c7c2498d4e82e32b0c2138aeb15ce01246a2822f01e22b942b78d5b0c32362416482e7014a))))) (q (q (q (ReplayFast.packedGroup 6 0x2af45798ae509820f84570824d19f215e41a982a91c222b0c6c48e651d46389c6a280c119061922288c8af0aa9030677a84331cf2342c572856f1ab6002c1e582a301e20b24408876111d619040ea84331cf22b942b78d5b0e2e251c22887b503ca245c0c788e51d021844060802087c30d4c4128a5d11062214046846107c219640c044f791622632262cabd098a2bca010c6110042101a11dcadf016208ea221c5bf0406110a26fcabd09bd138e0048af109822b7c0588ae503be13a4271809289d3130456f8ae50fd6195c116865089c71e843c6823e89bf2bcc21b8aed0b8a140a267c6411a162b8467b859503aa15ea266c345085621dc20e877104d61ada265cd0b19ee0754570859515ca15bc6ad89b31a8a1b0a1abc0b1016a0d5c56f44bd990633dc0ea8731060112be64181d518e62b7c3f187b10a7e26cc180cc8315be1b0c480821a8213114433b87b50e8a1844740891711ca0422179c2f3062e22842ad8301061d12467468e8f09fe226c2a989311256296424844a7839a2782025cd4500962b8a252cae70f3e192224ec62902be201a025c8e500960a32249c561080d123e151863c8913204c31e431f863e204a18dc31b1025120679384810571042634287a302111206187855a88fb09fc2db415f94ba057a206c325081a1e52070c91707ce038204ac7450c863a3474787ab1d0224c424e80950c210f5622887610e8a153c46c88eb07a9031613380c488cb060432e44639a8a09fa210c6750d0a1082217c745084f19dc48b87a908430ba4183855b083f2b1415c422585860b3c3da88cb119e08944a3441b88621002203c54f11b10a5621e8365052909ce5798272850f0a1c4b882de85f3186c3d483130cf6101c17c431191ce0de2180cf270d1219e2146ce7911ca1ebc7468e8f079a18c4495860503910a2e56f808905160c4414641cf9dea0c040c7867511ca0ba475182b906c2156c06681cf060d00663da8745122e063c3d488e50daa3a041748611057200642ad84d5060d06ee579826715ca1bcc55289350376242c2258431131d105e3a283d59d02245c1ea440d834e266c43144079d1a3a3c3d582e912620ae4201c34504f90f56472818f9dea0c4a055cc8515be398c57686111d02190c172867705d20ae42ad83070f520c0430d83cd0ce618c43bb80ab031d0f46366849883a7074c45a43c995ca22bc21d43138d0a1b5417482b90ab60c1c18983d71e121e8a1e3c4ad16fa1642196c45106590efe218832a84cb2b9c1dd870704ca1d8a010c02100362022063c52904d2031a1ddc26b10421c1a070c53d01c10e760e38610872f3c9c187439193260cea1bcc993052e1d14172867705d20ae42ad83070f520c047408ac30c2236243a0433b852e0cba09ace810cee0c0409a40e18cf60382199c2ef052e1d1448b853d0c5e184474088e507ce19ec17482b90ab60c1c022432f8cee0cb63a282e9122e0ae43d4827d860e156a0e3c1c70ac2387413e40fd81fa04dc266431f8bee105c020431b8c82045c274423984723bfc2a443179e5a159a189cf2d08190c3e796855086133cac2b343079e561032179cefd0d0d0bbe70e889885d33ccc31c42e78dfa191216fc6670c890b5e2108644859f1bf433442c38cce19a2158c6fd0cd50a1e333866a84eb0c5c3ef426f8dbe1f7a136c41f0d21098620f8e6e84b31eec737424b8b02268c24041c983922baa0c2c18515c1090613a8af283e70b7c5794193832607ca059c5b9016508ae40e84a484430bbc572421b917a09720dec013037908662a38adf190a1f7418b40d581aa2bca108c1670a1e0b4c0f140b384e202ca106c2ab0af2143c16981670631082e5768a9313d5061e45d8167057901ee45d816700f501760448aeb030e106402e8178830f2bac43888bb08320c1c0c38324840b0c1c2ff405180a217fa0fac76f0ee622da0c7cae51ab615bc4ed40c5818a2b7a03fc3531272063c03f83b504f61d320f4c5b30aa6205c3b341e789f610bc40a41e59cf210cc3a241b395da129c0d941e18ee61dbc45b864683bf0b3c57841dd830209e20e9c6990301074657684310b320efc44341c595ca195c3f585fc8377180c47f88f9112106ce11085e2835727a418d41998c661fea0cbc4330d45065648188fb09ad048e74080190c21048678f8f210a56136426981210245061e1bf8186818b0314187419395d213e417082a706760c4a01ac3410069061e0238384830b0f641748afe830715f42a1412382462bf20b8c26b0ebd057e089896280db342c0364035806a17fa0aac49b0b660a1a025c7ab0095050e01081f481a70084060c01b03e901b65708cf70b2a2292030c3050259012e1e687768093098c2d4404587ae23a2020c5f711bd00260048abd15e500265618ae700122b84020843f087a113c0c185c1055901062e08ac300122b84573824d03562b9403681830082012c4418ae90c52142c57581fd00920c9414a804515cd012e0258ae915862b9c0048ae1049a0f4c5758049048202dc15e404b957a2b0c6c48427001233e4570848f19060864573824d03561a0c39b80f10592057c708881100960d4c731842103060d94328826104de01b41b089511d4601040ee8d451a9e0c7c2288061089e02d40aa814308de13c43018aeb1c4e27b45788f09037639e42ba80d30ae2) (q (ReplayFast.packedGroup 6 0x35143da8625056609b413082870d4623ac48b818f11ca18cc73183ab0725042600a8049158a2af455c8abb1586362450f80ab018322e45748ae114820aa457988830fca25440608af315d22b843f2850281830d542c086028157389c7088cf7046200246858ae10b2a1f5439b880b0592264c572856f1ab6002c1e5881115d22904154871115d63bd473c8d450e2e251c3da80c11d1a3a3c3d58433113613fc2d9849b1262076c16386e710ca235447b8c7306ea11ac14389ef1e1602aa060cae50ade356c0048d0b19ee08c457085950faa351438b89471c22002c1e5873710160b244088ef51d460b0c47581631dea3a8c70880091a162b942b78d5b00160f2c67b823115c216543ea873710160b2440882c311d6351438b89470212398c2288745122e063c4728e81018200820b1caf11e160f5c35286771cc60cb2084cae115ca002477a8ea31c22342c2b78d5b00160f2c67b82310b2a1f5439b880b0592204416188eb15e62ba46a283e115be321406087dd18e626cc159826d04c2105a024c0150b8a2b0c5118abd145a2864514804902c601245618ae91106171400a8951038a2bac024818d157a28b45118ac30b8a2b9400a8ef515d23a8c1c78109061e2b9455e8af300121c240c68abb157228645168a2315861714574895101ae06fc0d188c3118e04040af8adf0949068e57280090e1214e405880b515be135c23588af12c22a6c1ec41099c2200246858ae50ade356c0058d890796351415180f1059220447138aeb031a042432083c51905058e575818d049a2bcc574888315ca25440048709039606d40b183d10a7202c456f8629104a258c3fb81eb036e20f43ae416383962b945798709086e2ba444181630fd6068c46485390162078456f41a395ca1fac3268af300121c2421b89510a7202c405a8adf09ae258c45a83f703be1d4a0b1c18d15d2254400481d902c617840b581f70346073446483df082906d627d818d049a2bcc21b8ae912a2002457884410b86079c2cb84b505ea19442b1826b0ba20c94301832b0ece05240da87550a6e01920f0c82511f9077e2f4860283b3210c0fb865104d6053a0e5caf3086e15e41a9892e838b22e41ab8538837f2ba4441895102a2210c0df810102d505460fb81510e2505ae57481cb0451012650c8ae515862b8455e8af314522aec55c8a2d1446171400a8aeb00922bc40b58865097211020b5c0150b8a2b0c5118abd145a286455c8abb1452012477a8ea31c2200246858ae50ade356c0058d89079633dc1188ae10b2a1f5439b880b059220445758e27021222e457482a912a205aa0d9cef505e505ae5788af30d4a165c1aa83be82132bc428f83d71e162bcc21b8ae50ade356c7088ae91cf2110435280751a8a12e40cc8e630e2e21943b08947096623ac084404995c22bcc21b8ae911062b944a88ef500121bcc150804911720d5c552816b15d2210c42c84a70bbd05ae1ee84ed09ca13741988ae905522b9438d84c115be06845528ae101ae1e8417e81c50c9a195c3cb8753045a182c45386cf0b960e240ec8773029a1ef457f81b3070e27dc103404980122b9457086f305422bcc21b81e1033e067427684e506620c9c7848aeb15e60c941fa8e63086e26ec5708ae501ae3624574888312a23a8c0b58797125e0ec425d85630aea23340ef874f0b2609ec3d082af107a1f844578753016e2b7c305821d0d9e23041a48049069507860048ae515c21bcc5798ae9110625441c7830f066a3c242cb85a3077e19443aa826b0f421d9c32681e0866b2b84575838f1cc6002457286f30542035c57984371b122ba444189511d4605ac3cb86030ca216042ba857104d61d3c4778767108620f402781f50f421fd4326815f0c16191c56f86cf11da098c13884190e9a0d2c19a43dd95ca2a94570830f09d21e82198caeb040220041e384ad15be013c0588419084a107419840498eb20122187c0090f1a20041e3823f92ce08fa0b5cae90552126c7138aeb15c22b941ee8e110012342c572856f1ab6002c1e58cf704622b842ca87d50e6e202c16488111cf2351438b894708a20b5c4758745122e1ea436a87b515d2184474088e50f460c5c450855b061e3c9c33c8f1f1e4218d44fc86310f420c14265816b19090f762688681151a1d421c7caf306a60fd2154c66f15c10a8640b83dc833312e443288388183356c036401595da2b1455e801515e615e4211401595da2af41c78aed09be2af45798579158636245628ae9110639947088ea30012119456f8c85033203042328adf190a066400a40c186a60aa429082a119f2351471380c08a432b0c56280b1056d0e3e3528af0863302c4579870704821cb449a42a18312062c18c8a5d0af20234488401581622bb455e8af30af20d4c28e818b0312096c00a82a10cba0e7c1c7451d95862b1415b41999c22137c5618d890012342c572856f1ab6002c1e5831b0c82202c16488110fba2af45628e6515da133c4a3845119ee0754570859515ca15bc6ad8ef51c223a8c21988a91a8a23ac36189b3080e065c48b818f033231cc159446595ca002426f8a5d15da2af45798579158636245628e651c222ba475184c1104a0d4c15483e115c233e428e818b03121c9411b8e270a422bcc1a9825b0d320054232452199063514060451d89be2b14576800915d2) (ReplayFast.packedGroup 6 0x2ba44418ef51d46025467c823101ba1f54076412d95e21a94731812d0e2233e411887d50e2e251c3da845105be23ac055855d0d8504b63528e631c4e38444c980091a1615bc00583cb10221b9c3c281051dea3a8c0968cf904621f5438b89470f6a114416f88eb01561574361412d9c4e38444c98d0b00160f2c4088785020a3bd43b68c7308d601043c080ed88fa1b0c3da845101560b7c47540dd9a161572055ce111c4e1ed45758ae9136600847408643122e063c47287af0f56076c1234095840200243f28865061e0f1c256880113f606240d481a515be013c135848301621064212870d05360ce2015caf306a61a940048503089610fc21e870d04d61e942d081a6801b39e47138aeb1c2200246858ae50ade356c0058049158636241e58abd15e62b1400a8ef515d23a8c006852f14ba1ff45788f0b096e20e41eb86a509663514731866305461d8407888eb05920e42006ce7900ea389c5758e110012342c572856f1ab6002c0248ac31b120f2c55e8af315762ae45628ae91106005477a8ea30056023467c80ed15d20124441802b011a33e403a8e2715862af45798ac5002a00340558725142e025421f843d1319025600487230e3a1c9473c824d1c22342c572856f1ab6002c6c483cb15e62ba46a282a301e20b244088993012a06d456f8648815700347318ae500121bcc5748049110600ac0468cf9046239e403a8e2715d63844685856f1ab6002c5618d8907962af45798abb15722b1400a8ef51d4628bc24a8a3303d204b4218843f087a2dac784870d089e09ac3ab8735009e056407882c91022264c3b088eb034602ac56f8c85083209c413186410ffe0d9c0de80ad1a8a069c06e81190e2e162c10484d5062104b657286f303d2398c67c8e791c22342c2b78d5b00160f2c77a8ae91d46351415180f1059220444c9876111d6034c083813f190a19040ea8717128e1ed42288745122e050c0c740ed95e23c2c1eb82cb0d4a351473182a301e20b244088993025a1c9438e8723142e0254076849b0ec223ac33b82e90572156c18387a9122e1d1414b84b3028a00444c6412d9c22264c685856f00160f2c4088e6315e6165c1eb843115d2220c73c89511dea3a8c5178a33038a1d8447580d30cee0ba415c855b060e1ea448b8745052e38f444788ed0259071641c886f03d106d6391871d02022b944a88629115e044c2d0883d025b0cac0ba40958202398c1188ae9110615bc4a88ef51c223a8c68584d102d60a5c421883d05ce11cc0f588eb0faa18a438b8c85128e07543da86c3012a18444d989171d020c14096818e81572bcc05583670ffd068e77a84d111aa0cea0accd45045d050e4728e810c22050c010413f8c9a2bcc5728951104a258c45786ad0b421d4c47681de81a7398c73c8e1109a20a5c3a28917031e239474086110f6a251c0208716801b00ac03a8ac3157a2bcc56280d3087e10f422786f915e61c3422783530af22b9409f80ab15be096c00687fe827f0024379826b15e60d4c35285790aaa168427e40d3957a2b1428140ab915e168427e402b9cf201d47138aeb1c2200246858ae50ade356c0058049158636241e58abd15e62aec55c8ac515d200544a88ef51d46112c6a282a301e20b244088993005638440048d0b15ca15bc6ad800b00922b0c6c483cb158a2af42258d45054603c41648811144e39e403a8e2715762ae4574801512a23bd475186f301a601244c38ae500121bcc7088d0b0ade356c0058ac31b120f2c5628abd0896351415180f1059220445098a271cf201d47138af315762ae457480151dea3a8c15085031cc606fc076864d09361d840558ef51c22342c572856f1ab6002c1e582a301e20b24408876111d61fac7138aeb15d227244da88af190a190438b89470f6a11443a28917031e239474086110d921a042c7836c81573c2405588c9118e0d344dd862715be321405886410c0623b438387170aea164c13188e7021102ae77a8e111a1615bc0058ac31b120f2c4088e631cf21d843268e271a8a2bac55d8ab9157a2b1457486030b021d443238797125a249431386810b7e3214055837881a733e42818e63027e058c3b08c8511d619040ea8717128e1ed42288745122e063c4728e810c22034c010402b95e23c2c1eb82cb0d4a165c731802b089620e4437813e80571d84475867705d20ae42ad83070f52245c3a28451052e251c71e84d109661c5c11981ff096e19043c984ab10de3214641802b02b2209432983251095058e314896308c104fe5138ae90b66126c0f48765116604fc2c1410988860de2055c6410e2d01d65758ae500922af45798ae911062b843f280ab011a14bc52e8af100ea219425c843480eb00540048ef515ca356c0248ac5157a2b845798ae911061f946858cf7046216543ea8ac31b121cdc40582c91c2215bc00583cb102202ac046852f14ba01d445c895115e22b8452082a915e61a942cb8355065501d657883d71e16389c5758af30ade38445748e7900ea10d43528d4509720664731871710ca1d8425983788157389c70880491586362467b82310012342c57085950faa1cdc40582c913262b942b78d5b00160f2c4088abd15e62ba444187e50e222bac55d8ab9158a005477a8ea3143e02ac2b481090dce1db43e38c730eca11ac1358219009e1a8456f89470fba))) (q (q (ReplayFast.packedGroup 6 0x25441ab8a410e22102c278867d009a2af4281404d80ca2bc42cc81d106561dc4154861f00560eec1328769009a14bc579831d15d502d656f812505522ba44a888b90a060d542c08602812b2b84126888315862af41ab823d03160624579832504e501a645c895115861e44441835680cb29040d08a5d103d00f600a801b11720034574895111062b0c55e8a19098a0d5c5798791086e0aa41aa85810c05006e00d8abd15e60034562859b034e0d4c731836506ce17445618d891cf22ba400a89511dea3844751800915d6389c0328aeb157a2bcc0068ac50b36069c1a985d115862ba444180150fca00f404a8015001a006c55e8af3158a166c0d385d106a60d945758ae9110600243f2803d1aba38445618d891a16351424783cb05462544520832b0eaa180c2ba87111c4e398c1b38abb157239e477a8ea30bee01041108717059220444c98069049a22b4124898d048613dc237814704d22bc47848165041e12cc449822514ba114c6b88108812b2b7c11d80c510ae018c2ac406595c233e412688ad0ffe0fa44c68231048613dc05a8c83087e11bc0a4814702b23c2426b86410c06085410782130966224c1f28d45076615dc6ae8d710cc61d84164871706f223ac4c98f1f0b0a117c06981ff00c901a67088d0b091e0f2c40880410e2e3bd457482a900da126c264859d13660f5201ecae912a2220c5208ac5157a2bcc2cd832b0eaa00243888ac3007a2b7c11d80c50162099c0928559114e1c0c3d080630afe013c43d87d2807b2ba44a8888314821d5401587110c522214251875303d6287c0bd86ed02a1006e2e28e79001a2ba400a895100122bac7138ac3025e36244418a23157a28b450c8ab9157613141398af30ba20d9c5b18365086e006c6a2854d0c06215419585750ca21d54015866104d6099c134825f055e239c0248d5d007a002464186410e2e3bd47518e111a16123c1e586631cc60a8c1d982c913260a5c16b88eb01922ba44a883470a1231cc24d84c90c9a05cc43683010e8a251c32389b3122e07d40bb8407060a0fe474086310886239431a86750d0a06ca01ecae1049a13ec15b898d016a11bc0a481470d82135c0b28213007a120c01c83e50b0a05a2024c62912c61fd40f58ae103fa2632015cae912a221fc41e866080372b7c06280b104ce20d43e6837310a2036c034400d80922af45798ac31b122b145748ae50ade356c00a8ef51c223a8c0048d0b1c4e003445c85690082204c40582c900361b9c0158af11e1610c404a802b15e22af435240959cc600842ae809519f214bc5ca8a1f10ca0f4463984b90f021ee441b85a110ba193a010c10501f6235400487851326342c0058d89079620442bd89470f6a114414388eb0cee0ba415c855b060e1ea448b86a30736008204acd0b0aba33e43888d0b0eda31cc235878080eb320c12a402b80122b940248ac3157a2bcc03a824d001a2ba400a8951110622e41ab801b0dce2a940d084c115be023c52e87850402389c7088d891a160104409880b0592264c2b78d5b00160f2c408856915d62b1477a8ea3083202546a28cf901da03743da86c3136609b414388eb0056398c01086a3122e063c4728633060a033c096c41d02e221da015c4c115be2b9455286e7157a2bcc5618ac506a614740c58318803738440048d0b15ca15bc6ad800b00922b0c6c483cb001a0054020881310160b24408807500362974574801512a2220c00688b906ae01d41268ae515861bcc2608aa503422b7c047802a8037389c45c8aeb157a2b0c6c48ac515ca15bc6ad8ae912a23bd47518af107ae2bcc2188f0b1c22264c2b48ae90d4a35147318717128e1ed4228828711d619dc17482b90ab60c1c3d489170d46184445f801b09661b941aa814b096e092a047c725091500ae0048049158a2b0c03a800d15d200544a8888311720d5c03f84d11c4e38446c48d0b0982321418d864110160b244c98ae50ade356c00583cb102215a455e8ef51d4600ac7318297056223ac0558cf903aa03b43da86110d46245c0c788e50c660c144d9808f1a8a1b0a047c79d011e11ca076cd89128e351438b40ab8de62ba452080d7037d01fe2608adf15ca2a943798657126a1c1a015c4c115be2b9455286f3157a2bcc5618ac506a614740c58318801b389c5758e110012342c572856f1ab6002c0248ac31b120f2c55e8af3158a3bd47518e79001a04143c28d45054603c41648811132600ac2978a5d0ffa2bc425c86a510ca398c67c82310faa1c5c4a387b508a20b7c47580ab0aba1b0a015ce271c2201245618d890012342c5628abd001a351415180f10592264c572856f1ab6002c1e588110f0a041473c8ef51d4604b47138e1100922b0c6c480091a162b1455e8075001a351415180f10592264c572856f1ab6002c1e588110f0a041473c8ef51d4603b4006810501f623540048785040239e403a8e2715d638446858ae50ade356c0058049158636241e58abd15e62b1477a8ea308661a94784802b0e22289c67c82311a8a1f541518717101617c44a3881113261ed416188eb0cee0ba415c855b060e1ea448b81e511ee09b406789b30d860754641841900fd03b673180ed0e2233e411887d50e2e251c3da845105be23ac055855d0d8503b67138e1113260024685856f001636241e588111a8a1e140828aeb15e6) (ReplayFast.packedGroup 6 0x36240048d0b190a0c6c320880b05922b7c0588d5b15e616f4572856f0036389c31081170d06196c21b800d15d6043438885950fba0d0c7518e790e1204b46a2889515e23c2467b8a5d03aa0a8436189b30c5e23dc1438ab91576286451482a901a6050c7318ef50c2223ac740866d0096245c1f387a30cf60c5c15c855b072e169446a864d0b1e191c2c08602825b2bcc2de80bb033a067c192812c82872a4c371815106f504b657984370b7a165c2b1404b9a1631cc025411f80ae06f2086cae1112903365798af10b3210c456f807d04ce106404480c5076e043408785590702046c06685b50ae215f207dcadf0162157c56f40f5825a2b7a077ce6308a21ed47318aed0e8a190c44e849a816b2b8430687710e7202d206ec1d508f9033e56f84d90086046407a40cd82ba0d7a05ac0b515c1016602c80e8814f013c4b4401584de09d400f87850b8d003600680dd002a029c01e8015157a2bcc2cd8353034d029e55e8ac315c200f40668abd15e6166c5748aed12a22b8451c888310921d74561803d0f2202dc05c80a70d820c92066c0cd15e2004406780b70385033e579824d047a21140c58327086103365748aed109225445498a3911061ae40a8871d0e46033a053c7910172113200ac0dd15c209340068ae915ca220c51c8ab91576033407d8aed0db62a4c4a888490fe2005445c88790eba08cc357816b06ae243c07786d70dce029c2ed8869102e0c8c3db85f9023e1afc56f40fb801a2ba407d872514720374570818d0f1e2bc455e86a481f72b0c55e803d01ba2b8412680cd01f61a9457841098e8a1ed430980e081f7130456f8648819b2af45798ac315d2003457280dd15c2093401e80090286033406e800d157a2ba451c8ae101f61c940c6878f15e21a9207dcabd02d22af4352800d15d225dc0a18ae50e561dec52e80dd0dce041407d8abb15722af451c888315c2093401e862b1536029c4a78171020a03ec4bb8a5d0c5628e441f81090b4210e2084c78f022607ec08441718eba06da0b4caf10d490336576895107c605440668189031605661928158819b1b5c5798aed02a22bc4218859714722b844a8888310921d7435d86e70fd204dc07d80af036e03343bd85d10bb61944505826b010e1fdc39182910e8e185c14c829282a325dc0d54143801a2af45748a3911060374570803d02862bb435d8a9312a2212433085d11186044c0a8818d0f1e05620a8c14315da2ba44a88883001a28e45728849015e2a4c330810101ba0f8c09c86bb1186044c2e88ae10eba2af4126803d02a22bc4066415995e62bc42cb81a6819b2bcc2cb80cd08b211e40d741518012127411f873482872af4574800d1472037457081430e4a06343c78af10d490516641864082872af456180dd007a2bcc1a98143016e02e4120414395c20934222410995e60d4c570824d133a173c2d083930cba116422e823481bb003401e8ae900121b64525888315862af43888af301ba1db43c68109106a2b7c442804d15e216640a18109157a2bcc00480dd15d21c443c6803d158620d456f804d15e2106a0a1caed0d762a4c42484f30fca1fbc4d8817f010e11aa084c00901ba1db455e8af30e222aec55c8ae9110600345258ae50dce2194057872b14162bc408480dd0eda0034572872b157a2bc4352410995da1aec54989510fe211fc080874708621d0c13d81d710d20a8429785970ba5006e6c4801a81bb2af45798ae911060034525803d01ba04240068abd01ba00f4262860915e22bcc20d410995da2a4c4a888490cc21f941b440dd95ca00345748883015e036c55e803d01a5036e5748a4b15da2a4c4a888490e9d034e57987e50a05033e0808660816b18342e6402192a2104200dc9470a72133a00aca9312a2212424f400d807a2ba4004801512a2003400d8021117202d400a80210ad222e401e801b01f6041446a80090f0a08040068ae912a23bd47088ea31a16220c5618abd0e220d5c0208d8915e631cc3c6881309121f9441a83cb0dea16a42a68adf190609a40268af11e162bac71384010b323514731856b076615d416488e7012a20444c9829710da0ac423e88eb0f6a19dc30886a3122e1ea418482b90ab604bc18340b595c209344418ac3157a0d5c5798125047a2b7c392818b0312102c27880b515e210c419340b58cfa2bcc3748a5d08c211ac0c8860f08620c9a010c009007a006c3c280230402003400a8ef51c223a8c6858e79004200f400d800d15d200245618a23157a28b4579878d04e60d9c1b28855047a1944227826b15d604bc37488010ece2b843bd84fb077900865618abd15e6166c0d3835306ce0d94731802115e6166c0d383531cc60d941b38d8901f6041446a80090f0a04dc7088ae91a161c44639878d00820c7c41a8d45076615dc56f8c83059220440268af11e16070c67b81d508fa114416b88eb0cee0ba415c855b060e1ea448b87450c860f347408405092500865708cf9049a22b44c6846f07d2070c1188651087e35146418f090faa056413482151c4e180c0ea83b31aba095c2ba81ef00410256578812b0266146c160404d8e2229741e3403d8b822af4579401b802a006c45c800d15d2254404a8015003622e40068ae912a2220c5618abd14820d5c57987e5016a2ba401e888300122af457987e5001a005400d88b91586)) (q (ReplayFast.packedGroup 6 0x66431889311256021c43783050f8a26cc23580a8817f209444187111d4602343e3816309363c2c19740bb9a8a39e42ca8e6315da342c0ea86c3136618bc30880571d02245c025818e814b00f46a2801b00122bc43048ef501ae1bcc7848d0b0ade356c0058e2715d6106473c80b1001a0d0c7318aed1b123a8c15180f1059218b4052863f05ae23ac05d88830a16384c31487b50c22024205dc01b00122bc43048ef51d4639e47318d891a1615bc005862d014a389c31f82d711d600345798aeb052a3c240588343157200646428c730c123bd43888a5d0de60a8471387dd0b2a398c5768d891d46342c12e89b30c5e1844740866d05f2245c318818f0392239467b8abb00a609ac24840998f52239433d8e8d1d1e1eac17489310806107a048cef514ba3a043368917031e1ea4472867b1d1a3a3c17489310572133413e40198e222bc452e86f3054218247848aed1572398c75188251576058c3ab8491011a384c00c408195e60a5403c8d4519ee213438b4079816204f2034c8eb084d015e73c8e6315da1d1432181230ce5006677a863f0031014e05f837680372bcc00d84368093025c029402780660d04354401b80362bcc2de85028037009c57985bd001a2bb445c8aeb05c2006c5708501031a13bc0408ae107a60a7c4c6401b80922b940068aeb004e006c57985bd0a9a13e417082950c060ca41b383a3073215d442a83ef0be61944291825f10fa227c303842d061a037c06884448093003457580791a8a002468582a30de61c44579800d15d629741508027154a2bb455c8abb0036384c36883431c4e198c2b78595117215a473185bd1b123a8c14a8603025a160478484e1009229740c68056809333dc118855d111609bc23e82c908a21ed445486110d46245c29e806915e616f4004832906ce2154024823a80d3356c36189b3137a18cc47283e70cf6024403485ce81230024685855d1c4e15a47098ea31ab613043618adf190a26cc3ee89bd0c6623940d98c730e4101e60968af080d327944ce89e3051d009e0138af306a62bcc2de83f4804f2bac5798079001a2bac048800914ba006c709800d0da236246858027031a33dc118888b10262bcc2de819f033a0c941948ae50ade356c43582c910222bac38484e50e22398c576834305c239e4751812d052a0af44dd8f091a8a158c227860300d61c5c2d085930aea251c22882d71c4e0cc43da80ef0c22245c29e8e8100d21d5c11b81810936013c472845b07ce0cfc19e86070cf61d6404c83831dea098c4bb862b0dc22b7a04cca5d0eae08dc24d804f11ca116c3d18341062e1364240409195e204b203cc00d15c20a541e9844f112901a6135882510a20e0c08f8ade804f003457985bd15d6009c57880ba804f003457582e100362bcc2de84f907de17cc291807915d6003427c8af305c217cc291812d1e1216f41f7800914ba1c441a18e790036384c3688d891d46389c3318057004e180c32885710aea09ac099814f0f8e01a412f82150ab2163434a847509e901a6576849b0b0233dc118888b1c4e15bc6858d45054616547318e1315e616f46ad80f10592264c14b82d70e2e251c3da86111d0219b448b853d11ca0f9c33d8091008a28ec36c897706121bbc63982b90e2a1d442ad880500d20e5a048ce63036618d431889bd00da26ca03ccae50a9a180c328857504be21f42c6889f081213d418683cf006615640a38193013204a44274069990608e2013c0270a320baa02bc709052a13e42de824d006e194413587670eea06e40a4898c807f2b8436983368037220c006801b00ae2bac5768af3086e0b845708501031a00dc0d88af3049e09341fe85bd09de1bec06a85230ca2024430380f315fa0c54204884f025200fc152405780362bb457985bd01a5006e57985bd001a2bac09f80090036131450c8a2d14462bac02b8af30b7a10dc1b4895100f201a41548437025e166c1e3888680f328b45118aeb15e6006c21b800d09f216f40048329052a0d9c42a865104d601e41268037021a263203ccaf30b7a10dc00d8369145200242628aeb025e015c516800d052a0ca41b388550ca209ac1a381431dea3a8c7318e7915762ae451181551a1635141518d89078e166c1958c73008215dc1d982c90b2a180c2ba854d05c20fbc27c84ef0a4604cc1338c8310da11f432d876111d621f4101812d1e1228641a1895119ee158417782970e8a245c3d4867b00f201246ae8e270c5e1844740804b0f4606cc18b8635057218c42ad81c9072e169422b413f95c20f4c0c6829513190436237814902ca06e4061c7750ecd01e641e87bf02ea1e8202bcaf30b7a10dc56f80b10e7e067c0ce85588037003427c800915ca2bac00d85d1127e230c463812d15e2015c5168a2902be04043fa814d0931015e1708af3086e04b457885bd13762b943848adf01621064086871114521fd43628563009e180c2d085930aea149c19f8303067a0bfc3e1875901d1006e575801b15ca00244128629001a2bcc21b85bd0e1204b45788a5d145a28a439a89630ece04fc2aa804f0b420bac2b1832503fa0f4c03c87c480372bac579895115be02c4086801b144628645148af30b7a00343888adf01622b943848295083204b4069889515e2263c55281951216138c49a88550706030c0de825100ad05360a689728037) (ReplayFast.packedGroup 6 0x1ea448b86a30c221ed43178e13136625442788075097a326c64c88dd0d1604c435e872f0cfe0df2029c00900362bb40148adf008a2bc41eb8af308623c2c6c48d0b19060c6c07882c9022e19043418d5b1dea2bac2b78e631d4639e416585971a8a1c5c4a3865b00961d84475867705d20ae42ad83070f52245c3a28e270c7d012e3888e8d1d1e0664498892b010e21bc3e2846a808b18a44128ab90e22297437980d702c6258c55d834700ae11ac28585bb02021efc0fa85090e36193445786530bd62a6c3e44029809600a4022803d04ce2bb454988b9157602c455c8711106a229c12987150ee61dbc3e28847051e2a743f64045807a36240048d0b00362bb40258053063e03c416480410bee1a0c3148d5b005202bc549800d15d615bc0228aed008218247858af1117215a41a185951cc636247518d0b016633dc6a2855d00da11f44d9865b05de0a5c4548e270c5e184435180e111ca18cc4de8743110a23d43a340539ab600246c48d0b190a045c320831b0d0603c41648c850036002401486091e162bc4576804b0ad21f740068aeb068616542b78e631b123a8c6858045016633dc2678d4518e6251c2b081c70cb60bbc30882970d4622a407088e50c66389c0e44029807a00a2009caf315e210c405882950102004c066402980a6099c5798ef515da012c2b480b1001a2bac1a180090b2a398c00d8d891d46342c09288a719ee3514118855d0546222c137878308fa0b2432d80a515da012c004807d15e6014c05484310a9a099c575859907721bcc52e80b1106a094437a800d0e2200a2054c00914ba014c0258aed15762bac55c871109c2015c04840a595e23c2c1eb80a51c26114445488eb0cee0ba415c855b060e1ea448b86a30c22389c3da40a58e222bb45208951016a0b1c0e8407d94ba1c4441280fd009a22d41a3868f05f900a603e860704ce02c420c808900520a2c1db810f09b61dd43e185050305024600486f305422a9413388b901621064381808905161d7c16c87710eda04ec3eb82fd10b20d6c1b1890c80af2974388862912c61fd2029c03d0012342c2b78d5b00163bd4576804b0ad21f740068aeb0686006c2ca8e631b123a8c02983d71a8a0a8c07882c90c5a02cc67b82310aba222c23e86c30cb602a44d98f0b05de0a5c45488eb0cee0ba415c855b060e1ea448b86a30c22389c3174053801a2bcc57582950012012c55d80b115da2ae43888af114ba1bcc55282a100ae01fc03c8053037a09ac4188071100223c40dd81f710ea253423440578036012c6a2800915da2bc402b87830ade36245758d5b0122251c685881311020b2432d84c1190a15a43ee800d068616547318ea319ee31cc31281c705de184414b86a311521c0405240b395e610c414a816700f2004c19340a99a1615bc6ad800b054603c4164862d0cb63bd457685690b2a398c7518cf70aba1b0c4d982ef052e22a44758c73014b13046428d5b15da15a42ca856f1cc63a8c68581c70c221a8c48b818f11ca18cc71381c881032bc40598419016203141db81e3059a1f2a025c56f1b12012c4a38aeb15da00f405880090b2a342c0408d5b024a33dc6a282311116157413f408180121654579800d1a16024457888bb0101024600d800900ae351438b40578de6297438885951a1619043ea8c850462058c2358cf70e6625f2025c03d0012342c025826701622bcc57587cd0036015c3048af111760ddc67b82311116204c43885d1011210640bc8f0b14761b645768a931c4e39e400683430e22398c6c48ea3106a229c3c182531a8a1c5431181530cc60ecc3f387c509361d8416482f70c7e384c0844057807a3bd4025808915e6166c1338e2715d6106473c80b1001a0d0c00d8aed157200243888e631b123a8c6858125106a069c67b82511a8a174411882a311161e0c1d98663059218fc16b88eb012202cc165817908620efc02b8745122e063c4728e810c221ed47098a410f1a0bdc05187a081233bd47518e630c7e0b5c475862115e6166c0d385d1001a0d0c5768ab900121c445788f0914ba1bcc04886110f6a384c4418a410fca02d43c6801915760cac24d81a305b20a2c08387eb02da07d4419409195e21bcc7848ef51d46398c31f82d711d62bb40488ba70031012e01e804a80af1c447468e8f033224c4495808710de1f1415087650ece013c413842502361432025c0a915da2bcc05280d11c2610c400d80090c123c2c51d859715d60b2c45d8d5b1c4e39e43ee800d06861c442b78e631b123a8c6858045052a01e46a28cf7016a0a8c11880f1008201b434182c91366198c31f862f05ae184402b83331d0203840cc849b0096021c437876d08d63212068ce791cc6003457583431c4e1ed43088e810da2198c00d8009015218247858af3014a22ec6ad856f1b123a8c6858045052a01e46a282a301e201b416489b30c7e0c1416b866d0c621ebc07040a995e602942cb8aeb059622ec6ad8e271cf21f74006834300360024388856f1cc62bb46c48ea31a163bd4218829507ae01e46a28cf7054608c4078888b0d060b24331863f0c420b5c47580a91c26290405a80bb190a18a444280bf14ba021c50f8f0b0972066425188650346039432683bf0c4d02a657984310b2e1c442ca856f1cc62bb468587b50c223a043368917031e23943d78e8d1d1e)))) (q (q (ReplayFast.packedGroup 6 0x14c00e801915c200341e9809915e22bcc2188056803b35140068af300322b841e9805300962bc400e856f1b12251c03e8d1d1a3e104c67c8aeb030e320c63982d080af0c9c008818b1319012e2b78d89003a251c00c8ae100fa34740298d1f082600341e98cf915d601a4579829500ae059c20c81e300d60214025877680d3320c6a28c7305a100766a2801d15e20f5c7858e7915da002403e87850f3a126c00c8ae1001a0f4c77a8e63003636245798d0b05462bac1a18187190619041d985770592389c00fcea30cc618fc034401d9a8a006c576801915c2003403e80090f0a0f4c5798aeb1c4e342c00f818719060c6c3208343003a1e7426a8e7909363bd42b78e631b123a8c1d985770592196c3b088eb0c7e1d1448b842111ca3a04308862f136600f40048d0b003233e464181d5001a0f4c5798aeb052a113c03e878515c201d46ad8c730601007e6a2800d00322bcc004801b00a62bb457586f314ba01f43c2879d093620947318d891a160a8c2478e27003e0b2407883b3012e051200fce791dea3a8c316865b0c7e1d84475801e80fb006467c82311b12002468587d50aba01f46a2847c80fb00f4576801915c200341e9805300fa026457883d715e6002400d8aeb052a113c7858d891a1633e411887d50912204c2ae826f059218b432d83430ad23bd42b78e6300ea35146ad86c313660bbc14b80cd0c22389c317409995e6003457584c1052a113c01e807480fb0024685801919f201f46a282310faa36242ae847c80fb00f403e40978b360f4c14a844f15c2143c01b824d02ce10641338089064a0af404b8245022a01ac0f88725029607b203ece790012342c00c8cf904621f544098aed00a600341e98ef515c215bc731801b1b122bcc751807d07ae35141d985770592196c5758343030e0a54641844f03aa01d46ad86c313660bbc14b82d711d6026477a8ea31cf2398c68582310faa204c2bb83b30592196c2b781d51ab61b0c4d982ef052e0b5c4758aed104a29743798c73013a326c64c8141026219cc3a28917031e239474086111c4e18ba04ece7915da15bc7318ea31a16071c3088e810cda245c0c78e2705190266785867705d2107c2ad83070f52245c3a286431d1a3a3c1e68e81125618442028c73038d01f6029800900322b8400683d319f215bc00d8d8915e62bc45758343052a015c2278c8300ea356c6a28d0b04621f54244881303aa09bc164862d0cb62bc43798a5d1e1239e44128ef51cc62bb475186c300fa342c11887d50912204c0ea826f059218b432d8ef51cc62bb475186c313660bbc14b82d711d600a43088c73038d01f64d98c9b19321fe41778141026210ac14b867300d30b5c3a2806880eb2bcc2cd87ff06ce069a02bc00914ba209457980b102ce0c9437c81d3034d00860108aec80a700f4006801915be014c570805701662baa02bcaf315c2093456f88350162003428783d3006e002457884e114ba1bcc552807f011e2bac0b38419052a0c9415e80f50e1a069c135893510620ea41cf87670ebe242c1f88541015a0b6c0d681190e15014e006801907a6014c5708af315be061c5754053807a002457886f3003629747848e791a16006467c8c8503aa0c6c3208adf01621f7400683d31dea2b84126856f1cc62bb46c48af31d4620d43c18d5b01e203b4164865b1a8a2bac1a1816708320a5415e870d0df2021413588310ebe044408c84d50ce631cc3b0821b11d626cc1778297019a007c1ce404b864a0a9c15f80970a8a0ed42ab809c803f3c245788e791dea3a8c00e801f0f3a13544f6842e80533c245788ef51d463a0433689170132063a00cc01b00322bb40148adf15d6002401e860915e20b2c57985970c5210c402584670c05012e51d88250e22021c437897d06160e8200cc0090052320c3208aed15be0034575801b0b2a398c7518d0b1dea014c00c856918e6389c04080a5007a02d200cc03d001a2bcc575829500a6166c00480291906190456f859515da006c6c48d0b034e17441b38019063635141d940198592006402586290e2216546858a5d0de6035c026816300ae11ac285897d0f7e1ccc0648cf700e9012e57881c31a8a01f200ccaf300a6166c0d38367001a2bac14a8e791dea00246858029190619042448adf0686006c7318aed1b123a8c316865b003210c41eb82cb0386012c3b088eb1c4e3bd47318aed1d4618fc3a28917031e19d447282e91d020ae4308855b0f6a0c1c70987a914820aa47858a5d017d006673c8aed0c52209455c87111cc63a8c5788a5d01ae2aec1a3850b1c4e05544fe8018819b3a8c45486a300d102d657988030b3210c418d83431b1215342b58d450aea0ecc2bb82c90cc602a423e886d012a04ac29482c081532bcc2cc84310ad615d46a2836f0a9a200c78583d70686362431f88a911d619dc17482b90ab60c1c3d489170d46184414a80c706ce18bc04a81c3120902964b288b9104a1c4452e8aa501fa015c08e850881032bc4270805680fb33dc06e407598e61eca029c03d001200a46ad8c830c8215bc6c48053128e351438b40538012006c01480531c4e36240068aeb0686351464181170c821a0c685831b01e20b2432d8aed15be31cc45c8569008a2bc41eb8af308623c2c6ad8ef5104a1c442b78e631d4618fc45488eb0cee0ba415c855b060e) (q (ReplayFast.packedGroup 6 0x4572803d00222e9c00a859b001a10c40d386030a9a0d9c2ba847708ce11c404386a7003a2bac06387cb089e0c941bf86f5004700b4039401d8d7622142794017802a0004572800d001200f4007c00f07a6006200acaf300022b942cd80070036003456f82670112019c111801515c2182457884e700b90056058801d15d5001e0008007001a2b841e98ae5007a0062003c007002a00f40144015800e00046c48009190a005400b400795e60004572859b0012165457680070ad23bd46ae8e63003636240068ea31a16008c67b82310aba222c2bd88130a2a219c332865b004a31cc01e8ba7034e0e9c1d183a515d6389c31f803f1906011c5768cf70e2215a47318af31a1629741e38031110a2bb452087e500ca0aa4195835080633bd475188a911d62bac1a18e271c261ed430886a30062245c4de85ed031d011e0548af0807f2bac1b38ae50b3602c41338067007e0c941bf80471036125a020cae50dea097c227803f8ca2018c10f40319a8a12ba012caf300022b942cd800715be02c4430803d034e1cfc1b383a306ca018c01283fa804700540008009001a2b9401e800f849a2bcc2cd81a700320d9c1b2800f007d0056126800115ca2b7c01e8834800f00046c480070082001c0008d890012342c2ca8015049a33dc118888b0aba1f4200ac0091b12000400385951a1601240068af300120004572801515d60a5401880b7004500c657980091b1200045728015000e2bac2ca8d5d1a16007464186410fa200c4639886c809333dc118888b0aba1f42020ccf915c235740048d0b0082157407b8d450e2d0066579859b034e0d9400c40319936326435e8131044e251c6a28716805300242ca80011b1200346858029049a33dc118888b0aba1f42014caf315ca166c0d3836506ce362400488351906005c03a8023817200fc227401d95ca166c133808900ce10640348223022a0d9c0244019889e01d2003c03d1dea3a8c73c8e631b12002402080010bee219c685831f0a2a0b2432d8e270c7e0b5c475800d15d60d0c003824d19ee2b845948af315ca166c6ae8aed0036007412680091a8a01b4570871119ee2ca473c8ef51a162904154878d09361d1448b831311ca3a04308862f136612bc00c8226803b384c3da80230c222184133808900ce1cfc014822300c6017200cc2670b0d001e6c4800918e6010400085f710ce342c18f85150592196c00a8af315ca166c73c8ef51aba398c576801b001a3a8c00c80b1016e02e464185ab007a2ae45d381a70ab20cac476856b06ca0f4c6a285750b2a1c4401f84bd19ee152c5758e27068618fc31782d70c2223ac0148023018e384c0038951003a192c018403f8e2200dc28788ad02c205242378af10372059452e877508d500666c4800918e6010400085f710ce342c18f85150592196c00a8af315ca166c73c8ef51aba398c576801b001a3a8c00c8c8315d6389c1a182950c7e0b5c475803d15722e9c2d486f9034e01d413485d115c233dc0118e1312a21f94195856b0aea00c4003864b003900c65708a41055233dc57980a10382225c264803f019202ea011cef51d461ed43088e810cda245c6a28313095e018200ec00915c2165467b8ef51d4639e47318d89008200042fb88671a160c7c28a82c90cb618fc16b88eb001a0d0c00a8af315ca166c6ae8aed003629043f28885055202342b5854d08c215d45788803016a224c04a80230175001e77a8e6315da297452b8a61010e2bc478584b107ae001c00f401995ca00f441a40179aba2b946858ae119ee133c0ea882e802b0034579800115d62b942cd8adf00ce022413388610162106407d8429002a0ce421f806300be16142468484802b2b7c572859b018a0c9407d4001803a2bb400a80170c520064570804b0196201c000800d0062113c1e9403195da005400c801715c20074025824d001a00dc31480cb100e2a4c018404b95da09340068037117218a4058804b00a603fc01e870680a72bb407580e907fe082a025c65f12ca209405782bb0fb218ec40383ff0272016200bc03d15da00740578019001a005c575805280632bb445c888901c6210447a80e6802f00f45758aed002a007400c8ae10036093456f80b1154a1bcc29d808f0f1e297445c8a93001a00dc05984c70b9e26640734015807a0024025801919f215bc6c48d0b002e320c32081d5002a251c6398cf915c236246a2847d0efe0b4200ac00d15da006400e80af002a2bac57882cb0061005603c801b15762ae40048d0b003233e400b8c8303aa0c6c320800d15d60d0c713801d15da012c4128e7915c2398c6c48af31d46297425085330eae384c0aa8c730da21ed400a86630c220b243b08e810c7e19b447280e11e120f4c218805680f300640258aed0c52044c00680010df2113c1e9401795d62bb4025801d001a00645708037049a2bcc05881670832005c0048629016201f41448825093a1cd400088c301c61a6403c827b0302121a00bcaf1117601e400b82dd00f6026c08180f9070a0bec074407d8e4a0ab2029caf1059600c65798af10b2e2b8412683d30862014c0fc85dd08da11ec01885d280d302c413387cd06ed012e00c8ae1001a0f4c56f8af30096061c575405382b22bca025cadf007a007457889770de6003400c83d301622b845798aeb02ce1034156401d807a) (ReplayFast.packedGroup 6 0xad40fb800309b621bc53a8822802f00545728001017a001c12685a904d626240c5884500121be40068aeb0bce055c578825b14ba0dac21d86f30a222b7a00ac001017a001c4228abd0031004e0048001017a001c00686f9108a26240c5824d0b5209ac00a801315da2b94575835d15d20d8445c8951002e00040068431157a085a00bcaf114ba2af403f883b0eae1bcc3b3855503ba244447c890b0b0205f422a401395ca004c2f387990335005600080bd000e211455e801880272b9411581f306b22bc42258a5d00fe024a008cd450545003655e8af2800f000405e800915c21c44003800d10ca00441638aeb0ef2220c1b087e5157a26ec009880104d6229a009c3610dce1db43888af10972165c22487fd010e14a428d87c708d6111c13580a680232af45798ae900020d74575400d95ca004c572800915c2001c3888001001a29740268801095a09ac027810a801b2b9457080070eda1c4400080bd15e2144c2cc801514820a143c680110dea16a401c826915d610c41b8812f110615d41ed852f010e00341f680e8802b144c0008ae906ba2baa003caeb00022b8400a801700360d7470880091a1633dc118888b0912204c5748a5d017a220c00e8aed157a13ac07886550ade356c3f28d450e2e17c44088a410552126c73183610e221bcc15080d70b2a2ae406d80ab15863bd40ff83c91b1232144a381d508a21b0c45489b3080e1a8c1728007002a00045758ae1002e006c1ae8ae90012297405e8883003a2bb455e84eb0e2202ac1e48adf15721f941b089bb14821bcc15080d7081e0bc41f583f3003e250c08086c50c16013c2d7801111da1d2c2c981810116162408882630f860d2c010401f803e160430140079282030400f8e790b0212a425d8e81000e073a010c51708b5007e5748ae115da13ac1e48adf0c9a1fac1b08751005605b43238797076207ac0ee892d124a08b43058827114e061200ec35d15d20d3c2b2808d0501006e55e8af2802f00045728abd09d50056575800115e2005c00d83610b2e179c00e8aed15c229041548a85118a008400a401d8b2e09e200dcabd15e5005e575800115d20d7455e8af2802b1f6c05182f70f41004e00084ea80232b84520803a801f153c46c874505ca04d2000cabd0001003657887fd018e049a003cae50de62b7c20c84cd019e09ac0b740019586001c0008ae515e615e401e8422800f0034579800f000e02e405b8aeb02b5001e01e8aeb0002003c570801b000e1be43528af114ba14cc261400f8002006c003860915e21a92003c00d00022bcc0078aeb000e2b842878037049a0f4c2bc82ab07fa0d4c14e838d115a0dfc0db807700a1001e006800f0002006c008801b00121c440068aeb0686001c412800f1cca0004579857905563bd41fe8d891d46342c73c835308661a941e0838b1a8a0e545788f0900e20a8c1e18a5d0de622d41a387671c4e013c3ba80130b820f82009ce1309861b4467b866304621d8444588eb07660b244c9829703ca245c3d4867b05d2107c2ad830709aa0d1401983410fd6194c02d85ea800f003c0008af30af2003415583fd15be02c40038ae107a6093401b850f00de2bac0b3820d071a0e541bf85ab006a020a003c007001e0004006801b00231c441fe8af306a61a941c6839515e20e7c52e83930cba112c016897d15d60b8c25f400795be003c0008af3001a0d4c1c680071b1200246858c8506361904007800d1a8a0ecc16480010d4a2bc4379801b14ba15dc1fe8af306a60f042bc86cb0eee3c241c684331cf22b7c0588e651dea1c440088cf703aa11f45758e270686106400f84d90232010c01384250185001e570800715d500465798aeb000f15e41558006801f0004004800f15c2004400986a50101004e00080130d4a2bc2009c0110012006c52e800d15d60d0c5d3803d15be3624685800f19ee08c457085950faa1224409855d04de0b24316856915762ae4388856f00021a9404884631ab6251c6a2865b0d8626cc1778e2718e6356c56f87dd190a165477a8af31d46342c0e388f7056223ac0e48259032e245c0c788e505aa384c3f285028023003c570800115e615e400d80090d4a2bc40088045007a108a008c0090036003c570871100021a9457886f314ba0a846858ab90ade36240068ea3007a2aec5758ae10e221a945788a5d0de62b7c058841901ea0d0c67b82310b2a1f542448813190a075413782c90c5a2bcc23189470cb615e42118d5b0fba3c242198e791dea31cc31282ef059e23ac00888f703ca245c3d4867b05d2107c2ad83071e3e3c8429584d90b7e134c01981190086080c34682710505004667b8ae10b2a2bcc2bc84231ab635140e3400f95e6003428780010af20aac169800f15d60a74227850f006e09341fe879b0642056c1bf88ad005e0812007c0010d4a2bc4579800d0a1e15e415582d30036002401e8019008a00dc56f824d01622bcc2bc82ab06422bac003c29d04210006579800115ca006c003800f15c218245788aeb018e004c2cc8a3b0e2200440068431052a00f45d381a70a9a15ac1d3836708e215d423b84670082021c3e58a2f0ab20dfc00e80228027003c0008ae10036001c5728609001a2b7c575803d106a0944009400f849a0004572803d106a00240068adf001d004600d8007002e2b843048af115e6))) (q (q (ReplayFast.packedGroup 3 0x220c29c8013002e000c578875715da126c73c8e631c223624685856f1ab6002c1e58019002203c416488110ec210ec3798823011635140358abd04f2164c39a804f0d723bd4784809f081e1fe41e48adf190a044432081210e2e31cc4a3825d08a226cc00740058aaa02ac0fb854102c6001456f811106721f0c06c814b0a0e06b200cc001002a2b940048aeb001a0d7457480bd0df2001c12685a904d6004c00b800315e210ec379882301162bb455e875712a226240c5840f0ffe16ac16282ed0c060ebc15785810fe607dc4a082f680072bb45728361081e0b2c218859700aa0efc3ed83ad042e23b405182f70116) (ReplayFast.packedGroup 2 0x41409b86dd0f4a05f43cb8163130a09dc2f24005801a000400a8ae5002e2bb40048aeb06ba2ba41b080bd0df2001c12685a904d6004c0018af1157a09e42c9858b08761bcc411808b14ba1d9c39a804f0eae027c207801900d617640028001017a001c12685a904d6002437c801515ca2bac006835d15d2)) (q (ReplayFast.packedGroup 1 0x2b740008ac315cd000601e8ac3002e2bb400a8ae50026000405e8007049a16a413580090df20034575835d15d2000c5788a5d08761bcc4118767000a) (ReplayFast.packedGroup 0 0x15c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008004000000080001000000000000020008000000014000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008004000000080001000000000000020008000000014000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008004000000080001000000000000020008000000014000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 52, 87, 101, 156, 175, 206, 219, 235, 251] 0x800080008004000000080001000000000000020008000000014000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
