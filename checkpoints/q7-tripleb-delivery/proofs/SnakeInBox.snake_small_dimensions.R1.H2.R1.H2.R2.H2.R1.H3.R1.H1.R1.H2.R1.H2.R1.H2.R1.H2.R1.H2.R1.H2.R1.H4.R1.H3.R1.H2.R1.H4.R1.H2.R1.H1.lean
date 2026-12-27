import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1b434865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744681d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1da3ac668cb)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x121892)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1de344678c7)) (.fork (leaf 0xf21a433849) (leaf 0x12c828))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbdd742e6)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d432835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62bc5588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023c4748d1)) (.fork (leaf 0x1722644a889) (leaf 0x141852))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdb5af24a)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da334658c5)) (.fork (leaf 0xce18c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4d897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043e841) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3544a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1941a825)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x6704e)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11f80e)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43b839) (leaf 0x110619430))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe05b9370)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ca1d432825) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c436851) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a2540e815)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd0d9a244)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x5)) (.fork (leaf 0x1822844f89d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11e80c)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023e440879)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12681c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e27c4d81f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1be35c6785f)) (.fork (leaf 0x18622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xb8d6a236)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d439835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x124818)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43282d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16629451883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x120810)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc4782f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a26c4a81d) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe35bf24e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d63346588b)) (.fork (leaf 0xea1a432845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x104a07) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1be36c6b8d3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x12e25449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xced96242)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xbfd782ee)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1942a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd219c32863)) (.fork (leaf 0x17a2c4568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdc5b1360)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da344668c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x20220438861) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb6d66234)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd55a3344)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234467851)) (.fork (leaf 0xe21b435865) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc758723e)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2c45788f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12789e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 10 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1d636c6588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec39863) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1422741081d)) (.fork (leaf 0x1622a453889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd259d338)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61b43582b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x4e01c)) (.fork (leaf 0x14227c4c821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc357f2fc)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdf5b736c)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x116a2b)) (.fork (leaf 0x13224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbbd702de)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ea1d439865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc558a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd8daa248)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc3584f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x14620c11803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xcad8e240)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x145683504))) (.fork (.fork (leaf 0xda19431845) (leaf 0xe45c1380)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1a432825) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3d479875)) (.fork (leaf 0x17a2844e81d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1b235c6a8d3)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a29451825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xcdd94242)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d6394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11d88a)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x1338b6))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722844c889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdbdb035e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da374668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e4748d9)) (.fork (leaf 0x17e2844f897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043c861) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb5d64234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x106605408))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd4da2342)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x6b056)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc658523e)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235464859)) (.fork (leaf 0x1021e42c839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc5388f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e638c69873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe0dba372)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 10 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1171a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd1d9c244)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7)) (.fork (leaf 0x14227c4e821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239452865)) (.fork (leaf 0x19a2744888d) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762744d893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdedb624c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219c32849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb9d6c236)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xea1cc32855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xd7da8248)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e234466891)) (.fork (leaf 0x10a16d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11620c05803)) (.fork (leaf 0x15629c51883) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe3dc037e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744681d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43685d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b635c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x122814)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21a432829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e899) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d432835) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13e2744d893) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xdcdb2362)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3446688d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e27c4d897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb7d68236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b45582b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e2644b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc7d8830e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2744d895) (leaf 0x143856))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe2dbe24e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1ba344668cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043f841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11a804)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda19416825)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x123816)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5b036)) (.fork (leaf 0x1822844f821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44680d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc4581300)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdfdb836e)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a433829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023846c8d1)) (.fork (leaf 0x19224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbcd722e2)) (leaf 0x1e62cc49833)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ea1d439835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762bc5588b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b22644b889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd9dac248)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xcbd9031e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1be35c678c7)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1288a0)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1a432845) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13683c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1de3ac678cb)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3382f) (leaf 0x130830))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xcd593242)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21a433829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1922a444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11d80a)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d42a835) (leaf 0x133836))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b22644a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdbdb024a)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xee19c23827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2022043c871) (leaf 0x138840))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb5563234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22e454889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd4da2246)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x6a054)) (.fork (leaf 0x1c22844e899) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11f88e)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e434839) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc5582f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e638c698b3)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe0dba24c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1541a815)) (.fork (leaf 0x1161a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd159b244)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x85)) (.fork (leaf 0x1c22844f89d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2744888d) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11e88c)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2f45682d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x12689c)) (leaf 0x1ae32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0x12b826))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0x109151) (leaf 0xb956b236)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1d439865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x124898)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1c234466851)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629451883) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x12223c46889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x120890)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1de2c45782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe35bf37c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca1d434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43d86d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xcf597242)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a432849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc05792f0)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2b45582d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb224a)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da374688cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438841) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11b806)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd5da4246)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e234467851)) (.fork (leaf 0xfa1b435865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc758730c)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2fc588af) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe25bd24e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1a2334658c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043f879) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61ec39853) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x4f01e)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2744680d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc3d802fe)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc33837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3345688d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1b62744d88b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdfdb824c)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a433849) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023846e8a1)) (.fork (leaf 0x15224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbc5712e0)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xea1cc2a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd95ab248)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x18620c21803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xcb58f240)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2bc5582f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2844e895) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x128820)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 11 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1b434865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x102a03) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xce595242)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d6394718a3)) (.fork (leaf 0x13623445883) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215429815) (leaf 0xbf57723a)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d432835) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1b22844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xdc5b124a)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3346588d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2844f88f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043c841) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb6565234)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10613f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762bc568ab) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd55a3246)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x79072)) (.fork (leaf 0x1822844e891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc6d8623e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1de2c4578a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e638c59873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12781e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d636c658c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61dc39853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x15229c52889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd1d9c336)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x87)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da39452865)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc357f23c)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1b62744d893) (leaf 0x142854))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdf5b724c)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc758db)) (.fork (leaf 0x13e25c4781f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x18628c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba56d236)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc32835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9611421803) (leaf 0x20230440841)) (.fork (leaf 0x1d62b45588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3ac678af)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x10c15d) (leaf 0xd85a9248)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc35867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d638c6586b)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xca58d240)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744d81d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe45c124e)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 11 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xda19422825) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc758e3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xba1540e815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16626c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x122894)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x126645488))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc157b2f4)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023c440871)) (.fork (leaf 0x17a2c45682d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10115f) (leaf 0xdd5b324a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da3446688d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1be35c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb8569236)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x720dc1a833)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2644b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd65a5348)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233464851)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x14e29451883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15e27c4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc8589310)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1de2c45788f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe2dbe37a)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 10 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba334658c5)) (.fork (leaf 0xee1a433847) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043e879) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4561234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1d22a452889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a25449815) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x123896)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x6604c)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e2444788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc4d82302)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43b869) (leaf 0x110619268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe05b924c)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a233c658c7)) (.fork (leaf 0x1d21c434867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x102139) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x202384688a1)) (.fork (leaf 0x15226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbd5732e4)) (leaf 0x17a2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d432855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422644a889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12581a)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x121812)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1a233c668cb)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422744a81d) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xe5dc4250)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43467df8c46a19f3efc6225075a0ea30fa866d0751879432e83a8c3aa19341d461c50c7a0ea30da83cd0791839431683c8c1aa18741e460c50c1a0f2305a85fd079182942f68458c0ca0f741ec5dd50bba0f62ee285cd07b176d42de83d8bb4a16b42245d65087a10e2e5a859d087172942068408b84a16342045c15083a1062dda83bd08316e941ce5b3907320ee2d62857d07316a942b652b87daa157295c34850a994aa02a2853ca55014d42965288096a147294401f50a194a200f284fc87f14c942763898ae10e21426e2f38a3d0ee9426638a86870db9425e0808a5aa12b34c482b8d32a12721c443a8a72a12325344a7904aa11f1b7456b86daa0db2e345c7906f8b520254531507d8b6a299283ccc1120aa304a83acc33186a41c60ae8a5ca0ff307c54f8c20a10b313c3568c509f7f310482e8c42a11b2ff45fd8bd115322f4a845cbbf2116422483d8bf7211a2eac5dd8bcb211641ec8438bf7211a2fe45ef8be117a22f4c5e38bb91f7e2e9a846cbe917ce2e7454b8b9ea117422c846907b177a42245d79085173642045c5907f20e241d483c907d20de41b477c8ef7163541b68368b28a0df41bc59b507da0fa2d0283cd079169d41d683a8b5ea0e341c45b7507fa0fe2df2846cbbf179d422e83d9089210e2f8c5f28bd117a62efc5e58bbb175a3efe5ca8b8d15222e3a839d073168641445a25073a0e62d1a83dcbb120b62eca844d087210a2e62843d087211241ec83b907316d22dac5b18b5716b22d4c5a38fbf168942268418b78a10f42045c35085a10a420c83f8b7aa10b42045c4508396e241645b9508196fe414c5c0507fa0e241ec5b65071a0ea41c45ae5075a0f241d45a65079a0fa41e459f507da0fa41fc77b8ef5163141fe8368b26a0fb41bc59a507ba0e241dc5ad5071a0ea41c45a55075a0f241d459e5079a0f241ec77a8ef3162d41ee8368b24a0f341bc5995077a0e241cc5a45071a0ea41c459d5075a0ea41dc7798ef1162941de8368b22a0eb41bc5985073a0e22ce483990751dde3bb45885075a0da2c7a839d06f165941c683890731de23bbc5895073a0da2c82838cb2f20df2954595506d94a22c72835c00915aa002a834c00915a6002a833c00915a2002a832c009159e002a831c009158e002a830c009156e002a82fc0051506001a82ec0051502001a82dc00514fe001a82cc00514fa001a82bc00114f6000a82ac00114f2000a829c00114ee000a828c00114ea000a827ca5714a629ba826ca5514a229b2825ca5314ae29aa824ca5114aa29a2823ca4d00154116525800aa087291c0055041944e002a81fca25001540f6511800aa07728840055039943e002a81bc9c3001540d64e0800aa06726fc0055031927e002a817c93d001540b649d800aa0571fcc00350298fe2001a813c7ef000d40963f68006a0471fac00350218fd2001a80fc7e7000d40763f28006a0371f8c00350198fc2001a80bc7b9000540563db8002a0271ed400150118f66000a807c7b1000540363d6800aa0171eac00550098d46001a803c6a1000d401634f8006a0071a7400350018d36001a7ffc699000d3ff634b80069ff719dc0014ff98cea000a7fbc67300053fd633880029fe719bc0014ff18b92001a7f7c5c7000d3fb62e280069fd7170c0034fe98b82001a7f3c5bf000d3f962de80069fc716ec0034fe18b72001a7efc5b7000d3f762c780029fb716340014fd98b16000a7ebc58900053f562c280069fa7160c0034fd18b02001a7e7c57f000d3f362be80069f9715ec0034fc98af2001a7e3c577000d3f162ba80069f8715cc0034fc18a8e000a7dfc54500053ef6003854300093eee003854100093ee6003853f00093ede003853d00093ed6003853b00093ece003853900093ec6001853700013ebe001853500013eb6001853300013eae001853100013ea6001852f00013e9e001852d00013e96004852b00153e8e004852900153e86004852700153e7e004852500153e76004852300153e6e004852100153e66004851f00153e5e004851d00153e56004851b00153e4e28b80089f2314540044f8f8a2600227c6c51100113e2e28680089f13142c0044f8789ca00227c2c4e300113e0e27080089f03137c0044f7f892200227bec3d700113dee1ea80089ef30f4c0044f7785c600127bac2e100093dce16f80049ee30b740024f6f85b600127b6c2d900093dae16b80049ed30b540024f6785a600127b2c2b900013d8e15b80009ec30acc0044f5f856200227aec2af00113d6e15680089eb30aac0044f5782d200127aac16700093d4e0b280049ea3058c0024f4f82c200127a6c15f00093d2e09b80009e93030c0024f47818200127a2c0bf00093d0e05e80049e8302ec0024f3f8172001279ec0b700093cee05a80049e7302cc0024f378162001279ac07900013cce03b80009e6301d40004f2f80e60002796c06f00093cae03680049e5301ac0024f2780d20012792c06700093c8e03280049e43018c0024f1f80c2001278ec05f00093c6e02e80049e3300bc0004f17805a000278ac02b00013c4e0028029000d3c460028027000d3c3e0028025000d3c360028023000d3c2e0028021000d3c26002801f000d3c1e000801700053c16000801500053c0e000801300053c06000801100053bfe000800f00053bf6000800d0005) (ReplayFast.packedGroup 6 0x26ec527518f94be20cc57f8830a36b237453951bb9d92419c765512fa25e29628d3d1a72376469c8da9051006600dc01a8a5f14b241bc8c78a5b0482092c7c6907d20b23c2477e8501133e28ec85291a72296297a852ca61078642a405580af0032007404c82a7214a2a4c3d386ab232a46dc8ba878f233e46cc38386db029646e40f751bb89fa299a8dccf5903ee0a928cfc0350066296401b91750f2a1e3435587a714ca297c4cf905920a23bf44c4894f2122460c2e6919f0b22186c4ed864d0ca640748ce904f0db63ff438851b7a32a1aac532899f1222246c8d286d90dde26248d18895212146568ca8a5aa35f3ff47ff86d4a36b469c8da80351e2e00cc01b8a5f14b241bc8c78a5b234e46bc8a585010d5628ec4cf8a6120fa0f0c8d8898923661b648b78a5ca36b13f453351b394b61bbc3759194a363299401a86ab14be267c0198a59006e416478b90511dfa253c84891830b9a164439e82630f2e45d487b86d91222246c328864d233946be8d3918f14b641f40198a5920de46bc0198a59231e296c83e8937235146be53083c3235a13f453351ad94ca00cc52c80350f0600dc2e890f70c9a194452f91791236244482c905114821a9c3cf87750e72460c8ce899f0db146ae4cf87fb0d6a26128d4ca5b0ada464a8b8c825105621528ccc73b0e72412a8d3d18f14b600cc52c906f14be00dc78b91a7121644a48ba879704ba071452e51a7a31e296c0198a5920de00dc78b91a7006629648378f091dfa463c52d907d2332298485480ab0032026485283c322e23e4c01a8a5f006e416478c8911123a246c8b0839914ce0cec3d3899f0d56469436c8717233a468c32686ef0c81469e8bc91750f2e09740e28a5ca30722548c151a594b617d43018644a347299438b871b233a459c46188dd14e646865198a4ea33f0a4452e515185a222f28b8d18f14b600cc52c906f14be00dc78b9171121644a48a85171a33229848c78a5b20fa00cc52c906f006a297c01b90591e2e3c648b883c30f0617448bc90f71222245448e891b22c219443268a630732299c19d86a7233d45468a89174a33f46744cf86d8a33b299438d871522ce466e80e904ea333463c52d893720fa00cc52c8f170ada464c8b887a72329465e52f8863134620d28cac63f15d219028c9ca5b0f3e174431f514d9d8e3af48a650a79d1e26ac7485175a2ea29628bcca590f06174430a518fa31e3c9c78c8f15227e463c1e08a60a2af175c30a518f94be452c8c7915714be1fec01a899f226e00cc52c906f1e4600dc7848f171e323c548288efd22e645e44198a950d5626dc4c28987161e4044533918d230218548b68ff72096175c8535191803602b28c7ca5f229603d48ab8a5f0ff600d44cf803314b241bc01b8f171e32414435589b7130a261c5878a6722c220cc8089171231b29643c191310c2a3fdc2ea904aa317299449288c4a2f345e452c518983ba096a8b0c90b22c1461e355898ca30b3fcc36b512fa2e645e68bc8783225d460e449904aa3031e5c8bfc1d104b945f63848aef0e1545ee430886314e544b68968a5ea2f3296412f909722ef1e5c8bac61515d2184a8abd15714b945ce48e890b073545c612d81e504bd455e2808a9522ae3c5c0e2825aa2df1e5c888516d8dae2bbc36a515794ba00cc01b8a5f14b241bc3c18f231e2a44dc78c90511dfa2a545329157078229848b684f914ce44cc4cf8a5f09f2299c53086a722b145b652f899f22da1a9c0198a5914ca297c83790511dfa44cc8ac516d94ce0fb426c914ea2d73fdc825516994be3fbc883904f204620c28b3ca19143629ca8b2c7d510a1458e20c8ab90835453e53381cb229d458648a891d14c60cdc1cc515fa046413a89dc2c52275457653288c5161622fa8add02b209d45664db87fb147242444c651578a0244ba8aac15b090606a28a9ca6110a62bfc428512994b21e0c89451518f2e097a87dd0fb14c5453e25b84a8a29b3b3c7628ed71d9a3b8476a8ee91dbe3b9c86f50a7872e0cdc85290a70132141c055514b8a0214148a4c99f228f1aac8a2c9b722871fec4c2513f94c244fc55d8316a28329144028984a27f0c6c530513da0ce139a89dca6310fe245487c87cd115544e61e08a60a26f028c52e51358532098a899c8950baa1cec2c851318f061ad4892512fa252296484b839b0ba2247430a512d8fee44ae3df8832a253296448585dd0c29449e1d28a70a24b15644cf86d6a247298482791070fa22162890c0930b56298a7a9c415083a3d4c21a904ca03b22f480e88c2a23f415439a86810cf144760ad8424a237299c39a9119941a27b288bc7290e5a43e288ac26f03a20982889d0550d021ac433c5111838a098a887ca2d221b280c4d48a48a2171e243c88a72a2132964047826f01c9441e432885f209d441652f855710ca20da881c61914b1440626c84a0a1ff247c4938a72a1f3232c87c50fd86820d0c82450fba1ce22a487cc8cf209d43de30e8a58a1eb25a438650f38216043482650f1942e283425450ef90fa220482550ed94ba08545518210a1d7028452e50e990ae2982873ca63114a408c45450e586720cd482450e389b22972870c33f067a412286fceeb1df5425684a8d3ca1bb425469d50dba12a34e286cd0951a6d435e84a8d349f7f3efc62650d59f7e312a869cfbf1891)) (q (ReplayFast.packedGroup 6 0x3c643c186a7242e47b48bc91470f3e17444888915123643dc5318a650ca2193419d899f20061b64827871b0fa2459c46388d914e641ac51a90a4a42f3c8c78a912f14b60a4c083515b9fca456a90ac6531281484e3c1829122dd475652d829d020d41f60838a5aa25f44bc83e51818f0646028d3d04f0f8a22b2897ca5d23b63c6478b8a5f006a414482c8033006e44bc4cf91a6a25b463c52f85a30b3644b43e291d5209e412c38a86a50db547568c78a5f0b464752908ca5b152a04028bbc9ef15ee27d28d3d1a7226e29648f48a9514b615b48bb8297232945de4978a64a3ab166c89687c5209619ec82751a794b2297c8b987830d4e469c8018a6323aa480e1cd8ac1072d44be78a8f191e2e00cc01b8f2314be476c8978a5922e6480c8bb8a5ca0fb476c7938f191e2a44fa89bd13720fa296a907cdd31bd1483635589b70ff6472a905ceb9099a3aea8bbca59152a07fc52d917704b9482671f90631c81481e4db898ca40b3b148fc52039e2a3c6478b8033006e3c8c52f91db225e29648b9917914b62a5452e520194b60a6408051ff958612a28fec3e30945469e3c1918f14be44b43e285a30b36469a8f0c7830ba228e435a91990ee9469e825904f0d5e400a8efca6109120c5a8edc0350066296401b905920a2476c8ef91ed234e47848f6907d01ee3e4c8548501147647ea8f0c4fd14cd3e4e2f685fb1f2647828fdc6ab14be267c36c90032366457c4c4915d2122468c2c9904ea37746ec76751f9a3763b328ebd1d714c547b649a8a64a34f297c4cf91db1e2e469c3cf87a723d1469e01b803323b6477c82c80351e2e469c8f68a6723ea29728fbc805106547d61ee91dca3db296483e80f721521aac8f0900322be47b48ae51f38f3e1e9c8c48a5ca2d712d42555017a02e45aa8f8cf930c89409652f9025205220c28f7c6e50dea1b628f6ca5920fa42a48d1904f1fce16842d18a6323ce47a43d391e122da052c52e81c503ee13240f551eb852229728f4c25f1562096a8f3ca590f06174430b51a394be406480d8830a35346a48f287a714ba071412d50a98bde17f48548f9395ba191a8d8c783236147862f685fb0c89456652f91070ff620d28d8c6b520071b6480186d6a3733ae42678ebaa2bf3fac8af519f8d6a28e44c450a98bde17f4322515fa2be413a8efd1df09fa299c8ed80f71dfa3c2483e90a9015e00741538a65126a477c7c691a7006a297c0198a59006e4164828919f0a02477a8cfc99f0d5628ec8d687a7049609048ca91b722ea467c3c791b30e0e1b6c0a591b903e146b652f80350066296451d86ab133e00dc78b91ad236226248d986d922de29728efd1db14be00cc01b8f171e32463453391db20fa299449a803514be00cc52c80371e2e3c6482c91df22b2478482c8037006a00cc52c8a5f23b641f407b8a65126a3c6478b91df1f261e9c488891b234a46f444b91a2a3c347848ba51e5926e15b48ca51e394c2120418c518da31a29628f0c79704ba07fc52e51a3933e1aac36c91b32345477e532893520fa456412f8ab104b545665328a590f0617448bc86a7228e43dc488891b112e1944326919d133e1b62899c5cd0b21401680390050da9404666f914ca37b24744858398a28f29648949179123a0e628c6d16122f246048ba51db806a00cc52c80371e2e3c648288a5b23b6299c8c6914709fa1aac52f899f22c246f48c091250db2400c8089138a37b1aac52f899f0f0644c436c9003237a40464db9010a28f299c27c8a6707c6477452e515f94be457c8138830a3ab17743fc8617106a3f9c88351bd87822982808ca5f0ff6463c41a8987220e3fdc80885932095473e25d84a6a31b296c8c683c114c146368ed8a6714b603d401a8a5f006e00cc78b8f1920a2463453384f907da477452e518d933e1fec35589b7130e452c52f899f14b245848c79011231a074412d51dd94ce13648a751db806a3c5c019803714b644dc07a8f1920a2476c8ee8a5f239e140452f8a5920b2267c8de91d504b62ac412f51dd878229828edca5b23b6477452f8501133e28ec8a351dd878229828edca5b23b6296c89b80f51e2e47745328a5f006629648288efd22661a9c4cf9158a3bb096c558825ea3b70f0453051d99d82137476151d786ce2ae41b451d594be2994498899f231e296482c87830d4e45b436c900322be45743e8904f0b2645628a6d1bb19fe33ec6898d111a42347c6978d2d212a43746a88d4d1ac2357c6b78d6d1afa33dc6bd8d911a1a36346798da71a3a368c6848dbd1a5636e468d90db1baa34a46a48de921b235746ff8d451ad6384c6ad8d791c4635a46c48e311aee367c71e8d851b6a39246cd8dd11caa36c46f28e631b9a37ec7388de11c1e39fc6fb8e1f1d16382c7178e971c3638ec7508e2d1c8e3aac71c8e531c8a397c7288e6d1cb639ec7348e871cf23a547428e9f1d263aa474e8eb71d4e3afc759914ca2bf3fac8af51bd94ca24c452f8609078a46f412d8ab104bd46f648586a7237a1b628e9c21f14e147464db8984a39f267c3fd91cd8d5626dc8e5c987161e26128e4c7170e3629ca8e2d0652389471e73a84391ced4716234843108ee124a8e1c6e90dee1b628e0ceb909963aea8dfc85b15c221628dec71b0e2e29944888915123a246c531839922ce0cec8ce88c311ba29cc51a87a1214b) (q (ReplayFast.packedGroup 6 0x22c445c89b50fea40ec53951e18f3e4782919c803129a260a918c5b3212148be2648362a45b412c84886b11305474e52d91d3078229828e9ca5f22b21404906521991822992911c803106545668ac8a5ca3df441c41a512f862e29828accf1522b23c64793912f227d48a66448c9ea25b33641108cdaa25f00cc01b8f151e4644bc8ac922b1e32296452f91731e2e00d4912917520b241444cf912d14c6480c91486ab200545364638ae7118148ae0828a5aa2b3456452e91f514cd44364568a629fb73f6c7fa904aa02f0f8c8a7516b87ba45aa914ca5f14b21fe42e988350c2e1934883516994b2457c8b48612a35f1c54352867b0db545668ac8a5c9fd329647f68fe90c25461626081ee9ff33fe48c252178d5e451e3418678a2b3297c4cf803314b23c5c01a9225006e45643559002a2b3456478a8f23225e451c85291ed242e298478b803314b200d49128f25190631746278bfb217a41e45df8b6120e6420c8409087216a41ec5e58bd117be41b45c98ba921762f1c5ed8bf51812431461890751f7e316c636803716a642bc5b2907721622e445d290b917862f5c5f98c05218630bc86690d518b231a46408c95173a2e8485b8bc117aa2fbc60090c11856432c8698c5718ca31fc6488cad1e4e41647868f1920a20f041df83b917ce2fac5ff90bf184e43248688c5518c231ec6468ca9198246bc91486f90dd61b62914d2212412489490d916d14c2123c18c8e6705a2355c74c8ee31bda29948378e3519de365c6828ed114be429c6bf8dab1906358c6b88d17232a3f7c7eb904f198a33549148e2922be1aac8128e05242a1b6473b87170e361bcc6928c7118ea32246528cbd19a233b480b9221241234948128e771c52399c74c8ee31bda29946778d051da2297c8538d7f1b5635c426e91671d8241a451590911db644345248e4d195e272c50289ff140247a40a581c5196e326c75c81eb1cae37641438ccd193e087c11081f519d232cc5388cdb199247142188ce319be3a0c4c18493085a20141fc8e172455405e76188c7111e21fc44b9183202e385c5318dd907321a0c7fa86850d0239341d48e57193632bc76d91c10992327c8f481c5196e07ac6598287199a087c11081f503f233246748a7119b6339466f91c508623a0c249842d229a0fe469f51af9e4a00d478b8f231e2a00cc01b912f214a3c9c82c8f1920a246bc3d391e8a35f296452f922522da41bc53091af244a45b4532906f14c22b8c2f78911123617f48de90a914c6489c321833b1fae413c8f786ab21221b6438b871b22ce4684539906711b2231c3e987cf0632412c23d911f0d0a13248f481c503d20a1c91151afa2be1aac36c87170e3646bc5328a5920de489452f91a322ba3f5c90a921914be286c50c909114e641a45158a49221a262450291e9029607148e2828723a607aa90cc8c723063fcc8f4829124321c228d7d04f1fbe168c2d0915d14c60b448f4814b038a0c64143825d08f609c453884c3235d48ae69f914ca45317bc2fe8642a4371bbc37e86d8a35f087c0f552198c4618ac30b521590da4852911c27114e1456678a8f23225e42948f6921714c2297c1e083bf22b2267c01a8f170066296401b92250d56400a8acc0351e2e3c8c78a8033006e44bc52f90a51e323c9c82c9051133e299452c922522ea245453191bd0676246c48891590b621aac36c87170e36459c46188dd14e61e948ca86ef2341456652c922522ea245453191bd0676299448d891114c2413c8ac86ab0db21c5c38d9167091e0c6416889b5244545668278a59244a45b48ba891514c646f419d8a651236244435586d90e2e1c6c8ce85b322b2486431691aea43329948b38a61234229cc46c88c705a21f3c18c904b091a3fcc38451a991b229ca8d7c62521ed4566311862b21ed451e90b8a611e2e00cc52c8035244a3c5401b8a5f1e4e416478c90510d4e451c8ac91ed07820efc8d7899f200546be52f899f0f3e29642e89227209e2994353922514be1b6438b871b235e479c8af91a30ca646a490c9166a353231c44991e0a28f485c5308f170066296401a92251e2a00dc52f8f2720b23c6482883c307820efc5328a5b22ea451c2e889111236225c87b86510c9a267c8d452279fbe3f9c3225219a0d228bc52489cb0ee946be91286a70db21c5c5718911123646f4531833b235145661e08a5aa4433a8c8328ea4a3531e7c53286a714c2400c36c904f0e36459c8d4848f06320b4446388d9136a29ca911d22314e546a65329167235229cc46c88c70f9e47828d4ca35149d485e78b803314b200d4912912f1e4600dc78c8f15242e297c52c9059214a46a452f8a59133e1a9c80186d90e2e1c6c52f856d23da1e7c2e8921f209e29943e8922113764564488891b237a459c5398897244546a64cf856d23521c548d791e9136e0a4414b870aa35346a44db91ed14ca297c2b69218a42f00cc52c8f17242e489c3cb921d22dd489e78a8f23225e429401a8a5f0066296401b905914ca489c1498291052e47942d889b7133e47b42b6921b2431489e78b921723d148963c18797243a45ba8d4d1ed1fbe46a407d91e8a447236446352218ada47b43cf85d12432487e7ef8fe70c954876559825ca4371c548d7870aa433413c88387d10ff62172852ca5b0526041a90bc03514be00cc52c803720b2) (ReplayFast.packedGroup 6 0x3cdc79d81eaa4bb260c579898aa4b7129c53352598f3e18fa92bc945128e412a92ac7fb14bd494e50584bd14cd494652d86432416493e327904ea49b0f041cd524b838e072482452498c362962923ca9303dd491610d814303e1490e0ec818b0a020a4c12d52418986087c0f6523f839201ea91ec80f102a412a91dc46d07ca105291cc435086e413291bca6106320c7454591ed14b547ee4378879209d42a653187cb120622145039234a463298c4548afb1155482e52d86431fc218fa808c25d04ca2ad43ba5235914a298a8adca65118e456c45e513b8436084a8d9c20b04223d348fcc21d209946e604780e0a07b198c53951b791ca23a482751a58e4a29ca8cdc9971006260a8a8c1eb151a07ba8f5c9a114bd46b60a291629f2710dc0a2841aa14f016c2b88a60a45b19ac3368a72a3a7166c30a51598e5e1cb45394f199e32456427e8a66a10f20048254f19a2b2297c7938f191e2a421c8a5913e9f1b174c47e51c19d723aec8e08a0f14c5476e65787470ea627b2843ca5f133e421a85ac71115ba1c3a843d15909fa3c94641803518ba3c5c6278f2317f642f483c8bbf1e2a2d8483990832102421c85a907b179600cc5e88bdf14b241b45c98ba921762f1c5ed8bf51812431461890751f7e316c636803716a642bc5b2907721622e445d290b917862f5c5f98c05218630bc86690d518b231a46408c9523b62e745d090b717822f545f78c01218230ac86590d318ae319463f8c91195a45647c68a5f1e4e3c6482891d323da48b43c6878f0f2a32bc8a58cbf14c214043558a3b24660e341bd838707820ee470b8a6517ce399c5f58bff217e309c86490d118aa318463d8c8d195232ec66b90a70e2a46bc36d904b23063ff42e685b31f2646b43d386450ca647ac38889b9135e0c648b39150a14f297490492211bda29946e08e2722b228ec7698a5f006a1aac9198e83006629643c1914b1b2e1e5476e87971a061e3c657878d1a4a33bc71a8ead1dc6429c6bf8f271b563c946418f0d1ac600dc82c8f191ae23c5c828921322de07148ec8c71052e326463a8d171946322465b8c9f19a632cc6768ccf19fe33a46898cfb1a4234446978d1f212a34b486e8d5323362994355878d234a17d430185b30c8642444c489af0dde46dc36d519ba33616c42d98cc5209e412c8488cc923464094726898919ca355c73b89b9136a26bc67b8d611d3234346b78d1d1afa34ac6c890db1b4e353c6de8d5f1ba635b46bd8d8d1b4636e46e78deb1bfe40f48b3865322ce22dc4368940a07b40f443f88b114c637647029215237237947098a731bf6388c7078e311c3e38f47178e491c7639547238e531cca39c473f8e8b1d2e3a847558eb51d7e3b1c8dd8ed71dc23ba486f8ee71dbe3b548fc8ec51d7a3ac47548e9f1d2a3a1c73d8e6d1cbe395c34187c713f225728cdc03314b200d43c18f1722de0a5c68b878f038a32649098c711bda29948ac8a3b1da6297c35592331d06452c6cb8a610f2a3b74657878d1a4a33bc3cb8e35214e31746bf8f271b563c946418f0d1ac600dc82c8c4f1e3235c478a90511f26466c7268989137226bc8d98e9906321b6c168814b1aae457460f90f91846431c8678c5318be31cc6438c9d1962332c672903b22761a0c82591830b9a22f491a8644a27748849048e0314c646e46ec91d91c4e340c72b91c7099207bc1b582212276336c6a09010a45b00d401b922d14ba3c94641803518ba3c5c6278f2317f642f483c8bbf1e2a2d8483990832102421c85a907b179600cc5e88bdf14b241b45c98ba921762f1c5ed8bf51812431461890751f7e316c636803716a642bc5b2907721622e445d290b917862f5c5f98c05218630bc86690d518b231a46408c9523b62e745d090b717822f545f78c01218230ac86590d318ae319463f8c91195a414478c8f2714be45648e9920b23da452c5308a650a021aac51d86d90dda1bc437983c1232a48c44c4520b98e231e46468ca9198247b48a58d9714c23e346d590591e1a35c428086ab14761b641c6837b070e13bc1e08e171c4e370476d8a6517ce399c5f58bff217e309c86490d118aa318463a8c89194a32f466b91d924161e9c3758989212216cc8d690a923f5482e904922114b2297c355923323c233bc6f68a650db21c5c692871b1da63a0c8b68d051c6a3ab477190a718ba35fc6b18d17236e45d48af8fdb23f6381464d85b10b66327c662904f2096424465c8cd12346409434086830d0a39344c48ccd19da355c73b8caf1cae307c4dc8ce919fe32cc9058c231d3233ec6898cc9218e34446908ce5219e347c6978cf718a634b484a8d0d18be437468e8c731aa634ac6438d6121b632746b78d4f196235f46af8cc71b2235b46708da71af633cc6de8d8d1a12374c6d18d1b1b7234a46e790d91bd6352c6ff8d5d1c2635ac7118d791c62362471e8d9f1c9236d472a8dcb1cc6379c7388dfb1cfe383c7458e1f1d2e38bc7508e3b1d56391c75a8e531d7e397c7638e6d237639ec76b8e871dc23a547748e9f21be3aa47738eb11dbe3af49028ed4a07b29944fa88c7207a234c53952358ca6459a81dc8e111b6413a8cdca6520a23bf484885cd112a1914899864d13b6466a916c6ab200546de355923314ca244448d91b722ce16c42d9904f245a412c848881d103e3fd44f5898913e6)))) (q (q (ReplayFast.packedGroup 6 0x55409c53dd84da05240f752e787564b9a9edc3ab14c6281c97353d9a0a6165c2c853d7a0d228ac52453d5a0a6020c03d5143933e450a9e9d2811312123c53053d1a0aa0f8409f8138a50f1c6494353cfa0a6028403d527ba0a6173493d52478436050c9239244a79b07641498501031609929e5d05124f9451e82a9146a793414c91f51ad886e46b29e3c92512620e7a8d0d05502fe055c09c506ba0d646828e9ca590baa474a8b8d17114c14f1650e911d14b947968f28a5aa2df1e0c8b753c384de44429e0c47b20ca10ec1918492a77f121c83583bf09e614629deca5b1e523c7c08353bb94b2185c57190f6a77309745538260a76f417421b8151035605140b553b594ce12a456284a4a42348449155227a44e296a8edd1db14cd407680e8a64a37f46fc53053b3a0b603129d8c4a914cd4ebe2508a66a75b41843d753ab86c6298a9d4d0570f754e9e83289c4a74b419c51453a3a0be1fd29d0c85114c14e7e834850ea73b039452c539b8c2a29629ccc61314b14e5e30b8a58a72b416c2e553939156298a9c8c8c514c94e3e45f8a64a71b231c532538b914e298a9c4d13714aa02929c3d05705754e164548a62a70741642c35381a0c625029bfc83b14bd4df641c8a5ea6f7216c530537990b229829bbc85314c14dd642a8a60a6e7415409c537186c2298a9b7c36514c54db61b38a62a6d70dac5315369a0c60f629b3d05300f54d960748a58a6c7038452c536181c629629afc0e714b14d768288030a6b7417c1725359a0ba05aa9abd06509254d5682c8070a15741c48555353a0aa19e29a8c20f14b94d3e1068a5ca69b418415a534b842629729a4c31514c14d1e4188a5ea68b20cc52f5343a0d229229a0c83714bd4cfe18e8a60a67b0c4c530533b9186299299cc8bd14c94cde4f78a66a66b27cc5335333a0d6293a998c9eb14cd4cbe4fa8a66a65b27c4533532b93da299a994c0ff14b54c9e07e8a5aa64b128c53353238c8a296a990d0530b214c7e3248a5aa63b18fc52d531b8c8e296a98cc64114b54c5e3218a5aa62b41ac28c53138876110453853118d56267c36d530f8e36268c36d50818aba297a861d0c3210230146038bfd17f642349879081180a42345fd8bfd180e19545f48bed17ae2efc954530f94b2044c5f38bed17ae2efc9545081a1024c3c9889081177e4aa45ec8bc1216e4a4c83690b120ee4a948578b51150e2d4a988d08117a62f5c5df92a8a61f2f445eb8bbf25514c360e2930b8526099281dce0320763812984c2e905e24122983c3af12060e6a8f3ca590ab2479a982cc830e3a3212981ca6112561fe442c530187ce412297fd06b09ea14628aacf2d1e42455297ec10314b54bee82887fd0ad6152297cc8e311ce29ca97bc98916022602952d2a516c947068e08ebea5eb470475e5081a1022fca836d06d17214a4e9498ba0a5e7298c3e5891711494bc641a8a5ea5df073c94652ed9d32123c74d52eb83da2a840f852e9891611ec53852e794c60ebc52f92e58f9622b2946d05306724a32971ce0311a23812970c0a114ca24a452d52dfa1ca0eac1cf52dd8f3e158438952dba0be413296ccd17255e345296bcce9198a333296acdab10ce36b2969ca6712de25cc4f652d181c22962967ca1d059a10ba966c15b08594b2e52e8213252e10b479d9238a593266494052c789fa0992962ca0313fa29ca961c59d0b3e16645318a5907560382960c8cd119229ca95fc87f110644068808a66a57b27c495dc87f14c54ae652e821904254ade1d283b907414ad6244817308cd4ace404855110654ac635886b720954abe14b8a5ca55b09d412e52ab83c2077c824507382f60972845c14b22a142f61b988d114c542ee18c8a60a0f71b14363904aa0f341442a450758d821aec8254fbf8866458a83fcdab065e36b2953d2a720fe3efc83a90c5186241e483d8bbf21762f1c85e908d17b541ee85e908d20f62f7c5fa908b181d41fe8428c5aa54f31bc63692a720fe3172953d0c5185a433486a9083a10a3162862d0c5210642045fa92a720f62f82841cc0b21022fc45f38be918122ff454d8bfaa1034a9c5ee8bbf255342e45e152a7a17242ec5e450b9a1724a9c954908121064a9483952a9a0da2e4a953d29317454a969528a5b16c615bc5b052a596c2429c5b152a39a46418469252a19ac6417c6b2529f9ae2297c94f8d7105de35ca94fca610ffe35ca94ed29d14b638cc1e38e34a53b38cc8f68e34a1673a3c8f58e90a383470475d84b91d7147068e08a66a5373b6c8348edca1133b8c8358ee4a0f742ec5e6907b252642245d550bba1764a6c83690b2a5374a4c5d3506d971a41b452c8091171d4a6653292991aae0b446aa529994c235543ec8d56a52f082c52e529599b208ec66d5293973a44dc5cf529197f62ff4947c6690cca413a946c08700f54a2e68182731a094a2652f85591216463a943c5530dbd4a16489890f14e54a0e515899d13054a064c48b03130549fe4a18999130d49f62e7854d0a9149ee445859b0b2149e634989390fb949de2e685cf209549d63fd8997130d49ce4338a5ea4e339d421f8e76a4df1c34932926d9faa413a935ca6324ce2c1c455526994b63f947f78640a4cf228c53152658e123ffc386513b94ba054c89d526394ce27ac58389f2a4c3085452e525fa0a6497c03f807aa4bf) (q (ReplayFast.packedGroup 6 0x52be23c8466a95b296448a855914b2169c3c7939aa95709ac1438260a93f1e0ca4f54a994b60a4c99354a794c6285497954a5a096524c83c54a3929a424483d9078a9431df4a4fc6a70ee9527624284812741526e39d948b29124662a4cc12d025629c2a4bc1d703aa514aa4ac54f20f1524e35e86b9209552460bb9048a91f0a44132548da7424dd480d926ea9171acc357904aa913154483c548787c20f7c824548592a20fdc5335483a55e44dc98e54818d7e26dc4c0547f94c6167450a947ea28f1abc8a3547f94c61f2c887547d94b2168c3269102a8f71f049d454798efa1ad43ba5477899612d4996547583b24f7aa39c5ad27b141be8378a58a8e31ad44cc898ca6030f9498051b994b209fc8dc546f851a0a7c538546d807205c49ae516ba2d6299aa35c1dd14b951a653384b703aa4c92a33c2c1270d51960aa9372a8c706ac0d7904ca8c3023c9d5545f8d6a267c940545d896a12b2a2dc29104ea05bc13253c981064f22964c6b5259151665338a0712864caaa2bc5df264151561d9891714c5514e17982f52091514656c8a592102512c4819363011e298aa27c9491296412aa26c9490faa4ea2a25c90d14bd51263e68a5ea21f298c4819234a0d324248348791221d4a8e52c9365151e4d8286dd0d3281233949f5909519ee436c950940d19a24a8c6c593e32826339c8658db7242a483c67d8dcb1bc643748648d8d1b4636e46e78de5283237f4a0f8e0f2842387ca1290b1285a394c8dd8e5f219a39b486f8e7b240a4a749fd5447a09a48e40a7842aa88b022c9ce54439cb239aa836ce4f1c5641b2a20ce071c3150fe9f88df8a87b37746fc543b9bba37ca90acdb11b8d4f8e6c28d9aa19736146d052a3a546432a950d2a325414fae66f8cf2a1af337c67c502da05a3322869ccb3199143666598ccea17f42fc64f5085a10a31ea9f6cc6118f54fce8428c74a7ef318463a53f5a7ea4fdc70453f5a7e24fd46fa53f1a7e24fcc6ef53f1a7de4fc46e453efa53e4fbc6d9529fa53e4fb46ce529fa53e436486990d71a8d4a7e94f8d86a1b34fa486c93eb1a154fa69f393e919e94f9e9f293e719c14f9681693e5199540b681693e31969467638b8719233940b685f902d194142fe86390bf1915431e84290c718ed4216867908518c5418e4889063242950e68f683cca86f414c04281db00f544ce44a859920a61cdc2d99132a42f41544a58739242d50d63c89069122626a45098a48a8671ea434a543185520112a17c3d1066547061e88134a5370f4402150b38a1204ca954c507047d42e685c92a917ad431686290b8a52743145f692932166300a867d0c5219e4a6c5f75221a44247029fcd3f923814ff691093fca85b4fe49fe542b9ce63a02a14ce711d01509e7398e7ea84b39c473f54239caa3992a10ce551cc5507e7119076a83b380470a541b9bfe3852a0cce011c25505e6ff8e12a82b374c6f554139b4e36f2a08cda91b79503e6d48dbea81b43046c8509599fe4252a05cd012129502666a8ceaa80f335c6765405995632fa953d2a7192d500e9538c94a1732fb486750c5a18a42e45e250c597822f6286fced321bd430e76890dea19b3b4c76b50d59da23b5aa00d40118fd420ea008c7ca54f50049538c80a1a343446325401a802420c86a90cd218643146175401a1a231aa9ffd0d118cd437e76a90dea3773b1c8dd51c19d6e47029feceb523814bd675992f4a7f73ac497a52219d1a48829fcce8b24414a9674492a4a53b3a1c95250af9d0a42ba83bce3120ed42c671790b0a41338b4904929d1c7148269048e44a7ef37c49facddb27e737149f8cdaf27df36649f6d29f1b0543066a890c0a193353486450cb9a96432a94ccd4921954a866a290d2a53f435c94f92a11a864a646ac52a1a542359a94fd29f1ae942566899094a1bb344486e50db9a1e436a96ccd0d21b54a8e68490d8a1af4fac86b92a31a0e4b6468c52a3a546349a9f5ccf127d333749f3ccc727cb32c49f1cc9d205b321c85fcc73218f421462f50cf98024a4a842d0b3210a433c8638c2317fe42fa842d08518a542ce5f5929b97822f5285bcb53216d42265a890b6a1bf437c844929b1dc142268448ee8a1bf437c859929b1dbd42ce8448ee6a443488475090b31d2d48869108eaaa54b4a9474f90b31d294a969108ea8a15f42bc74e90b31d2542be9108ea6a0ef41dc94e8e3ca0ef482472450b1a1624a7471d50b1a412391a836d06d253a38da836d2091c854306860906d25323582836d2a11add430694f8d7ca193432486092991abd43069508d6ca1934a7c6bd50cba196432494c8d5ca1934a846b550cba53e35e2869d0d321964a646ad50cba54235a2869d29f1aed425684a90d325b23482869d2a31a5d437686e90d325b2347a869d2a31a59436e86d90d325b23472869d2a31a55436686c90d325b2346a869d2a31a51434686890d3218630a486550d1a10a315a949d29321a243248608c24a527421462a50b7a16e4a4c83690b120ee42bc95251eda3da296c1e58a6112622992929ca0913f2494c4ff8a0703d229cc5318095011e296487b902d0c294f865308a5f220e413c41c901921d149f6958923d209615a493e51a5919a23248d290f8a57b12dc26684c9257944e6402880b0ff644e41cb51b3a366297291fd053014248fa9efd0550302) (ReplayFast.packedGroup 6 0x4a4e262939ea11b37dc70550c5a18a42349495353881a10b2aacd0810ab24d8a8eccd891b3d3c8e9ce8f2326c5554664181b3190955a6a7e86d8a9b3298443294d8a9d72974a75953514be51541d58a63075a0e9ca8295692aa2297ca8283ab14c655a450684cd074e0eb452e94eb2a6a09bc1308295295653b44cf829314b61aac12e8a6523b213740fc820709a655649ee908b25d20e5c21591ed0e2a0b4499c86db2a8a16cc2a8909120961a3c9a951d99cce0e9c1d68a5d29d654d4a8283ab14c655a4506826f04c20a54a558a0729da471c8ec8caf1936549c9dc8c71210654c46488ca719764a9ca02829317ce296c355825d099a44b49458e5714ca4b8c976952b14be54b46eb8d7f177e392c70b8dc319de5534ab28ead20e205640fa8205198a4bacaac93dd21164f5406d80d901920e5c62e8bd321122fec8f6871521a24fcc85f909d0e221c4c63c8c8f1b2e123c2b38ca3085e32dc16682d105f2333482495451b56063474190db139a271c9a99562aaa309bc130829314b64ee4355829504ba52aca769551091e0a4c52d8a0d099a09bc5328a5f2a1e13740fc820703de10acaae82d12171543e52f899f0526296c5329565085e41c40ac8205059a0b449ea950f209243e40c6914d138e27244c1555194be281c266899f04de1aac12e8a652aa2472c1758459072e106c20e91ed2aba512487c937f229a4cec80d956aa34b46949c08a72a17343e48a6556b8b62413aab1d3390b66412aab4c26f2ad232bc64d95270756297ca2a8a5d29d654d4ab18c7121064a9ca02912d04c20a4c5f3829504ba340ca828a650d56298c9718ded29564bb4a95952d1bae35fc1d683a7177e392c70b8dc319de4764ab394ed2a9a3ab4a8f8cc52ad65594a0489b7091e4b4c838815902a607d410290951b2e10bc9678e8325d64f54a0682cb01b60364044809120925464a878bd32112413497990fb02f242e49f9907f1cae54c462e93ff27da323ca098c911946483c6538cb7282e32eca0f8cd328424b5ca778cfb1cbe437472990c92162363470f8da31c1e36e46fd8dcf1bc9549e610814b183d55a652e94eb2a6a098414a825d2a0a29941d58a5f28aa558c35594ab14c60eb41d39569135e26d4ab394ed091e5594217907102b2081416682d12a8a543ca93956d2a2a4f54ab7556994ca2974a75953504c20a4c52d82952ac61aaca5583ad074e5414ab395692a0a2974ab394eb2a6a098414a8a5f2ac61aaca5583ad074e549ca76956520e21c54388556fa0a24122a87d50f29c155b653190530b3a41249c28179133e42643c88789258154568489514aad709841498a5b052a558c35594ab075a0e9cab3956b2ace098414a86ab295653b4ab290710e2a1c42ab5d56914be51541d583ad074e43ec04892eb29da07d4ab255698ac21c24a7690712ac945368a68a64aacf137426c951eaacb10a455d842caac709bc9dc54eb94ba0eac5318a5f2a0a2984a75826f038a4ee413082930d5626dc52d95512ac553ae52f8a5d07565154a9a826f14ca29849dc826105261aac4db8a5b125e15b49ba948d24ca21942d894eb21f5558e530856d14ca24bca469561919e16c499d555f9cb639a2aaec14b0292155c38c9310aab7274c4e78982aab34bac0f780831e965502aabd4f70db5555686a90c29f8f3f1c384555393ba27644c05551938e27244cf898caa9f05240f4554d896e12b2aa5c86529c155164a69544a36f380c8db8e04aa9326cc8355547933e260a7f5d10d1fd648d2aa2c7bf2751550e13d8275133e4262aa0c2ed05ce4122a9fc1d903b64122a9ec1cd039e4122a9dca6126ea2bf487455398ac64dd2a9bca5f0aae26aca6d5535838a2972906c99f241954ce6ec8de0aa63320c3918c84a9df399c8e394251cda39eca77552f9a7e0b146a0552d9c4e5154714552b9a7e51246a054ed886653b27f2d38d1fca4ce2a94c4332a45549e1d59455234d54963e5895caa4709e41358a70aa4319ec9a9551fa65a2c3c99b4fc79f8e1c42a8ecadb26f9546e2b68a5aa24344842d39362aa332ff45fd812302524132a8bd3532095544ea898a5aaa2b412c33e9352aa270a6499355119bf6383aa87cfd51f921c4aa86c07d26cd542e7078e1eaa130f0452d5507830a096aa36c05728d93f0e7e58fc326315416a828a67096e4c928c4c293231154160e88a66aa072984883904f0fa24deaa80c3ab073153fe3e393409f9b1b5c7e686dca9fb264c4ce8a72a9f74ac44c154d9a9b22982a7cd31129ef2bac36c54f59cbe39b473d54f387820e5aa78d0bd209953bea16929d23764fec86a9205218553b62188a70a9d73f9c98c54e9853629c2a73c29314b553961ce8abd0731538e35286a92095537e65b8ccca9b3536457e94dea9c3297c2ab94dca9bf29842b289b721d153764cf94dba5e22be49a054d994c215944db9374a9af40ac9c854d58d5a1b6aa69c5a5115d53462a8904aa99f10c423e842ca99b299487c904f0fa24e32a65c599264153261d5839ca98f096c5528260a98b155c9788fd50db1530e2a59078a9834c7c5739316a97f297c4cb87cb268a3f3c9bf51a794c643ec87c85a5234d52f687c904f0f8a4e4aa5dca5b0c9a16c499154b994ce0744a5bc4bb26494ad623692b4a96b298c3e58a15246952ce52f8559134e4d12a58c5b32641))) (q (ReplayFast.packedGroup 6 0x333467155e58ab25792b52c4c9011e07cab1fca5917a658faa7ad29d2c5a53d2ac9ca0d2b2541ae3d2906aa3f3086c8fc56a3866e12ec2564f6d884a3db421656a1935e26d4960569f94ce13640e593b4ad3b2234448904aa627043c088931321e55576235955ca483071492051f1a3e2296ab4dd35d20915a662b596978d525a562a69078ad27111453852fb8d524beab48ca59121615649cb568f8d524f2ab04ccd92c12336ab46c1c1038629c2b45d62d1cbd42a604790a8ad13037c06d81e8ad0f56bcb42c1592ac95a0e2d1904ead03120c216567f8bd617a4825567b94c60b0cb3d510f811e41bc887567da26e4ce2b3dca6326d62a3c9b751df80b2477ab3cc04f242159de3bf85a7273541be048906eaceb56bc82c904cace7013c8265671828207a2b37d44d09022982b36ca0913ed59ae52e934b152a4d42b34c27f03d1599e1958a70accb2014ac35663933e2632b30c28303d1597e840916cacbb1f5c217565b821e4d32b2cc6a70db944a652c85592251595e84b8f39264d595652d92fd2422027c0279238aca70eac19d94e4aca31784a58564f94ce1374532888f265959369b18f3f26c153f63ce94fca95f11a4a57524f8c9a493a7a8c1e91ea207b2b25c56d262d5926087811114e1591e0a79372ac8b1a344cc86d6a9431e7ca5051fd94ce12d48fe56439e8a3cfc0f356418fb20b44530563fa18a433cad58be6ac7b12dca77563ba1ca5402b1cc5e30d6658de2b49488ac6b13f4a2c563389764eaaa3dd44f28f541b6488891b14e5507e5318a0d2b294fe653089b110c654eaac8ca632b224e2a976d2ed27f154b6a96941eaa5f54bca96906ca15f4bb48575209aa5a48229ffd08927fd4a86a9592a0a53354ac94c53e7a11242dc9f38cf8a19354ac864540daa565032841d0892105434684490d0a10b42dc8449084a8034224a0053f1a16e54ac84493f11be54a7e844952b216e4a7a816d089216e40b29f2d089216e4f929f7d0b7211254ac9f78dc6a7e742dc84493f2a7d3422485b93e8ac6342dc84493e719e542fe84490b7217d431e84490b7218d433e84490b7219d431684490b721895016a019404a87f4224a9590b7287d50b6976942ca4434bb491053fda5da4ff2952d2ed25494a76976929ca84754bca115421aa5e5082858d52d216141dea968e2520ed58bea978e50ac5b54bc729562b8baa1764825562992364d0aa24d449058a298ab13c4db08fe0f1415084f3262958962ea85d92121588e0ac9372ac430a4c9e1561f88b247ac8e5561d8efe580ab0dd04d24720b0c20b561982fe060c824561782b64d2ab0ac5cf0d8241e2b09ca63209657f43df9234ac23173c3609494ac1f062c0c69048ac1b44b4673560b931e2654539525194b63edc2b09250abef4a1c2a987192bed58263ae8759209d581e2328e82ac0b015482456038f3e1afc3ba5601a6be2a149ce55ffa7162be49c255fd9112222c82555fb9ee24132afcc6df2bef2bb436c5593920e564aafac2d1271957ce2828a39277157c6531808f09924dc2af7c26f277157b60ba92aca90328e4a4055eb94c60eac8eb55e997fa19545fd55e78f3e1c4aaf2c78f0dad578e1498260abc342dc84490c7260a48a2aefc943146e4cbaaeec92511f9576e04780912469576652c9361151a4d7aab0d56114c9575e044821d03e14f5626493d4abab367cae9cd7f1b1157466db8d7f27c5572e8dd93fb240a572a953c7f70ffa412aa7dc99f29f5572613784fd2771573e8f689252405500e84494032b9e31c4aa895c9254d573e84192a6aaa3554462e552f9c9652147265089983e052c61052eda5da29844db8e9aa16f42dc8409088aa5754aca978a62aa5b38a471395cd2a5a297aae6d57114b1572e76c90deab934344a0054bda97a298aae3c1792b4557160bd95c38902119aae0c5e52b7f159ca4455bda20e47ec89f55bb94b209d401c9362ab73120421255b786ae0d349b155b5a036409c9c855b380963c649ae55b19b2e367aad7c96712ca413aad6c185030e260aad5cbfd02262feaad4c5e10bca412aad3c7192b4b1aaca7c55a380aa566aad0d02320324e32acfd3872aea0b3c530959d936e4e82acdc03926b9566634086d6a6474c8c7e2931ca9af407ca6b55978ca2194c539559594c65124ac9c5a724695646571910cab1f296c827856324a1563653089b70ada41d4a46558b9e3201249ae55898906119a7c5c417082a3e2ca765587933e461aac2c1852b070a648f45581934e1a348b6557f8ab2267c9589002a7af266c9eb557d858255d2abdca61136e15b49d05579a5e240849a255778d5655aaa8ad04b20ea1a3ca8a5575859a4e1aab9d02720364862ab8c91d14bd3f3e7e98fcf273155be25784aca9ff297c88394ff209d4276838909caa3b54749bf556d864a4132a77c4d909594e060509436aad71c54343909915b61b7aa86c09d2a1942e60fb81ecaabb11a453855078522541aa87c3bb2a45558e7f18fed2631552650d9548a1b71c5482754fd8e2e1c32a9ad137252d53ae13794eaaa0b471c73d54eba9d65394530839d07325414a9a93b904ba098423286ab136e472c52e829329f94f56047954e9fbf3f9c7ef9318a9fb29844db8a5b0ada47b4a46926926ea29942d8933b2632286450d90310cae53f2945ce691cf1549ea7684bf2279) (q (ReplayFast.packedGroup 6 0x500496c52a1a8024a8286ed40121b9502ea00940aa12b500484a529fa8024a7a9f7d40127dd60165318a0d2469600e57a932eb00327e4acb56bf8ba65afabffc5d3121623f2bfed049027e5feea43923922c55fe652d811325f95fde148825aafeb014c9ae57f394b200ec95156b5936e5ad2bf8c20103f64baabf7c26d291d5fb652c89150ab24e6a88cca67110a4462a89ca5b00b2544abf5c14904da54f404381e8afd3223c998576f9f623eb42b6976eafcf051c21b841aafcb4b8c6f757e3899207a2bf0c4cd141207a2befc56d0f3e4992b6ad12d19c559d622496749f9b3f34b6a86dcafbb36ac6d6907f2ad95f6e36f8adb0db95f667db8fbb29795336ab094ccafaf1de43c28a72afab159438c870cad075a0c53157d3947a5f4639994a0aceb111cb3a4f4f9e9e10babe7c21b03dd5f36be69398a63b16cc98e57cdae820982b41d68321f55d7e53188cb2ebd5f2e38a86daadb7027cb6d57c9843e086453857c79e0e3c0487e57c5813e5ba2be1ca5d0436054cb3553d389024f4abe0ca61267e2a2c85d57bf8e6a1cdc82557bd9cb64a2abddcdab23f636b2bdcca61091a016499e57b78bb64242a73d4e7298d5ed6ba1845513115ece246911caf63299cbb09330a8fb2964bad8ad728f95ebe52d83c100aa4d740669096a8033414ba08d02a847508ca0097ad18f15006a008c90af5b320c6428aad18e15eae2ec9494af53513ca8b57a7866e5402bd2c26d02f64c32bd1cfd1209d5e8632c865b209d5e7e28092029eb707a47ad81eaaf3b219c1928a60af37023c13f979983d25e5e55781e6af2b4abc13281c514b95e4e1d183ad074e29c2bc8c2c9270d447626c911caf1f299c87094b6ab4705f4ad15017a02e299abc6c5df0bc6412abc5ca6100b20f0499e5789836206b45385787928646644fb57858b364c82bc1ca6526722c149c7578191ee5acc1cc577fa3da0e5abbed04d23f20234b73d6dd1e925b9c9d9577b8a02061413257799cf637ec7368e0f2e4a5a2abbbc27524395dd695782932a361c3290ed21d04bd5dce1e0954124055dc6136953d04b95dbe83a8708a91f0714a47576d8ba21dd2bb5c9b7230d5da6137825ca36b23548da57678e2a1a2436e5765925247b41cd50a78ade429c52d5641ac822992bb1c08f03d15d8644b8a64aebf1f24ac853cb9f564f2abaec26f04b95d6ebad8a58ae173f9cb85575b8b461934924575983de2a4c0f853cba5624f2ababc0832c1d501ea038cc519a15d56481888511f93f9e9cb8fe727355d4e137975183a20992ba7c1dd2bc55d3627f8a66ae971334503969eae93177c2f19090a53305048d0562d9b5636b443b8a5eab33566c828935d20964204acc5077a0ee58b2a10d07728414b6696c9298a107420c6485423a802324ab16d62d28454306b168e60a41348247038e1ca1934324a9590c11b255d1e8648d8eac5f43246c65209a41258ba858ce2121615d1626e8a5cae87123c4de8a60ae830a0c3cb8a58acdf403cb3756cd9f5e5b32b55c401080a5aaaa3dcfaf28f558762e8961cae7f14041378185291d594643d859d2ca155f617383352af9518653184c928c141ae4da906aac6b1414b1a564f89b2593ab0bca5d09ba585aae0c6a92b81577eaef8a66a4a33ed4928573d87be55f2aa2c8032a895136449944ca8af1cc42ce9456a5674acc52f52cd89b24b32b49ca5907564422b93c2e92e4d58464049610addb014cb76568f8ace5a3a97dc55125f549c673a8e7724e25a4aaffd5ff14c555264969548a9b7536c52f53eda7fe4fb2a22d44514b1547ea8f8a66ae77296c04f92fcae075c0c52e57399032205c8255737933e55e2b9ac7cb132e4d12b99ca0d26595cc61f783f120915cbe399932aae5b281c533572b8f96285445757298f96297ab93c3ef2ae95c9670f90b0ae471374997572194ce253c88d571f8ada1c22b8ec1832e37015c9ae571984e2099c5385717a1224cc2b8aca5f133e5c4e2ac9344ae23250c503932eae1f521cabe9048ae1b156452f570baaf2413ab84c87f14cd58462b39610ac2b159cb0a558d94c25634abd5707aa3e299ab82d0512a7d56363ea958cae070a4c876570194264d0ab7fd2af298d54863479520adfb105c20e814b23d61b5ab7dc1dd29dd5be613781ecadef0fa41f59048adeb0f041d154b38f9652cab79ca5b25fa2a24915552daa5a5082b78cd811b115bbe4028a5eaddb05c4acd56ebad9649cc53856d3ada629949718a62add3296c97e8a8b20f95b9e79b8f3b03d95b9670596e3ac5e386c90456e1822e195452d56df94b601649004f499e863d240f656dd9e7e3d140f656db9e223c2452e829323655b6652c910315ae492286dc71921b55b5e0dc934cadab401c82756d39c060ddc70256d19e223c3c5fe8bfb2a32045c52c95e914b55b3e5089342aa1737eca8590b0a4e736ac9398dacad9b495c3e193a8ad9736b46d583292d93298496a8a5ead8f36ac55f8dacad8b0ca41968a70a4e749cc1968a60a8835104a975087900e421ab61ca6112564dd62b69374ad83296c495931cad7f24ac48388fcad7b044c3328a58ad7710dc0a99564ad7316c453256b782ea05e48245601ac022962b5ad07513015ace1778a610ffe297ab58d4ed0242049c91c56af8ab21e5c36b56ad9eea4132b55d2392d5307a47a081eead4f) (ReplayFast.packedGroup 6 0x2602c96c17527a164ae1498262b25304f4b1159279b6a6262c92ca67141a1cdc9955923a0ba5e82c8cd899199a36d46719918b24307540eb9048b23f07dc0f8591d9bc237dac8dc1d72a8164666cf8cf725b23622c8bcaaf269d63bec778e76b22b48a465c59138f3e5c7ac88c1c527b9643e91490d2ac5b36ac6d6962d10e629cac86d0af25ea4812b05d60b1311642e6c58d9eb21337dcc83cdb531323782c82c1f703e5640e6d583251b595746ae89898b14f281cc5359019bee5b92c7fca0713ed63f667b92d8b1f748a465c8cccb1f301fc9b355cba53a572ac7bca672f7e4462c7ac11d14e163ce2638a70b1e30714260821f27b95bdeb7b954ca7d34fa495058ef88a2114c82658ed84da602ac75c7150d121b6aa38ca39128651c2c74d37b2a45639ebc6904b0ad241e2c72c6b52cc5635e3e5899731ad51ce2ef9472adaf5b5c36d58e384de4c32c70c903100a23f2c6fd04b28af16cca2b58dd9afe4a7a8ddca5b14c246ec2b6892f2639636e1d6939eb1b3134425893b0b1af1a2c4ae58d5a7c64852c69c8cf2bfd53ae95794eab1a328dc88c572f94ce2834b9758cf900a2632c31ccd930c6336ac66ca6114b615b4574892f319a1734ac658cd8b624c62be8ca392fa1632e04f904caad34724ab4537382824dcac64c29304b5631e8cc9602a4fb49f482556638ff6598ac62c59b256149f6828927cb18715644cf9002a99b299449794ccb18347b44948396b17f436c38858bda49e4eeac5dc7190aa61b62c5cd4172a5962a663898a8b16f55c44838398b1534fccc5458b5a1f2168c91858b3aae2241c1cd58b1850e0992a5ac5a7296962be48a87cb268946ee8dd8a60b15b618c8265555a4424bd4aaa58ab932e1fec4c658a9a60a48a2ae8cd971b16367cae8533392664ccac53c7cb24696296baf9682b1471f0ca2658a189ba1364997558f94b61e7cac7586199b2618466d5251a49e49442b08ae7263d5ce6b9c892911f93fee35f8a610ada1e7c4978709291a3fec91e5261a26e49828ddd23d23753f167e28fd10e1952de5338337296d627e0a99358b13b25dc4bd932ab1370524c2f56bf946e2044b5f51bb94c215b4497920b2b194fd643f8a64a1132454b0950b792b61052a95c7350e6e584a9bdc4d12add623e78c988eab3f5dfcacf50e994c243a456f937aaeff2494bbf5555b0d24814aaa53fba7f64812a97ca67095e13449d85401895e12cc538585f899a281c20a5867b0ce2efcc2f94012a5e54ac85b908927ea3862af0d85f177e578290ad86724294f9e5df985f27cd5056c339414a41f619c9075085977e42129f8d867177e617ca0093f0a05b2efcc2f902ca7cb2efcc2f93e4a7e72efc9f953e9977e617c9f45631977e617cb1850bf977e617c85f50c7977e431a862cbbf218948a6c2f9228a80b617ca025403b0be500c6558cc0a87f619cc2f8bbf280250fac34d86923754816c349204b133619c6e55897b0be329ac4ad85f1945624ec338dceb123133425b932aa40f1afc4cb8a3912861fec90354b5922a52d2810d1072a753f3e7e790f9209e40849c9588f808e4d72c46c3032421622e1e08396a653027c9945889829212dc20a5887851e0454b9d557b925e55eac42c14d26e5563e52d85d1125e52ecac753efa1fa4c9294fd85f30ce2efc94f92152d8e4fbaae5d86927fa572aa2dd53f28b5620e8968cc2a90729740a98a5d043644eca419350afc3417c86d587fb0fe5f82c40c9990d6a260ac3fca07011e298ac3eca67110a5162c3dc56d24165232c3cc56d136e1c3286bd0d725b161de09d904cb0eb47ac4c1587382825f8ac38c9971286260ab56cf471e565ab2c37c557209d61b653388852e6561ae0a497e2ad8f3654b638d96b0d33b04ba28ec2b0cf3704c338dc114ca220c6e1586794c60cec6e152d799a64b5ac32d0712e8a55928efd1df14c143de4cf919ea207440c56c90f6aa131744a849202b0c708b452e5861847208d48265465827e5192c2fcc9903a6326ab06ca5d198a3344b06585d94ce12d419b9324b0b7299c27c833723f9608e5339823275d616620e8aa10831615e8fc92eaa8ab515452f58559e52413297dd2fb2331614e28284fd265d53d670794f4b0a35a2c736584f901a204c825549182fa5242c25d247309561369f592a0b09747e4826808d03e1612666c822919b5611e14994c6b08b12dc0f7584384fe575ac20c87f14c960fe2809506b07b2ff45fd865f0cba29cac1dc3c1073560e61e0839eb06f2efc52d8be92b56431a9c7ca6524322c249c7569da0965a749d45835868a0e5a9efc14127bd57f6afe8a62b0672efc52d8be72bd2431ab1fd1f924c1433e5df90cf2c7d60c665c8ccd2da960be2b6892f10b960b6b178da2b057298c48a85a724cd53d6b9294f4b053200c404904ab04f0524bcd5825a0de07a2c11cacb24b560860a381eaa19f433c86295e917d1607e531839b072e245cbb0910cab83201cae0581d830a523ac0dd06f011e4e2ac0cd1992fee2972c0bc4fd2eb960560c0818921f9604e1dc83a707353d4e82682c31ea560462ed9494b01f4b646718cf6b01b127c24d825cb017074427e825cb0135b8c72d511184da4442c01d8032661576652c95d926ca512caed536b838a098aac9d59314c53d0e9d58f4326d5601e53185a730094f460ac93d0a5b3))))) (q (q (q (ReplayFast.packedGroup 6 0x32dcb5398fcb4574fb49829930b45315648e95a1989f668629b9c18103aa055c9b95a27ac824ce2be2ca5b02165f127b3cf671ede4d22d12c151086e5592d0dc21b34354ca652d818903024ca48245a2387da688ad10c3c1072d688e27c82eb0912688cc0a9a2108cd688e52e84f9039612dca775a2194ba122420192ccb43f06048245a1d94be15644cf98292689686e0a39150b433061414c9752b42f21fc5325a1589fe28e45335a1394b6042cb9d5a1199c64372d07d3b720996836a428980b417524ccef5a09947225344a7999ab37358bccdc5a078ee21dcc4c0567794b21764b3b5a0582324132cfcd0cf33f1680e7a4904cb06f29645e99836b40327944ef8980b0572c14c1559ff9b72624acfed2d51b0167ee3e59888b3f34fb4c985061ac5a4184b755729ae524d12cfbca611b2a4b54c6a59f58ff66732cf9c3a707760e72cf8d7dd20b65eeacf7c3a729d967aecf59682b3db43e439392c0a1930b9c86459eb8f8a564286fc98b23961b04848551baa365b02c03c915300d636e26398dab0d361a486f59e9900a290c4c259e7a6762bf490c59e59486179ccba59e383965a8ac7ad8f517f9678650a98d2a7cf33149f359df8ad65eaac69c5a531a567769348fdf2bfd676e46785972bfd49467da9250b3b3382c85859d785224daaceac17b2eed674eba38da2b3a338348585953b2a65eeace7d17b237d534e46794d2b39b298488395030aca54eaa8bd4932a2d65b62d1996cb3972ff49168bfab393168c46788aeb38f3f9c82759a79b1635fccd359c584da4c2a861c4cd140e4c9286ad0d52185670e2cd9234b383296cbef958eb37f1c7c3908a72acef296448a854f2ced647ec8f9366a39f52dc56691ceb37b2b3499259bba18a4fdacdccda3336f36e4c4b59b59bda50eacd9c3410686653a880d0fd2201473e19b91cea58f4aac96359b18976023c0f6549997fa52645fd58a3901e628a95cc2872571623617e988cb35f35fccd359ada6ca4d84951906f294d66ae3ea9544b35337f470755b1ab62649acd3d0cb324e626496a8d9727c5488673c9220b1070f7425b969ea7cb32bc9f2984d310658c2c43d88729d966965729392a723233c9c851b39e22027c8d955cb9f723eccb41592982ea64a2b3ace752cea39daa15d0c11cda471c73d942b2b9550562b0870ca1930d04aba566fa09e43e49ca57af85da5ebabf5cf051dfa5faa809d013112659bac0bc1d1302d4a661f081cd2531502ea0590c8a12b4254864540da8165032866d095281961a6c3490cca1ab61a486a5893b1265052cd1d8931bcd625ec498de4a107420cc4b5423a846625a86eccfd21b9625664798949f9f3f3c531581fa406607a924d24914b164f63fc993cb18f28e4c63578794725e1ab7ed95b2df954ae57a952ab033074cc0c5515af7e5452c94c1c73251629ec538a62ad7f2214b5f58d9b1b2299aa84c5dd2a1155eeabd8a60afb33ef4bec57a58a025e92be9c5e72fa54f2e7d393caad9b3eacb66577585225dd2a3dcfab28f54a861ed817308da5622b9fc1c52e7d65662749958a96b52d45315103a2062962c08c807302154863529520af6b47acbda557d87be55f2b1cc7fd2c7155164449544a15b59048565831b06229729f5d3eb254153d66fd94f4b3430eaca53599f83ba657accec9032bb9666e83d98291309666652d964925f959e652d810d2cf1665e13a995eb32b028482454c38abe530a9e7c083279d65465fe8bfb32a25462cc9c33707565392947ca5927325f649475987b30e5dcacc8c04f0232425a90ad3e3242a378acc7c4b7264966367078ded1bf5662e1639386a6530284993523f810e48fac7cc09b31f15b3e48c96ceafdf05bcbf75631ac624a82c77d8ef1ce95b8652d96e126513cee94b8f3b2695662667190d6b10f621c52d5831998a60c2cc3c0a1251966166f68df6a5b3413c96c81eab307296c3cf91baa4a3296c7db9250a5b3417c8fc53e7a7ce4b62cc0c1dd05264b1acbfc757209d59deb3b8a58b2fb4df45809346b2f71334cad536b84da4daacbcc5d70bb6412acbbc3ab21ca5392cbac92931c165ce2d89394b2e30714c23554f896e553acb7c30706124c9a999c7a5266565b64679392a45348a486c596b85260774a6353eba05a44b49f54f8d946e20144948f8cb2d313f4cb455558ac24c62857d29d215e5552b9cc9070ba65ce2cb4c1dd308d659e2d991f0a11b423485858999b6e6262cb2ca672122655acb1d2392ac96586a4283dd32ad657eb5b930ab2bb3fc44575205a09254fcb1156299456266c3c99628a493493c93b9248a5eb2ff408c8bfab2472ff45fd99232a31488691090af30d24bd4866920521bd656e20e8a9d082d656623884b3075a0a149cf546582da5192c7acbfb023663d2bc2d7852095655e5338a392e5d655628284fd265628345335953a0ba5f72ca3d9472541654682f97a0b29f5adc12e58ad845262b2ca6c29d264d5b56b6a8a5ca5b7336466d9609045a08a496d594ba18239b2ca4cdab10d236b2ca3d90f27d565166cf9926b2872ff40968bfaa2230a4c8885941898210cc20b593f94725d0c4a186bf25ed64f649595a92ea964ee09296b0ab8f0bb4ae35939a3d66162c9bd09120ea4bdac9aca5d051a4ae2c99ccfb21b961160a49844a9075f0ca415931991a6252c97c985161a) (q (ReplayFast.packedGroup 6 0x477453398d9091229740ad8a6510fe5ccc26e93c5344a3db4b409641320647745339a2131b2299443f97492e5d640e52d8059053a43ccbe2921123aa48e4c8191ed226e41648ae90f9133e1a9c84c5a45828e10dc20b544f94ce281ca2753bba1226392d24c14b02921b6ad10da2107b6692452e599d8ff26672d02c4c122795fb62cd97eca653686cb735a2194be47745339a2114ba4ca4d02873b0e72074c52c878307b629940ad84892fda156448a899f20de4eecd2686510ca6691426e91671eda5a04a679935349e10cc9df846b08021014aae81eb077247e483f8051227e4a9c8cb5a4587b61224d2783db14ba29948ee8a6734424ca4d028a590f065fb48378489133e15640e9887f277e11b4234846b348a59048a688cb0eda62f2d22da45086a100420281eb23f25f2483f805107720c7ad02ca5931b261563cf949ea6535cfc52e58db88d613ac14098dab4430f6cd105669829259a295ac14703cd6886d108a5d3493296c1e08059053a47745338a6510fe595c90898d9349212249df815b256a0b34165932930aa06a43538147344a10dc38e9a052e8a5c4420c52b5b48a0c7c7959238b40b47ac236846908d6297cd028a590f0640562ac86d8b40b296cb3c9649247268127fbca5f122a15647fb87bf20293fde2ea8783291658ac7fb86d6a02b40549a25a2194ba1744b9f8a58a89f513c99551dda3ba29643c19a2107c6122427c86b5256a061423391eb14be156448a98c32262474c7fa9a4b30521efc3e294c52c56671a8eed1dd3432296aab6c32f2ad947768ee81853442074c1f1848909f2119cd37873334862972d37c48907c6061427c846714be11ac8f594af34de0d041a186b5068a68840e984b714ba4f7c824905130266064c0a914f2a5e2a3426b9a46b4874b3426c84012761606639c873b13ce6064c149a42b4df12dcd1081d307c6636427c9325095a27544f489e731422972d10da2134de29643c185dd030a1ad452c890707c6122427d92b508ce47acb7797a29f0b10147c29150b4df69bcd0c8a5ab4df6884d378a64a3bb69bc5325a2187c6636424484f90d6a4ad40c2846714be688427c818523ba296c02c94f330760f041a096df019e034c9ae92c6b44329642ac9a2114be296448a855923d613e41f191e72eda62f4312862928d61f1452e934714ca4afcada5a2194b2297c48a8a5b078212241f184f908ce11ac95a9373344269b419b96df073656ccbfa8f79076a4284a1883b6a58f0a6496351dda3ba0f8c27c8185295e122435a98d931d21df4a358a5d2022604c96693bf2a5163a61f1848909f20614233937304de0744c7490fd2b665aac9668a5cb1d312dc27c83e329de29728eec4f90d6a47743be85df0bc6299424483e3030a119c52f91eb31d20d14c6f880314ba077496684d93486100484893b0b1d30f8c27c9813072e0efcc748a5ca3bb4774d385a73a25e3da499e51dd896e13e4c09848907c60614233846b295e477424f8a5d277e5f24d3992cca3bb13e41f191dd14b969ce2029150b4e313e425b83e334e2072c52e5a71a9de2972d37c87b33ca297ad36d0fd344169ae995932f03a6585a875d0eb252d69a68cc932ab4cf134c9a55a65859a4f12bc7d20f282d5b3e4d296ceb2436484bc75a6385464c52d30c0832091697e1658426a0ff47e419397c8b20705ccb33d46303514a5666c8cdb252a618411883272ccd69363c29a4ca9d30a24a7454c5a98a297acd3d927334e640c83f98613099697686d86d8a06f5d0481b5a5b97fa19745fd5a598e321b6ac6cd8d91472299ad2bcffd0db5695650691a6b40b134c21656d78f364b02bebd7d70dbd5e8e52c8a5f2fda1564b4885a320061b64abc97a2b46b2334d1a54b394be2454a598a5eb1b328e4c6c58bd94b217443c19003317951be165904cb4871efcd2193a8b1b3620c52e581589120bacc0a846708d652bc25b92b527be072c8a798d909ae43f402b935d30264204be4946f2aba691c84580c72dad60267059809251562f652c8783317969261759a48a233299c3998a3d22315b9e8fc96e720995b8652d96e134094f7e0e393deb4532454d145a53922a15648c7576d8f065db2d24c6b5349169460ad9680b0ab296c14e805909120f0499490972cae61540d45a4f830a140423351fba3f243b2d26c9133499477e09081272099468e2f38929234568d646490f90aae68d2d24c5013491468e8439754ae67299c3999732b2135b8cc848e0aa06f5e5cb305a239e4647e2d24c3db14be692452c89150f061564d118a6714ca21fca24899f268a463c9a392b520061b6481b8fd521f269348d18a5b078244e48ef835123f5468e52f8a590ab229948f386510ca6493c8b391a3229969365178a012685692e52f891534395c46b888a66b4935cfc52e5a4794e25f2413e81eca77f136c14f93beb48b056c2155a43ac825eca945ce67238e4a2acd2d1a721f26692d20c409085d637e1a2945721de415487e80572b3163a60c2829103ba52bcc74977aa1df43bcc6f5a1f8312687aa8ed51d14bd68fe11b8233209968f639592c0b47711349ab51fbb2da47ea9b4c11126d168e60a89680b46f05440d45a35a2b21b62851d081214553ce17594f2b46722846eb5a3185f20c346d595b0adcf0224b735a2fa68e3f5436d5a2d94ba13640ad9296ad4f) (ReplayFast.packedGroup 6 0x6afc149923f14c244e44db9ab5224a42dc51c9a0b277542de0a582931d06140452f924304b6514c22c84612c1e46f416090b7231d4786d638a5f14ba21fc53197611126296cb0891e11e8e42e4ba08a5b038a3a0c28087fb125e15b41ed959f244a0984b0792af29924a3285cca611d065d0426481c50a02489413090b92c1e0b04b934f4790fe2974d639adf1126296c52f961123c25d844478a63038a3d1c2ac899f230613247418501112a41d48928ff902961a0ca8392b7136e0f6cbb792af04b6581c22c91bd2ed2105295bc4c914c20bac95b94e5072e46f41d483bf22ea41bc0f58f5b043e5574d615a2394b20eaca30808f04de5be41619a22a4b3298c04793ab26da3d447b896e6b59729647919328b56b5d043c18260a173021c85c928ca99344dc8ca5769a892463ab31c9b72cc5418e469892320c53d1e74185011e8e5d72d63ca5f14ba223c43f8a63112a5d847418501358e29647a39acf2ca65acc17982f514c254fcbb48a5f10fe298c4478e830a026b1c52c96532ec26b3c17a8a5d05e654fca6491ed08be116c7a39ab52c8222e4d6e843308626b2c92c99f3078a548c9855acbaa7e3a0c280975caed35dac51c9768b58f223c741850114be6b7c4cf8893112a41d452e887f14c65d84d6395e50ab26b2c82598290296585452d9abf05262984cef84c923d248fc22c84613526583aacfce830a020bcc160959eac3b28e4b0e5adf9d066b7cae28a60a4771324160923aae1f4244828970eb5bf2974d6f97a51d056b7e52e8e8314b615b44979adf35b622e48ca9193255e05ec9b55adbb5be296c497856d14be1fec4db9adb1126225483a8a5d1d0660bc42f99c102f649bc957936aa4df296c8ca85b124dd6b7e52d892f0ada297c4db9adb1126225483a8a5d1d062964cea879f2fbe6b7c43f8a6314b20eac52d892f11721f4498c97a1011e5802d6fd5c522a56b762178aa308556b6e52e8e830a025fbaceac50133a955263d09548a363267c2ac91b0b5b341ec82598292f1a5222d6bd2b1133e6b1ad6ac3a9074a53b2d69c2c332b54ede10d93b6b0d70524264979730d56ae610e9ab8b3c713e426c99e2a9e33814b6994f0a637296c927904f0b624c6a92cca5b0ace178c92c5ad1a1b61b6ad67c5012a015c363c1970d0dad6b36045923930b164ee1758a60a72f2964825982924ee153cabc924f272d5ac6b58993b023e48e2d65c78f2c896b2680c901b26816b1e34095e4b57f1404d5f5ac594b60f0402c9656b5870f6ca7691629e8f3a0c23196072a016af653183ab010a6af4b00936d1e8e57ead60c10b288957161ed850105d65712d5fc2eb3115408653089b720416af653183ab010a4eaad5dc08d03d56ae604681e6af230af4bc85ab795b24d02d5adab514c15bbe0d796eeaf57202483d97aab56b15ac4db9152b5670b0420b59e590f66792d58c1cb2f9207bad57c3c1073d51fe531947f0b3a4bccc1d5aad875660e2c40c943310158feb1f8a5cb5574124b0c805703516aa6b208847267950ae756942aaf670b2cbd955478d6a551aa0ecdfd283a54b4a12942d30d24fec94e8e7b1cda5a2cb9299851c21671ece38a64b54f265c92e4f4f9e9e1092bb1c26f09760744bb15aa59c0a380c3c4879135416a8e0e884bb1ea16a8646b88df14e56a7e26c9684b53b298424082cd2679619e9f8944130ce6a6e9718dd8a77f4efc8265a99b06263f2bb5d091133e5daad1cd04d247268e2b3ed67d20f945964929164b52f3834b71566d8e6659b2d4ac29d2f896a4e1608414b5230c84be45a8fa0de3d42d46d0a727416a2e0459600ab27298c4429592b5130214b005a87afba088cb755a858f321e84960515184fe47e4b73814322a148ee0a4923ab507297c3e591f794be265c8fb4f3fac325c6a915cf3724563d1c79f936e9e6f3cdc79e936eb503412cad49488b4ff5acc4029202b4fb169c48a88aeb4f747b4494839cb4f3245c52f5a77a472627e82691f9313d3cce7998396b1cf48f4c735a75ad6661c452f5831a19e4ffc63c9931306169c6353956ab1bf15644d386e0adeb0eacb7a56ab8e624c82a94c9991305404653384b707ba4c92a89ca5b0782544ac74cbd327d550c648a99c8ac633314b18594d94b60284ca657f5810659a2adaca5b17d256ac9f9546b94b224548e959f79afe67da8f3ca590b4664d2963c5af26415f5e35391c92fad51fe531888728fd4d5e1959356ab9b0ebcae6535da26e18e49934f8d9216223c7c656ef83761b62d23d53f2fed4a4e2389292a29f13bc27b8a70af630cdcbd85815852654fca63581985d654229efc87f14c9690e53384fb297169be13781c52bc550ae733942aab8b11b4ae25a1989b22972ce3d1ed078252ea953d60f31c5640eb208424b42f60a4b66904aad034a2c95255f98aae57e2c6cc2eb31b1688652f89a72e514776ab682cb26916366c6c91dd14ce6884b4094852e5e21fc532568194be5a048ee8a673442636424494ad342e4774d1098d914ce5a0439994a0b42f296c02c82990782685cb999745344a296cb2b9097021a43cc9dfd239059610bab40da210efa5a0452c85a7277e5a0452c85d114b60f048ee9a2131b21224c818a64a77f297cc9aca59122a15649cc590394b60164533887f2e662974ba2815b053a4844d128f6d2dc15a0652f9a210efa))) (q (ReplayFast.packedGroup 6 0x619488997a921de414ca2b977314b5515e531945728fe296a823ca5f0f962824346894312ba6064a598a59208e52fcd3c8913121e538452f94bf1206243c4899a7914126064a598a59208e1f2c346894312ba20b481a9005220a3f547e98a6129aa41049428a5d201a1b8436a86b50d8658d4bbb54d5928660643468a0929aa1a343c493ad0dc24abc35a86c32c6a47a2a6aca73207227dc99b8a390a0a539413783430682127cc0692ad29a940163e5868d12ba40d441690291206243c4899a7914b265fc802868d0b4a1d543be878914e64be4b1a90392bfe4cdc19b911507ba53aa802d04f12c6401c94287890eaa4014370906f0b3a09fc35a86c326c64ac401c90572c6a5dc2a70d4db29c240fc504981914b2411c3e5868d1286257482090092e5240243e5981914121d5c827902b04de606caac572994e6257c82785a51fe257fc52c826f011e556281fd0810f961a3413791212ab21d54c0d8789207e29cc4b090f914c965fe81a902920824024cbf9284a97f2824c0c8a5f2966411c3e5868d12862574a5f97292a3a4acc8149acd2012413c2d2995cb59b1f2c504868d12862574c0c9acd20de296484093d7351640bc9735a8b84de55629ebca0920861f2c346894312ba40a4c0c9acd0b4a413c4b1903514e6167452c826f22424f5cc0c87cb14121a344a1895d2052413c8009113342e58d452c826f0f12299445a89f7266e297451c81d107ba1aacb1e99b31f994f5e9738a58a08f250c51989f7208e461a821d43520864f5ad66d035115e1d5481f902f2215606643f8a64affb0eacaac5a53b4a6297aa56ca59295a1e3c2d38ae9326956062ac9580ac13582452e905930924132d6dcfb71f66436c36c855714bd61bec379256aca721fcb298a62a35b5acc40287fb249a29829a7cf391e8a4d3aae4c1d12b9157f6837808f2bfa4c828b2d16514c14e7e13c939e9f27412c3ea969ca6ab05e4bbb58ab928662aacf3d9e714c95f564db97d4a4af1aac86d9556b5e340ec82c94f0a55724ac3fc97fea79b140498593cd03b6514cb1d51fd94ba47f42f397a514b547f68fe846d07b64aac52c83ab2b8a2984d788a6714ca495c9aa876f0ee21dcc7c992ab35e2299c8d68943066a0ce452c83ab24ae6b6cbfe9af12e92299abfeca5b2ffa6064d6651ada556296413a850135e2299c0bd9acf05e60bd4a9f930b2e92296a7c9d335099a28247c991ad1e22416c4db9a8b14b6297c49797df33e947f69558a5904ea023cc3552ab8ba25e9452d5af189f629740ee84d935e1665ea9f9996b0330b0c1a59a8aaffb2964add960102165ff2d51c08f3545495e92b8a5900760eac8dc525782f6174452d9257311f0bd4c475257a4ae48ec52f8501303229842ea85d90ee65dac2808a67066e4aaa92bca5f0a02606453089b70baa17643b8877324ad4aae53392ab23f962ae5049334a4af495cc555355a6aa29728d6d1ad35a56bce8488a66addb0bd4b765af187da5a8a9aac5012fdd45560d7804d021a00ec8aa9354a89f299c442944eaa7329844329538b5df297c4819728a17b0b0c85e9370a7174e2cac8906f26c56bb652c826f27396bae89b9350b5d313641ee96baa55b5adc9565917b22e4a5acdacde128395b8eb7199b51c196b9e3599488a4b769bc5549620b37b299ccde925ab1ff21fc4a198feb5cb0f74d69d04d24726b4ad71c7c510795d461369750b3f75124cfd5ae194724244aa359c1853a01640d45adb88da46b2d45ca5921e66a2c8265ab794be6adc9bf513d843e113c89e53d584fe4f52d49d58b209167ce2ca85ad26416b0e0b99588b5771324d5d598fb31e299aa4ac7fd29295da62e885a3122a19342ac87830c3d4f7625b81d127b94af625b92bd14cd529682585672949420e8418c832846434462e8aab19094ebe52d8a590caa04c27abc6ad031d60c68f58472a143296452f855b21414e5e9cb8a5eb57b6af452c5a5d90421f144119a5cb23f076cc8f5a81a10e6a02bb5c7fb2ed54eee51c93baadc31954b7059eb94c62454cf559a5b34a298ace2c1c533895ce643d9738ac7b072cb1e59e387da678ac73d07b31cd42fe85f98309e7f3c0479f566b94ba054cb358f572ac96a6685f9a98b34f669c53059b3958a66cacbac87b32e9635e50a98d6ac3b1cccb0e5ad79f626b5abd5cfa72f556a56d4a8a5ab4eb0bacd3a4f8588023e12c2ac5d130a9667643d999ca6e70fd49b959df8d7a677a8e7d1cf14cd65b6cb68a62b3b7676c53158d3b1a6298ac03d80714c56786cf08a62ab973eecae551ff94ce47fc9d7533594ce4cd4585932aa2ef45dc5335aa9ad666aa29aed2af26b969364d49a4ca8db0bb4a3656cf8f2a5b3a9e7c1c9279d568e17895a2ac53280cb145883b106299a864c3f321915dbe4409456a9e353c47015375a6ea298295bd07103461c3aa64c8992995567e2f09090a17342049b14f47aa7e541ad05c2e705da54fc17395412d6e4f4285bc99f0d56472ad5fc943354d478699f8f2126794b1e2c992c6b35f66bc52f50b1a162382c70692e31bb250ea9a1c9a513fe4d0aad0d5a1209d41d682e903ab00327fcc005adf8d12423ad11d743131169a6d348a66a6871e549a15ac7b58e297443f8a632ec207142649a2310fe298c2648a5d038a223c741850114be6b7c4cf8893112a41d4bb0855923c2) (q (ReplayFast.packedGroup 6 0x368ab25d64b14b54fde86793f6a9d724bc325500d94c21fecce6504194c21feca8154d580b20f04993510594866692b6ad6d531f9401663c9930b143174c5e95841b0826282d36c4fb34d953862649a1aa7170f84b23510d94c64434d3c938aa97f5504d565371810a4d9a7b7d6ad21e63dbc9b85ae59e223c4c78684b535c93fb60fd81f703513f8e7f18fed23e142a683790a8a8af0f74b7d5a05850e0a5453859ef875a67baa53da5135ba10a483894a69f3b3e74be49a04b3b707141378260a33b41a48bd580d851e6662a53d74309025c7c5305a2f94c621ec886573794be1564b9b570b94be201452f899f2e155a763e787bd2d3940ae6688ce6a02b267c80a55558f3a1e9453959a5900a6a9aca2ca611b2a4b54ca2570b94b2297c485855931865314b855871936e5c7a83dd07b305261c2c40ca3931014f6e657912d27d151fe4cc919ea073265cc6750438eee410acd0c051035e06a2a0ecead1cce5072b6dd6db14b9411653082cd2f714b3e51c8a66a06b013c9a45533a5c654ca8ffca6709b247fa880d10114cd62be2a798aeb0eb521422b9874b2e7168ccb958afb15e297a814d829130565fec149abeb17f29846cb97dd2825435e816912d21ad5306a608a5ab15762ac5335aa1b5423812d76c3fb07fe07a2be7c1472f9d45e62ac9178ac8b052cbf152798d6a5db2973c9fd14325c1a895c915225545662d09102ae57269c34695e4b35b531482756478276591a804d2c5266952c644a94b09f9b253c84891832961678626684b5266966d675699b4ac6b156436b598b857e662acb9c64d119e65caadbc87f1106663ad1ed1173479410e3cd909ab1475904d6e501394ba056c96555afae4243bac42c13b31096bbe40c9078b4430504b115237859648da989d313087a110cb24551b94b61e7c2f3951aac13482c98b8fd3209d618ec2698632c1159b657886d4a56711dc2189adcafd3299c2168a652e8a5fa2d25c80d22c94aee0a5814922d95a0e7dd8fb31f72133425b84c92d064aec533504787ba53b420d526da00e4d1c812926cb033297c3e598190d1a28244a1895d208e074c39987370e6a2974c149a4b14b21aac53292b314ca2824346981914be1f2c4a1895d208e074c39987370e6a29743559a4b14b260a4b20901f2cda6884b208a6514121a34c0c8a5f0f96250c4ae90470e6e1cd452e86ab30526bbc4818a370aae1544a6995292f7e56bc80983db35b96886d1087330e6e1cd4c14966d14b229740e98a091286606484085570aa25efc82b98a314c2410cd3c891329ca09bc34687cb12ba10e452c9081243a5564adb96351e5e67849c58987255a5a843c48fcca08728244a1868d0f96257421c966d14b2606482194d3209e4024803826f243a0984af199ad2c6a4abc52d89872e564564b50572bae564b9c8905a21b442536c1379a79243a578c52d92790336591492b98eb0e821cfcc6988cf0b624e54bd09aed06ae62fa93cca5d03a61ccc52c826f2bc6296c13092af277269e43e58a090d1a250c4ae901f0e6a6064cd6912124f24d8c52c905731462984a7295b71e5e67849569256a4f35efc2b39279200e1c6486d90f92f4216c49ca9319126665fa93cd01f30f21c4c856900124f242aa959da1720a2154495994db35de09bcd3c8913121e40a481a966d04ba578c52d957b29ca4b3ccea95ed0336261c87299e12716436cb5087890dc14b3e36d92570e2e233c8b3914ca2b31e2432e93acb17f0e64a728465241a2982b36c5010a0a61c2b1ac3db08ba6b72823c6ab14be1f2c504868d1286257482398192c6a59b4c5f982920aa456496798d314c94b3e346981914be1f2c5048943208e200c40487fb14c258d44ae966d259e4cac99b98bf2f5210e4c3283df208a28acc14905522b22974c038a59200225c4137921d33421694c0c8a5f0f96601c52c90390d1a282490e947f26aa066c0b798152a7e448452d826114ca57349ed92af1166669445b9554a8ff41bc52f87cb28fe226c815904f0aae68baa3fc7cb25ce4434aac890f23921b6acd0d9a12bfe5e04815986f2d6e066c7979362aaab3f14aaa5159900a1fec53096b30d1a69fc1e08a5b14ba52b4a80963b26aa57941379685ab6e3c5c90e58bf9412250c34687cb12ba6064b5988050ff62984b1a92cf266e10e4ba2966d20a662fcd3f8a650782296c52e94ad2266540413795b7243a3c5cb4290e4b17f16748298a0912861a343e5895d30321fec5309635259e4cdc21c932b12e228ac82290392cda601caff980514b2243c413826f14ca678452e921d317e4004c3290f907be4564b5b86dab17f09bc81581c504c24ee495798bead0b521cb4252cfb03258d496787fb14c22014d3f9993078252b452d52cf94ba1a3450483dd12861f2c4ae843930324b3c4fb8a2b100620243fd8a612c6a59b4ab3947f2f5241c4ab2547fb0321f2cc038a5914ca6784b1a96b30d1a2824829859d28fe57fcc0294a704de296c4648827260e5e04c0685b323da0d04b5b919d0db54b3e40188090ff62984c0c963514ca1f2c504868d12862574b36974513b2297421c83dd03ba6194bd490530b3a4f4c967945d2bfe601cced98052056296441390db255a1b6aa2ec33728b959b63fd8a611012201440196b31412250c34698190d6a28e4cab966d14ca297421c9961353e) (ReplayFast.packedGroup 6 0x44f2b29c88f2ca558f61ee963cb34f669c52f5b23ad666c8ac01d80314cd488e9118a5eaf573eacbd55ad79f5a6b5acefc7fd33bd57763fc95dcb69343c48d35b47a1b61a1c3705b4594c226dcb615ad3a80e6b4aa40c7fb29016bee13a9afab6875d24be85b418e8e1d0c8b65b3fb4de2972d9ed93321296b4ed699094b6771aacd9c52cb94ba0cd419c90e5290e54fc0ac92cab673267cd9bca37100a260ad9ac7530dad6cce4db9274a8132974662912d28116cc686293feb65f5864a4752c99472250c964502b94ba3314896902ab65b0f6cbb85b2bad4a41328bbc4cd096e45dad94c87f14c96c9eba1831ea2ff09b48bf59f7b3ee297ad92cbfd0cbe2fead91d74308b6472ad90ca5f14b23f9c8d89737209d6c7e43f8a070f9650c291fc339247d40be52d829d205d515652c945527396c7652d83c132995bf62ac96fcb63711b4a488466b437072cd0d5b19a4222972b3ed09723da59f2d8bd8292a8d6c56aa38a5eb627126424e8398b29b296c02c994cb6235acc3fd9aad14c165f6cbe8a5ea3ab01348ea5b0f8f124eb2d86da0504c96c2e040809d0672076c9b3531589b64c52d84cf111e1209bc8fc8089038a4baab28d0912f7e5942d83ca5b05265f12d82ca6721c252e28ffd1ff14cd5e2e2ab86d8ad4b051c8fc96a4a70f299c0e893b4b5136a2452c59cd94c21fe4ce65a41b4824e1ac68ca67212263427f3ca590ab23f9a7b4c1c514b94cbe04797e2a1d72984191933e9e433c847959210ac2b296c87990a49e7f177412d53e3897613e41f684acb133649cc4c96c727c56bf61e4848b26296bfe531887f283d48be5318087245d59b6b3686daa6fb4db49b795cd28924df2b30c27f2489659ecb38a5aa7a354fc9e89048a79f1ce43cf976caef71404bae53a7ae821df41305b01a1aa140cc34533384422972926c2eb24994bfe14984810792136c97f526b94ce21fcb99541194be2454b9b51ff87da47fac21d40f1afe58bad53d6b3354e297ad15c10d009e042296fc78325be68acd7b93ff218a433c5f38bd10c222974d3798430ba628fca08926b100a297a935c8fd12522992c21c4fd14cd68aed15878318ba05bcceb8a5cb1db0c8cd4852dfb45631743c192df31da68ac62e87833086071452e5843b08e297296fcbe7218a4ffcd7b816f33ae2972c76d8ed038a2972c76da2b0a0213f4533850531da298462e86d30d964b7cb59968f130642448299a0b14b94b7e52e9a2b18ba63b453087832e826c0cd7b93ff219e2f44ae386110c161b4c27e8a670a0a0f043ca878d0d9e58840ba92df14be610c93589b514ca286c999526b8782433c5e895c702ea4b7c5318199033a140427e8a6720a6222cb5b8a6514be629c1ef926b36025a8496092352892106421c90b710364e9ac21ca6334561e3cba0878318ba6c0cd7b93ff219e2f44b10819930860654308860b0da61b2c28084fd14ce1414c768a6107821e543c69611246664dcba1977b2d6e4f3c0418a652ec25984b509af8aef7298416683df23c25dc4d3b58ed8f0663b4533977b35fe68aabbddaf727fe43148678be717a2297492d920d14bd6bfe3c18c5d02de675c52e58edb45631743c198ed34561e0c62e86cb0d9e5d042b689b703a213f4ae48261255e1c32c76cbd1219e4ffcd7b816f31d968ae8689a2b219e2f44d7f977b14cd5cd6b9a8a5ea70b043401d80eaaef71e0cae49af6b5ff68ac8628be7219e2f44306861135fe5decbb08a6510fe298c1d5938521a268ac8628be735fa483452f538594c26ab4b598a5f133e5184a249344a70715849c15815a6aa6052bbdda2b218a2f9c8689afd2ef668ac8628be7219e2f4430690d12e824e142828f3f09fa1e0c3c79af7360644d4b0c81a720a6020cb0a90eb070e03dc9b350eba1d64244b088a5ea1d70a6404181a321d64cbc7b481a505325e2c0508a5caf170424879978b241a297aa75c56d29d56bf63c1958535ed3da62668f50af175e2c7b4912ea1d75d148755615ad6658548489afd24ba297c3689310b1374124829808321226244b344f3f838a29729c2ca5f21a25d049c2977b35fe68ac8628be7219e2f448688f3f241a29829c2c78327726bda79fc3c1039a073ca9e95410736037479f9af6a4d7298c93593852892626ad81c16f22696c068678bd1218a2f9c2668a0d31365a247b29838aef7297cd1590c517ce4344ba0878335ee56144cf977b038a2972bbdd1352ef657cc35696b305ce26144db8a60aef76bdc14c8a5f27725dec2829b00ab0b1404ac2504594c20f048225b01a60a4524c988a6118f20f048228c70b5ff28dca089aff12522992d7fda2b219e2f4452e90c517ce17dc30890d111fa0a4c4088a6107825acc3c1930522de64c4d378c79072631c49e7818302fe41148245afd8d9a1b244c15afb82f64872d7cc4cd27096bde638930520096bd63c18cef35a75834c995223932e1f0491159f5ae8a125499858d1b1a2299aca7c26d329d5f7eae694e4a31744dc8c5502f94b65354d469326b51711dc23f8a70b3e72264cf953d79e123c44bbe595da3326152c54d8a921a56b3652f8a590ab21e0ca59946b305154763bd878714e55ca61ab835503d140fe8f0904cb19f1aec51b98cea0eb41d4a785aa1b542380abb8c2cb086a6b72a08c88f14c94ec625b83dd2761503ea0794112d8e)))) (q (q (ReplayFast.packedGroup 6 0x4214c985c0da41e5062876dbed324d6ec681d87293761651652f8d7f3289540ea9c9502a2a7298449791529e6b028479a90ecb44f5d14d139adca2ab05cc14e9154b8173f4c7e194daab3b44dcccc5afd89aa0a8cd7e565994c25964ace546583b20f84a325c0985ce0bb4aca5c0788de4d5aa2dc50125420bd4a2d5c0588d613141d8939eb80729642ee86b52e155a563599694a69f4d3ca225409a8065022e00c78114e566e66bf8a5f14c2365496a99b8b7ff2f4cada5b91b7226132ca2cd8932895c064899700a33725148cd5b8da81e6e34cd15bfd97fa19a45fd5bfb8d7e26dcc975bf3b7e64faa8e8c6bf23a16f866ca8a6133a66f82b7dc4fd2df56fe63fd8a5ea6a70ffc9a95bf7af566b82d49d54135256fd66c098d4b7e76facdf79922a0871ccc8215bf199b64ccc66c5bef9e263c44bee5bed9f663ed4bdd5beb9f763ef4bdd5be99e123c2cbee5be794c643e4dee5be5a65a0f6cba28f6cb7c7296c908962726256f86cdb99fd376d6f36533873337994dfe9bf8a5ea19735fccd790cb33456f7eb24967cb7bb167444095feb7b7290cb3f999caccf3cecb33573994865ce2decd0fd2c795bee1ee96fab7af283443f88aeb7ab08949a65bd3a452663ade8c90b2fbd6f3ec4c8de0b6d731e4db55bcd947262aade5c9a30db16f263998a66b7433314dd08a5cacb31bc4b2c5bc7b22a6d5aacadb1d209160ae5318915289260acaca4f3194b60f047989540adf70cdcb7d5bc59bb266dab7dc4b52df56adea249ab6b787649ccd151a994ca1e8c3cd863b0c6a45748da91a9209d6f06488886125e13cc67989326b77f1774ddf5a5594c621fcd2a5bbf947a5772ddec6b5133e28e44c25bbb9afe60b28d4c8d323516896d1293beadc35b8484b5bb1b76240ead31c4d5078a698addcd9d3312d6ede6c49b8eb76b4c14c8a58099bee6022dd0d91537416ecec8a9228b7631cacd5057e9996e5fa2dd7d05d2fb96eb6b6897dcb62b0bacd8a5b8fb6a26e3add5c6872fb56ea64d68993130941f652d809f021641f2dd3ca5d23f2585a8d9ca5d1e1246ca8eacf0d1e16296c87991d4a89b1fdca2655dd911e5772dd2d4850d8611844c05895b6a66252dd1db2913ed62566388be714b22f44af493f331294b7638c92dcb28f2974662912d328d625eaea9896ad4f44b4b535ba1999a663e896980e9ea7155cad355f990f6469abb3c9a72ece436cafc904eb65b1204d9657e7afce3d4ab19c08f2c656956d2a8a62b35b60a4b9a5411a82266b2da7cd89369d646e4cf98baa8d3299c1cb94693236663acf6d0a733d96dee27e9b7aae27297c8eb95eb2b9a5c4c52c5461a8c2298adcfca6114be29941f684f914ba13640ee945d3356298ad38c77d34e147be0c295889fcf297c7f391eeabbb242caee5b9da60a4faadcdcd8b219562262369888ad9363544709952b1f3073cc7c5a3b837e68eab1fc26315520982a26c7c12899632e52e98cb2c7d629e48a98a6af775eec52f57ddafba5b22dccd9ff371a624adcac43737296e5e07c933cb72b054c2135b93a60a66ecc87582184366082dc8d305321d6e3ecdb9897371b5b1c6cf5349a1762af49a45b8bb0526b82dc4ca5b078259e2dc3cdd7113a3762dc2c17b04da0992ce1ca631116670adc1c2eb0912693adc0d63131a95e8e47d88f72f456dfeba0877d04b96df6957879f04b5421e52f90872256412abd6c18d2b6562569829914a08b29847838f052a824112c79c4c131e56c56b599b14a19f433cc9898952f5a4fdadbdc29904b5523eb0c826f291d485690a8df6b6f31c740a69358affb023cbfe5b77b09a4c14c875b75a452603cc7e9b73a25a6d6aa30c3ab28c16dc69b68f232bf56dbe8689b3127fe31745f38bd104fe6c0adb6ca5b17ce57a49f95b6bb26255448625b69ad6620141cf5b6792426d9648088fcb6c705bcceb579b89925e6a9f1c3ef059a56e29a0c48135b94e4653285b1272154964d39524b3db016438459bf919a66fccf65027a046409c9a050e1a1c24f8ad48da91065647e283fd93330856a46d48907ea5f34be486d5b61a1ae5832dafd3a511ba236482753e389b2072c9f155818f1e5602daed3f7321d4dfe3e5890326fd6736530892533996d6e661990eb6b3297c2ac890b25e1461653897c923096d5e52e8cc5225a5fa66669a10a59b056c96697e8a11342245315b5592ae256c8c7559d90225672862d0c532626254bd699bab6a76cc4d7b54b5a96a298acfccc5d260a67e2a5ac7cb142a60aca5a5ad3a80a6b4ad9ed0d921ae501cb069b3ca10b6cc484258979b76625acd1cdbb3345624e6dd9892a81f36e4cd15747ae8e503ada8d7471b4958beb17940eb69f58bc6d250dd99ca4372c7ecce531f9420e8418cbab69b420c65e5403a106500aa11d4231975435ea118cbca1b3508ca0155e1abc24362869d5e121a54fb6af08cb8a19f433c9f653ffa19e4ffa862d0c527d96d1e7dc9b46ad3b5a748254f9d9f2a3e7285fd0bf21ad57f67d395fca34728f48d153cf8d5e4f3a9e8d6b727a1633e4a798cea17b42f45314f93b09e3e4aa52d78d29494f9e85f93e6b6971a9c3cc87790ee96c464029b10b54f0bacd53564787ce062cb2354d5a9aa296a9ebcf0f27ad67ce2f099f2a7634ec4533512ba256297ad10c1c734416b06d608a58a8ff250ca3f513d8982) (q (ReplayFast.packedGroup 6 0x4756e0a8a65345a59ecc6c8a61124a21ec521877d0906658452e91d5223a4464b208a5f133e5964aa29882acb359fc3409658a233667452f5a2dacf670545329a2d33ca297a97fca67143249aad16da2d14b64bfc14c9ac4b45b2984e0a967b345a2994521887b14ce4464b90894d37b6297ad16ca5b25fe297404f829d03ba68b297fd67b25fe2974bd99b8938255eceb3d9c1514ca21ec530881114864bfc88c8a67129a5c84b3f892511fa241447f926b0e661ad4dd49b4b22cd4bfe97f9c1514ca59ec43d996114ba6ba4bd99b8920994bfe5308a5f382a1ad452189b722854b36a319a37209959eeb3d9c152fa64b3452f55eb94b60a64be29b89270255f4826953f2c324e2caca52cd94b64b34af58489382a2994b3d83db111e298c52e829102b60614e0292ff33826f7cb3c81b7277a47b41de913729da689adefd7c52ee2296c02c9a2524724134ba284d335ba06d4b209bdea3df1a04bed52cdb82a297414892cd23de0e24d0951efacf670545328a612bd6223c49283db14ba0a445319c05259a296c2808391071247bc2349a5137c648e2d28ca5b2c4e056c2419a51344e134cace52cd94ba57ac531967b0e66705451e829114ca2984492888f377e0eac1ed815b14c670140c28a5b0a02589c9668437086210d421993132de61404241818514b6013490081a9071606dcac456f3a09a5bcca879444a59b296cb13848302b629843fc8a6335ba69449669a272c825d14269913728ee59f40879589071625bc8175be3809a6f8a9bccded1e0951d6a0c99a9284251d2a2dd42528b546a6a1691a8a3af6eacc3459d1a83650eca1099d135cd5626ac483a307765572af5d67b0e66705451e86b5133e6ce4cf49233129e59fc3829478a10b37dcdf69906aaa34314aa89084acfb2984531938d1fca59f4af591d726f159ee53384fd14c6299c1ee81d130b9475e531808b06ee475a9bcd0a726f2441c82e904d06e659eadf2d0991cf66f9486a5701a8525c02d1ada350d0e68f4bed534f9cb643049a79505285a509ab76c0a126e16f9694e9c10a2ab5444a3a54f5a9ea4fead07d3fb21a96a568e3968ab587396c9a759fd9b2a2984a0999fd2c5d3c16a0d8df72a5a501ca3ad4252e4a516ea169851235361a473d9baaa06754b4b929ae7a84a6144b80d42d1cf6509e86a9baba53a4feadd8d03b37626eaa904ce0b241143068609426ae0b4304737568bad16509a9a7d68b1cdd5ec66fe8e10a83737eca0d54079bf6384286cd0d9280d500ea019406a80b5014a03542d9d5a50b29fecead27f94fee75693faa1333abca165c119d5e4feaba6d149241a5d32af0d06f2641549eae6850511da0e727cacf952a4d5e8e47697a2ad4b3c2cb525921b242299acdfc8c9337d6a46781963ab68f3ef4da34f9d9f323e72afecfad2bf93cd679a8a5cb7836f0452f5bb5a18a6ed2deedbdd14c5698e2789a62a993175ca6456638d56598ab19d63314c5629ec538a62b1db63b4d48581993326062e02c4ed38095a562ec9694b12b625452d57ad85e25eb2c8bd91714b968ee2379a3aa7db4fb4af059f38e6e67cad10c3e134415e062829780a7db433c9f65c15b82a2974e088a6721325ec452f934f20b212340ad8a6714722994935887f2e425cbccb0976f32ca4f14c1497492c820a44b8286c714721ccc3be98d9133e5c042a89ae7377a51e436c9003206646a29a7ca632c3a4264bd88a5f00a2123452e815b382a70445338a390e660eacabe877d0d6a0a449a799a10352528438e8f291e4a177cba497db26c2516c0a5824905d60f6ca3a958b2c755c160b799a0af6370445339c152c3a42642469c1514ba70445338a3914ca0a44bd8926b10fe5cbccb0976f2e8a4f148489013059a5c12bd8dc153822299cbd897492fa14d3eb0c825906725392bd8dc153822299c51c87332942177cbd883db28b6297abd8dc153822299c3998a392942177c53183ab14ba0a4484c848d02b6297ca2d82eb359e5ec4ba29a252026090c9a7545b8d6a28e487b95470e06447cc145465a8ca0f6c280945b1e0a6b0a84cdc153822299c51c86b514c2297cb3197492fa1689ed13842cb82b297452d829d02b6705484c9b89363a6a5424694d528da48e4a43842d2ee207f4d075099b822299c530909914b6705452e89b722aa297c3fd9bbca13329740ad8a5b053a70445338a390e66299484c83db09066f9452d9c1521325bb40b993cd14b96f96531926b10fe2834ba293c537ca6274969964120fa68e29e6c275279942665309c1114ce483452f5c15b82a5cfc52e51d589060f6c35a877d02b6296c14e8a6714721ccc532926b10fe2834b979745278a62749699be512d66944b20843721e641f491c905923aa013489b921123da457484c90f8a0fb684c83e91ed3519705652e9c11382a6e24d4a9c130d6a1df4e0a8a5d14be296cd8e8a632afa5864246815b33821c744cf9c170db1704e5338a6510fe704ae0bc26f2ff94e0619c9380b82b297c5309c11241a299ae09ca671472299493599612e8a6892d9ac26f2ffa6cd2b80c99f0efa28c4b80548f8e3a1b629d2d1672749704627e9c1106820d0ca478a5cb82358f452e5c0f936e60baaf5ca5b021a0134b3e5a25891a6892d61c46d28a66b0a808c1d120215bce52d8a630216022cb798f3d2bd564c6b208428a10b) (ReplayFast.packedGroup 6 0x298c264833733794eee0e296cb37d25c64bbe523b866e58f2d21ca63067248ba870d41b1bb253e48198de12a22649cdf49074ae375c6c8708a6707c6298c19b9a42a1c32974870971b0a02298c52c923b33a20714bd29b8514b64abc51c9278b3a313240e297eb329d43866ec8a5d225a2f449ff8caf2846555cb068c7118ba4fdc65b930524526844b8d8a6114be4b546ca8d7f21b25034a09920f14b2438453291c714be4c148968d7f1cae298c5308caf377e678c70b99d10ed21d9c662990f33124eec7339be0b3a32984ce88a5ea387385c81953bb8f062984cef8559358e26dc3fd899f23624eec8e192c720416746cef89b714724eec2ea949ea1c35c6c2808dd918e22f4462e93f7195e555c65b9305245229748968cef301e5c6c9ff94232c1a68445308a5f25aa36546bf90d9281a504c9078a592a073764ca28de1038a33bc8e383db33724c1472b8a6314c232bc733994733ee50f4bd88a652a064abc8f49ab5031a062c87096071bda6742a81cdd9287a5ec473391c707b6395c531950333c6573ab03c18b031a297c2ac84c92c0e1fec4cf845925761054a2490e5237a4d12ae7cded33a14dc6a0c9370aa07297c2648a612a0606340c5960708b2573c8c790e52379463e52f899f0d5629843fd81c50ab25cdc8c79449082a052c95d908f356a436c14998cd2975540e3558a610ff626dc8f492250526630c52d98cd0ada540c497920aa6e35084cec9ae6ae375c6c530920d14bd6cd627e9010ae37298c533833709fa4042df0cdd937c153e66f6941b1bee5ec48195557a7fe6bdadd5d72520ee4304ca5942d1cf66eacd80545b9cce49c4a2d5b77b69a5832b3dd67b14ba6ddc0b799d6af135e2423793c0b7bf296c14c9ac4acb33a0ca88972535cd5cf6899961121216b9e7338e57238e6b9aa81ca61125e540adbbdb772e7a5964a429bdf14ce555c52e8a6510fe056c1ed8ac9091a2834c2084272c825c84c928a5f2a8a53e2defca632cb20f841ef95572e7a5214dbb8a6737be29745328a5f133e5c6c401880920a64ac4bdf9b3526696f7eb2c83db2e7a521452f899f24b94c561df84f72629555e5308a5f2cf6267cb2c94852e7a1fecad68a5d05224f0a9ded7a12d255c6eb0c971aae7b59ec52e82910a0a676a799c08f1e4554a64a19528a517396c73d928b27fa4a949fd9b00b2ab3a0cb8054d58f1e4052dd8dbb114cd462ea0d952d284a297c7418f05285a3784c3493fb253a39ecc2897252a22380c70296d311c2654cc938d9f2292365ab2cd67b2cb2297414893c2a0d7286c8355be19b2a37b4df08a64aef34a7483a9778b46b416cb0d593d933e60a492e54cf912a224ca7cd82929f55c6e246815b0522267cd55954120925c6c84086ab0e3a53e2af5d01d30dd6ec651b888f30056f866c49be11b3e506c78294f5aa5a3784a129927285a6fa4df6986920ea53d2b2cca5f133e061cb2c818536ee299c51b9b39129e48cc0c1817f14ca6ec4af58a5d299e6ddc533888f030e0614d9c894f133e28dc9198805239641a455389ad1366212cc9e9a3523165352a67d78b2b2957aedd8965914c657ac52e53c5859a10aabc5d5a932e957ae4cf8187100a0614dbb8a67146e472cba197713672253c91987072bd54556a0b9154abd7060c0c3957d2bd658648299a80b7636ddc5338a61030a4832d52daa535426ec4396978ab66b1d3cd9a51d7a85a475ad32d3fb30d15e06c9999d2acb359643fd8a6110066ddc53388092f7e5acc5328183154e5e04506887f2e0e2974ba2848d34ca056c9e29297299e10b416684332c32414cc1490912e426554af998131e660efca9157818ff629844019b7714ce2024bdf96b3030605fc0c3818514c643941d597812e7a586482998292122444c38192f6acb3267c0c3818536ee299c8e58a652cb228349de8505286a56b4aab967b02fe060cdbb8a652cb22974def8a67277a56548e3899f0a0a56b45308187030a472cba197711cce09141298d973032395c43f92e31afe37b470b8e8318ba434467790e5075655f4b0c905326e20214a8696ed212244dcaac97b317ce536cba290c52ae66d84d9e99233266610cc169c133426431ae09d30514ba35fcdd08d893732367ca0b952d284a50b4c3493fb253a39ecc2897252a22704cdc65557935e1bcc4da9a3537ba42442a89556b4275a3c5e953bdacf62a9cced8a5cb4cb299c0e9953f34ca5c1adefdb7714ce06149065659933e061c0c29b7714ce472c0c1817f14c643941d59659030a6ddc9068a66acb32984a7282452afa586404295592cb1704ec9396a52fb95eced12968f1e456f6eca590772e0156565308a5b208a5652a9ad7452a6968d646488cd221668d2b2cc6f32aad6f967419be4a443614473d929d28325b94a968e5b218239a4910511d9d064a72bc9ce7b254959764ae84392cb969061669a409f473e8c1dc9792ade35574dc156378bca58daaa5ca5f0ff6552ad16ce671bda6ee4a88972520ee37846fb9a2ca15f23345395809b01242baa07d40f2de26e32a32d9ff37325bc696a96f0b45b5b94ca591c7345944661b7837114e14756a1d9208b82b267c92b5a2da84a6f92dbbd67b2b916a5e6ec9a9728766ddccfb567bacf668b4e0a98d914c17056e0a91d52cf6179c5328a4322314556a969154a3ab68b48ea946514b9))) (q (ReplayFast.packedGroup 6 0x502cba38a5f241a365cce995d32e6233bc9828a5d1d06395c6388e172ae6651c6c595d1371a528c9828caf328e48346cb8a590ab2267c3558a5d33c631c49a78de11bc6375ccfb8d7f33d14d3e8e38e171d064d3aa51cdd91bc2471c73394f8b3d3317452e81c5225a331452c98d537de6fa48fc971b0526581ccc39ab52fba48e40a09b79b6f21b62b8dcbd114b2296c5f3971ab6ab5064b72952d36a955ce5e893f736da65c462e57318d56678c52c8a390f065cc4ab98a6314be267c2ac9279202a48cc52d83c134fe42dcaa3921b0dd65894a4d949eaae7678c52c8caf14ca2f44aab8cb727fe508cb069b5721b2502cba39731238e1e0c3558e5725c6297c906899f0ab249e448a946b3236365c52d8e6733a60f04ae98ded282e55cc2ee9b3b100a67a490d94a2aae729643c18a391d06385c81995113772375c9019a7f362a5894d90573194ba678c52c973114b21e0c52e8a6533c655cc2ee973914b60f040e2826d0526297cd9d8559100a44a4b48946b216e6fdca42906f2e86429c92297712dc155ce53292e3238e32bc5e89557196e4ffca11960d36ae4364a05974714ba3a0c72b99e31c2e297c9068d971cce674cae999f71bae625ca0c90331bda5442b98ca6314be49e4abe8a5b247e5cc2b9cca39279e615439d9738b75f32bc5e88a59324e669cdf598a925225b44dd7508dada24a7ab5fd9532c0f297414981c51e1e3c44b6d99639546632aba8c26d038a66ccb1e59f784da0714cfb58cd84da07140a484b707ba63349ee84d92d520bb40bc97512b6607d4cb159f7829261acb94835b29c9503e26497eb3416480adb6cbd136da2962a32cbfd17f65b443329952b52f1afc4c889af33d16e0698299533701574eae99b98b717483ccff8dd737de6fa4c2552798f3e28e493c873b279e5844dc55731838a657a905d6112a8a412acf1ca5d33c6620ac5ad8b5209d6fee3fd9bfab2bf09b4caf5a29af8668a286eca5b17ce57a4c545b73b4226dcc86e5a29adb65f72a15d2e32dca50aadaecc5d260a6d72ca2d9451bc14ae652e81c52571540e1ee84fd04da64a4dec8efd333d678ecf18a3914b22984a81878314be677cd14976aad3328e44a689772c4a5a6490556ff94b6413c2d896ff2329617e4a199b8b5c714040c691e8a13f062cd105b559cb66d52c66c3dd32526f62cf1ca6133c6483452f53e1828e10dcc4f53719cae4dc2c04ce57238e5a2c73398511cf637b4c0459e394be140452e81c520e61aac53099e314b615b44db8a590ab2267cd2b8a610ff6267c52c85592a06245452d856d136e1404aa5957927c2493cbad91e7356a4abcc668a64b3c70f6c28099e32a06298452e81c505265e94c6482610d861164ba0909f14be296448a8559133e1fecc61991b25766b8c2d191e71fde57fc9c9944930bd6b8e8839ae3209d67ae87c99eaa69f395c5328ded25c6505ca888df72a5a5c94b72934eb3c7678c530920d14bd6aee10e9abaa10f1a9484359e394ba678c5328ded2e62296c5f38a5914c22974662950319de2f446578c712bd24fccd4b912d309a4b8c6ca93ff2846555cb069933196e3334cc499d335a667f4a3294171b1666bca07951133ed6f86c338e5d37c167de53099f71bc637dcb0396bf1c2d581e97199d920ee399cb72994b2852694c945ce57238e4a2ab98d73133c62972b98c5011bda540c53292e314c2297c96a8bd127fe32bca11955719de6b4cb06993333fa36546bf982d33fe505c65b8c7114b22974662912d247e071414997a531923334c07963f18ba0634ca29741260a694c9fb9731281e581c72b99472a2267dca108de3211a6b9ad29ca5f0f96269cd295503aa0655ccae78a632f66299c53089b70d7e0cdc52f87fb07ba64bcd0a94b8aae7298cbd98a6709f6074425d833733795ecea8195cf14c2481c52f56ed8ba21e7ca75520ba332527aa75c5b10c9a53aab8dd5e9253d6f8673394291cd239f49fe98692d035a049fd5a97a60a643add5d6e53296471cb804ff59cba5c12ae7d5cf14c6299c0e884fd239d4fe697a9bfd20e9461e4db8943102228dc4cc9186b6ab5c148d4d0c12351463e52e930537a566e64cc86ab131161ee530987b14b5573e52f8a61241a573c280817b04da487452e52898c9a440aae7d50314be298452c89a72b9e4a244a987f9136e28dcac355cf94c6573ccf18a5cab9f297c53087fb2b9e297c52c855914c2540c4d39bc114c666e44db8a3314562c3c35598eb14ba07148c7850114be15644d398c90526490c0c684652c7e43948de9b54a31f296c2b694fd14ca51348c793f924ee63347fa92af37554fe653089b7358e54ec9fc917b22ce27e499b5b55b6aa5abaae7d50314c2573c52f59b9995e33bc6ec8bd127fe508caab9ad32c1a64cccfe920f337231c462e93f7196e4c14dba99451bc2399cd4b8a5cb7575abcb1f5a97a25a471c70b930519de32bc662990f1bb26134cfb943d2f6237b4a0d9a973755573e4db89432b0d540ea8195cf37c1540e530950314b2297ccef971b0e762bdcbb5550394c2297c90685012e36074ca81907384da41caa81ca5d195e2f44aab8cb718e231749fb8cef260a6dd46ec93ff28466b4cb06993333fa483ca818a58a31f29843fd89b714b615b4497915329b21f4498d5a578e2a695c38755cf89fa299adf0ca6703a2) (q (ReplayFast.packedGroup 6 0x6c6a833c4c9348a0d74c105bad9afe36246cf9bac9e43296c0278f21225d6c6e52f9b1b20ce5cc4cf1848136360f6c80882eb133e5714abe8a590ab25f1c26486ab32be29740e2909f240648948f683b9077e299480a92bb20d61c6ca07818d08b2583c8729163010e53947ad9ad4a0cf299c0e891cea81f4aec0e284c914b252bc233846b2f92503cbac906f20ce5c62808db1b14b25f1c8088f8d14c94046533833720215f1e52f99e32e626c6c52d92d914b2156452e899f2afa57149129c0333214b661759532ace755b4be0913f059659cab62c4171eb65124b629346a31b5124837889f26dd54ce1e09202b323071491f960f31915ceeb9d9991209948960e284c9244947c62d891f0a44b4894d5a960f010e4bbc0fb940ea0cf419c8369174a0676e3481954f98782480a819d41b206653e4a999510b6376c6c8fa8a5cb71f3e345325b1bb3c65cc45319b1b2b8a6e3c52f8a5d05d6267c52c855903a212dc84f9bd9031a56cc3559225231a630cc8d92bb20de168c96c5badb75a66bad8ddb1b2e626e3c52c8a5b14ba072cb1e97c7338a0a4c84f9ab521fa700cd715b1bb3c6296c1e0973105d62964dc78a6314ca0f6c2408a5d039658f426c97c706866c6c52f8559133e5b6c84f82932c1e6ad4d3691890d5628e4b2a901525765eb402a96630e3a69ccd3b57ed83160634d3650258f8a4092dc7db8f2e62678c53195c514be267cbf68a5914be156448a86ab12de25344a789772c2249dcabc909128fa166c86d96d92492423c7fe9a570c4e1c42bf6d9e32e62297c4cf8a5914ba6e3c0e295c514c6296c1e0829314ca6ad4b2aca5914be156495d891507b61aac4bb9003268a5044a2491e72d061994b2a8416b71f29645329b8f2fda3e3452f57ed94ba678cb988ded14c629949718dd7195e2f44aab8cb727fe508cb069b5721b2502c8968cc5199a2964dc795c536ba6624ba3920f282e31c462e93f71cce471c9828e571c2e54b4a128a5f122a35fcddb8d892a225c94c2886ab2c224a2cb728df71bc266bcca38cef0f061744c8d98c710066c82dc7ca6314ba678cb988a6510fe0bac52c8a5b078257140e2829331666ad4dc78a5f0ab2267cbf690872f46400cc5d99eb13f6280452c85592fda421c36c87170e36400c4029665282226d481e91e6b71f2974cf197311bda298c53292e31bae32bc5e89557196e4ffca11960d36ae4364a05912d198a3334ae29b5d33125d1c9079417038a296452d8293356a31745f48e67238e4c1472b8c711c2e54b4a128a5f0ab2267c95d9b8f19de1a9c8018d7f376e3624a88972530a228e494596632dca365c6fb8d9f1bc266bcc9398cd27d16e3e6f691c71cae375c6578bd12aae32dc9ff94232c1a6d5c86c940b14ba44b46628ccd36ba6624ba3920f14c64b8cc268d8b371e5064a9695112e4a5a2c62e8a5b17d24c146388a590d56630c80a871d1afe66bc6f08df72dca396cb828e7b27fa43549fd92a51cf2510ca20943b253e4f6eb6892f5252265c682f9a76b75b649cdd69630ae77296c08b973ab75f3624dd7508794be15643549086afdb29642eb97ecb75f365c6cf9baeb19b6fac94853a3a746654ade5d1c9379629caa51c87f14c9503e0f592eb2e824aea9d1cfb925215cc652e973123eb47d45335311a1b64c42812d0252745423665798d537de6fa4bee98612119657e355878d0e2e405286ed9b7312e6fbcdf49861301d3cbe26492032fd655f4176953d329d6716b1e81c504da6714aa78f2f2d6d5cc66578bd12aae32dc6628ccd14ba44b4b98998921ba657cdae826d261a05d40bc9bd8b2bf2f446578cc514ba44b4aab8cb7199a5cc4cc49b5d21ba0714cf1995f14ba32bc5e89557196e3314666912d2e62603c0e28cef33122994cf18c7114b2503c52f8f8d100a296c5f498a925ea4c14d9d9129216e643ca42906f2e864fdcbb88c5d04da615aa07ca6525c632bc5e89557196e33146668a5d225a5cc4c078cef33c666249ff94232c1a4364dab940b1d06395c6388a591c2e297c73391c7260a483493c990f1b2e610c52d8be927ee0f04c548c5d1bda503c5fe8bfb2da2375c3329953241e505c8199511336e35fcc16595f94c61324bf5957d32bd6d766389b5ca1bb2f4486e8a58ae63297453299e314b21aacb9881cb2946223c52f899f0ab26cec7c6890b100a274c52d829324766334d5a8a632b96400ca0854a3ae622974a518caf17a2555c65b93ff28465834dab90d928165d1c52f920d1b2e674cae98e1714ba5cc49828a651d06395c63892e3247637b46eb9417312e54b4a88972532e25cc470b8a5f14ca4b8c52e8ded2476375c9068d9733c632bc5e89557196e4ffca11960d36ae674cc4b95112e4a395c86c940b2e8e574ca0b952d10fe267c3559305198a3a0c6388a590f06693493c8be9319a602462e91b1323640546f099eb0e3657444e989fb27b6672c8cf597199de55ccca395d11bc26022a51d23b14c5672e4da99caae631aac9828caf17a2555c65b93ff28465834dab90d928165d1c52e8a651d0631c452c973119de071452f920d133e15646cb99d32ba6528cd9d8f8d1216201452d90b732e20a4cab99ab5328e646cc61921b1b16574481d98111bda6e34a889371212237dc2eb8de12736166c6ec54a3995e2f44aab8cb727fe508cb069b5721b2) (ReplayFast.packedGroup 6 0x698c19b9b7b09fa44e4de894e5030e4ee4d5a9715074a44941338f8ab5cb0744264814935ca09b40b796a9259947768ee904cb5fb052c8925c0394b21e0ce015b0587ba296cd8d8a5909fe6c145308a5b09fe6bf41ee84c9146e28e48888a5f030e6d541e0833703a25394a9391392dbe57cc1d28559133e4d147ae8f8b2d5d6c16c658a4328d30f7453083c1066e51a2c65d2990532632cd824f8ba892052c7c5513ba60a651a863ccaf18ba433c65b90c7195e4c14dba57038992375a8bcd17914b143862e99974a1db40cc87690e0a0cf560c1e09a7f2b596e066bf8a5f1b2e29847018e052da62384dc058679afe297c6cb8a61195e51047018e052da62384982995337e2619ac7adb15072d6ebe52f880322555afe52c8a5f122a15648ba859b0b464ac4b5f577d9e223c3c78484c935765df40a596aeb34f365cc7e91d9334d5afe52f899f318650429f8d3f1241151d66578be928e9632e0c191e8b6435314d90516f995e45bad81c26d360545be9149b72a8eb431465b8ccd37e2603aae8c2492a6544462829582b7a75accd39512994ba33148969b5d33114e0e327871927056c6ed8d8a5eae9b508c86c51d7b37e1c32a82ce5727fe508caab960d32666b4c65b8ccd301e5d1c9078d973772506ca9695112e4a6144a14950523ad59ce2138ac908495cc61368149038a1324abe9b552fd64f5cbac9a0b27a20864c7695b3309648e416582c308264d6c2379118b6376c6c52c99e32e6259ccdab8a5d1d0632bc5e89557196e4ffca11960d18e24c14ba6927919de399cd699933308644a4de98a6504da05246778d9709ee13bc27e81c5225a2964dab8505238e395c7c692e31c2e3314666980f33a66e2c8889b551bae6ee4a0c952d284a50b4c3493fb253a39ecc2897251bda5442888d8f119de365c8e38e57195e44449b59b6d050e651cb758d8b2ba26e34a3a8de31afe6352de9cc5d14ca678c5e893ff195e508caab8a592e626c6cb399b5724f233bcd69974d2c1a64ccc218cb714ba4c1463893f737a6365cce995d32252141473384fd038a44b4af48e83238e395c7c692e31c2e3314ca38d8b2ba26e34a3a8de11bc6375cc6e84c92afa2f9c149923f1afe6354df79a2922de6fa455182452f9e632a8b7c29314b224542ac9a2122de4124aa091752b66168cb5f5129ae626c6c52c967336ae1414733927919de5d3498299e314ba13f474191c71cae31c4531912936aa44445f39b6d1afe33145329baf1f1a385a894ca6536365cc4ba68d9717a24ffc65794232aae583452c967336ae49e467799331bb232dc52e930518e231749fb9bd337726b4cc21920f0a0a399c27e8e83238e395c7c68e1726f23784ca395d0b6af13f45335b55899255f4bf596b6b23b3624a888d9f2e4a649cc8e9b54a1971b0c35f9110b36b07141e0826d02921324abe97eb336a5d62b39db1b2ce613f4533567394ca678cb398a5b14ba432cc78912d2e626c6c27b84ef09fa1414733974d1b2e2fa474191c71cae32bc5e89557196e4ffca11960d21b24b8cdab8a5b038a0f04355899f04da0524ba6839536764504a4297432ee23c84b03985734ee41bc0ca912922216d5e70b97291bae37b46629b57199a502cc21920f282e54b4a12942d30d24fec94e8e7b30a25c94a889bb9331262a4c7a9273336e35fcc1653c1a78269dab94c1c5078209b40a4923f30d65ca4d05835b073d432ed8d90cb14ca2964cf19b1b2e6259cc52e906714b6528c14981c507821aac4cf995f2e9a0e54d9d914114ca5214ba189af136a3c84bb891f92c0e5c0c91c904d226e6b740a3815322764d6438e9a272c825d1480a891f215e4e3a833ce17225a2f449ff8caf2846555cb0690d9260a32dc6388c5d27ee48a4db9940b2e9a610c8338dd7241e13f435585051cce365c4cf855917d2296c74191c71cae4b8c6629b5d3312674cc4b94751bc25744ca393e919de5b4497a87832362405495d92910e3a65c2865c4fd14cd42be3ca90aea0cf6c6c52c97312ce613f42828e6717a24ffc65794232aae583486c9305196e31c462e93f724526dcca05974d3086365c4cf855914b63a0c8e38e5733c6419c70b8a5d038a299491f92e31bda35fcc1690cb19de1e0c124825925766884b9497e32a820d6cd5750cba7ee32bcdba95d3219645529f2c2cb26b5432e5f48a5b195e35fc6c48d9f21966e349f29bad324e2ff45fd905d2d7a5eea833ca5b07821aac4cf974d072a6cec8a094852e8629740e28f212ee2419cb03904cace7298c26496732fd66c6cb98974d14b6678cabe84ef09ee0f0452e9911336b4f44d0599b4ace76c6cb398dd917a24ffc65794232aae583486c9305196e31c462e93f724526dcca059b1b2e625d34c21920f14c6267c52c855914b63a0c8e38e5733c6141427e957d09de13dc1e08f4314ba0714532923f27f233bc3c1824904b24aecd1097592a8266d482453f99c2e399c5e893f71bb2365c5f48a5b195e2964de999d3312e4de46f095d127ca2ff45fd93f9023a046ca0c952d28b65c946f69510ace713f453359b5b1da015489f5baf995e2f449ff94232aae583465b922936e6365cc168dd921b2502cc21920f36ea6ebc86e99b49e870f0453184c9133e1aac2ac974d12160e541c28393100a6cec8a094852e866d649a29449348a3d0cb3957318a02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32bcba68d7f19de4334a1195e931962f9cb0699333086483c53191c71b2e395c62e90c7133e4fb4ddc93cb3636298452c8a6324564a64abe925f1dfa63e292fca5f133e298c04684c921ca4124a9e92ef24be57cc79b8f3d02965124b8989792d5d4f2e9e5850109fa3a0c73393791bc2669c8698cc30d565df29e5ce571c2e37645e893ff195e5d346bf8cef219a508cd8d8a5931ea57a4c658be72c1a64ccc21920f24565b4c6cb90c737725064a968c5d27da298494c8a632afa13246f695112e4a4f2c77e82ed03065c7490191e921420ee41df82910512010466191912166434c9c493af334e37849d98f0507b65bc2782ce8330114f2e52f899f14c64394824953d37a2414c977925f27723cdc0a594492d5e1ac4d0e511194ce0744dab91ceaefb0714bbe53b3811a08dc1ba93b2a4576c6c9159b6314b948ae5328d971afe2f4452c98f52bd2632c5f38cef218e36246cf8dd927fe32bca11960d32666ee4ba690cd3086483c52f91c71cae3e3470b922b1d0644446f6941b2a5a4f2c27e8e67284a3c14a168de130d2649c9fd9bed2ef14f2e9e58a6309926c6c530848d21da073c19c808714ba608482682cb05864d247ba936ea1db2984d8d8a632afa58648f4829114b94f2e888922b14be63d45308a591f1a385c6cb8d7f17a257a4c658be719de431c6c48dd927fe32bca11960d32666ee4ba690cd3086483c8e38e571bda4f2c27e8e6723154f2e52c9b1b14c2298c94c957d00ae41249779137214e632c9e591ed232a4abc0d291e8a797297c5319b1b2532298402b8a592afa63d48249053214e4444915899f34fe4f2c848925ca2236c6c888829114b94446d8d8a6314c255f42828dd931ea632c52f8a591f1a385c9158e8331f2073c9dc80871bda365c6bf8bd12bd22f9c67790c71b12367c9ff8caf28465834c999bb9133e5d348669843241e60b48e38e5723d2061cb57814b22220f7473390eca2231324b0d982114b963e6d8d85052c3247a41488a5ca4576c6c280818523d20a4452e58cb94c66c6cc6598f524566c6c94c8a5f14c229645318a651f1a63e4bb990452c32385c6f68bd127fe32bcba68d7f19de43342648dd9238e395ca119111219e3174ceb8a5ca22313f482298f92c324444b698cef1afe365c6578cb72c1a64ccc21982d241e62e4b698f111e1e5614741829919de13dc7339425285a61a49fd929d1cf66144b929511336e43749398ccd198607140ad821d013e4eec2698216a457297cc7a9b1b14c22964531848d253201645328f8d2b0a0f0414c84c9245615644cf9ae526fa3d9ca4290672d664972833ca61133e52148338f7f039e021c7a8824522713dfe822961922713d9e2649a4509925f9cd8d8a6100b20f0414c90452532297c2468a5928923d9c207904d02a23dfcb5982ed2a825c54872953d010e6f440f58f511eaa09140d44f7f89925f9c2079b1b14c201641e0848d1ece297c14c922b133e29642ac9239208a4a6489f95331efe13dc277983108ea4a6c850971d21ca4124a9e9aaf010e07acab89a3f2d89632e53383dd36ae632ac7cc33931f14df65318a61209a0b2cd3993492d660bb4aa0956d1eea4394043937cb5cb297c52c8a651f1a1414bb9923f14b963d6d8d8a5b053263d4d728a633636299ca348a3914c2296c1e0904514be016452c9bdf2456700c89886b5133e052c9199ac504aa091cd909618b58b298402c83c1245615643c1929909926b1412b824909ee13bc0f797e3010e550489f98ed14b96b16a999773362a414ca4294e32c356c8604397e2a4574a642648a61091a6d54915546994b2298417583db14b60f042809469240563d6d728a673636298452d805914c613242468a59053263d4d90904507826b147979a25048a094cb0c80871ea241341619a730706690ad12db1b14c2296c14c9299358a0f0402c8a63099212349159ae514ce2964d8d8a6314be63d4d908f2f0a0a296c4cf9a25290a44e4b59925cb44b2964d8d8a6335ca299cc7a9b211e5e13bc5308a5b07824a64b6f8299358a0164264848d2fce6894bdc83832a823cc4d218087081e07acb0d8f55346d5ee652f8a6100b2123452c913f34e65ee47be8f7f209a108cc18905d035211d47b091c1285e04bc19886652b7948aebf592cd2a8269ca89cc559133e29841e0829900b21234bdc842103521aac38e86d924262972797d29914b629841e0829914be0164a998f2f2b0669fc7988187133e1564d5a91cb0de61b62d90ca593636298cd728a6714be63d452d8a61078251a4a429b3aa8d3298452d8059053213242469a6394be267c48588052e2a6d64a249a4523b95ede52f8a59298e4ee4ba09b392f6e5c2ac7ad58514b5538e14c8059091a05440d494e3291d6b965319b1b14c2296c02c848d35ca63d4d318a6314b6700c27e9468b1eb698c53183dd3636296c27e98caa3bb2984b2b91dcb4c72964d8d8a6334c663d4530848d14b60164d7258f5b60a298452d83c131e96b9614c9ae4b1eb700c19b8a5f133e29643c186b509fa6f44c7a9a7f2c4a6c82d31ca6114b60164531848d05326b9452f8a5b053207441ee8a63099229842469a6314be267c0e883dd14c2296c02c8a6309921234402890b07825c54dac9449348a44e424d922b23b944e652d829907ba2984dbd9ac5030e6ad4d7e961ab4c7) (ReplayFast.packedGroup 6 0x13249eb97cf2fb93f6e0e28a5f14b23e3470b92e30ab2267cdd79299122a35fc8e38d9737b24ee4d5a8ded2d5e630cb5f91751012166c2d18fdb21225eec99a9a3332396b9e6cb8d7f17a24ffc657942318ba433cb068cef326660b4ba6940d30866c6c52f8a591f1a385c97a92e3196e156494c89151cae14146f68a5d198a44b40e29bd9199a603cd5a8d892ba6630c8ba8d9f282e168ca9697bb324e6e34a88972535cd538ed8d947503064a64aca8a5ca8eb6c6c530947525ea538cae29bd323b9538e52c8a5f14c263642ac899f0f066ebca35927929c56f4e52c927914bd47765309299091a296cdef805907820a649669a7338122972a71ca61091a296cdef805907820a64a7191dd209a6f4ca6d5475a8ea6c6cdb18a5ca8eb29946cb8d7f19de2f449ff8caf28465834c99982d2e9a4334c218a593636297c2ac92f5133e6ebca3a95e9222224548e38e5710fe4b8c8708e17291e13f42808e8333822f9c86395d314ba484cb5f91751bda20242cd85a325624244abf91252f763f6cc8e9a332655523ed8d91e905222972ce0ca5914be15644cf8a61091a29740ad921333821aaca475475a2226c6c94c8a5b0532560c27e8a651bda51d45308a5b07820164b2b848d36064b347989a72a8eb33146cb8d7f19de2f449ff8caf28463174b069933305a5d3486698433636296cac28e6725ea4b8c7418a6107820164b2b8be9238e395c52c94751b12574c6cf941727466e34a889421284a50b4c3493fb253a39ecc28972533b2385c6fb9a632e063782d31ca6114b60f0402c958314be1234d31839522714e8e6578bd1219e32dc6668d7f14be298452c99a7324e434cdf593a2a2236c6c28291e90522297297ad2f514ce298c19b9b35b66a299a97ad2f53636444452c8a5f14c62984abe848d25325facdaa8255048e586489880872c895fae2ac8783133e1ad4b77805109926a4c0e797eb010e4bbc898814b03d63fb452e52f594b26c6c531911125ea5edc70b95e91bb26fa46cb8bd127fe32bcba68d7f19de4334a09920f25322984abe8a5f00a23c3482c848d238e395ca11899f370637b4d21818736aa06140c18aa72c32317474190e52a7a021c97790cf226e32dcb069933305a66dca0d952d2b5a5acc9a49b6907822f9c8638d891b3e649c6f08df72f625c94a0e915f1c0a6022db4cd7f14be395cdb49a7f075213f427b8245252a399c975937931da37846619918a693297c4cf8a592bd235fc5308bd12692590489f91ed078245745f390c71b1268c46f0941d22bd56b65308a6334866c6cabe961920a66e0c52f899f14b24bd4ad696112121457e52f8a590ab26f44d5a91752006457ad21cd971bb233bc5e893ff195e508c53184c936362984888957d25326a4cbf5960d3266296497a95e934860f045f390c737726fa46bf8d891b3e649c6f08efd37065edc70b974d219a504c90791c71cae3d1c741941d363629845319111253255f4d498efd348d507627e941c9e8f55f42808f4714b9690e52f9b1b14c2267c52c8559253244445319a43065e48bcb5982ed2a824bc4d5b90e52ae148bed21911137d237646cb8d7f19de2f449ff8caf28463174867960d326660b4cdb8cb714c2298cd8d92992afa296497a97b729d23a0cdc18e172e9a4334a09920f260a3c348e38e572b16480c82484fd09ee13bc94a8e6726f23784c938d9f1b126dd4c079833199a48fc6615a439cae2964d8d8a6322224bd4bdb8e171bb26fa46cb8bd127fe32bcba68d7f19de4334a09920f2532297c530899f1bda508cb069933305a66dca0d952d29d23a0c5329b8300a212348e3912f2d660bb4aa09053348e13f41c18e6734865094a24942d2e2a61a448d93fb253a39ecc2897252a22657c86f89af136a6a82d23ca6314c255f4d8d9a4714b955c6ab8922ea9d30bac2809202b707297cd8d8a61133e29642ac8a6322224bd4bdb92992afa014482c84c9091a1414dc194e9030e6d540c18aa72c324394a9e9ab5010e4bbcde894e52be645d4b1a90030db244dc1d2814b22be07acca09a7f23da0efc8ae964126920cbc195997d2e323e1c8c6594194be267c37991caa9d31414d8d91e905222972dc1c50514be267c94c957d07b60bacdc195c508b25eb44be897b240652bc23591e921ca54f41dc94e937a257ccb8a96af2892052cca057b794be3e3453252f59bb24444df48d9717a24ffc657974d1afe33bc8669413241e6c6c94c8a6114be0144785848d238e395ca118a5914b62fa41e0958525ea0a64aa896df1d0629946f68cb72c1a3cacc99912f305a3cc4e049541336e6c0c6619053283631748638ccd21a6267c6c499a71bc237dcbd897b71d06298c8e38e57360a399c8e157b7af6e385cb92985d030e48cc733918b244213f4d789ab52afd6176dbd8e6726f15ede14c9585072a560c0c397b6b6b3297c402899f36b1470e2828a3723856d5e6f6991ca223298c8888a6707ba0744dab985ca223444452f8a6309922964c7a977d029209b4d5c8a5caefb267c35a977d14b963d65318a6122226c6c52f98f5091a48ac52e82912fde4c542779730a45748e452c84c9226215644cf87830d6a052c52e86d9313e586c1ed9278b23b6ee4c8e589f9e261c74c4f511194c644445329b1b24566d8c52e522b94be63d452c8f8d1c2e48ac6ec8bd127fe)) (q (ReplayFast.packedGroup 6 0x1564d6b899f375e412ab9dd88314b958d6b1a8a5f24ce4c44a568a590f1e29742d3993514ca296c1e084fd0526156448a9ae92df613641ee973b257e43c482f95cb133e495ab1ad2672622297452f9969295a296abf6c7c537ad622e9068d96b82b297c2ac973738295c2e355970aa2af29642cc9156a4cf298cb7d8a5cb6f7413c2d09174a0536b5c4cf9028a68f2f4452c9927335e51949f5531189fa4c42bd8c6c71012260ab71d43d2dc56616cc297b0a56337b4a0d531194ba136452c91b126224ac49d88a5f268e41bc136954ea56348ec52e534794c66ca4c5358c58e2a1a2435398deb59b296452d95e917ce2f4465b95513129561652d892929754c4627e931114be46c452c958522621a0c8e79acd14c5561652c9585262246c452f89a70ab2631453187cb122a6ebc9a38a652562297c9889585318a29648d88a63296624542ac9a83134e6ebcd298a610f964d1cdbd91b114b2269c4bf926712fe296453296b314c624548d887cb134e1564c4597ed068a58d4801996d1f9d499e52d927720aa1a0cb1a9181031a43f4d9a5b7b9d062994b59988b36f60d148b6996d0d5663ac7e752b194b6173493b92b10d0658d436d85ed1faa63ac87c9267246213341a299bc9f9f1a0c7e78fd93051631698891ceab0b4c448d88a592b0a1e0cc629228ab0b4c446bf8bd127fe32bcba6942318ba5834a0691b114be269c52c855919de64ccb17958514c6375cd298915350663149078d971c2e29946f692e3282e5d6c9888a592362561453198c5366a0d0c1a0960f23015d6e7419b7b14b660ccbad94531b12367cd1686ab343948a68e78a62b6f74c4452c91b114c6694c53094b32d66297c48a8559350637b46bf8bd127fe32bcba6942318ba433cb06940d19de64ccb178dd7241e299497194171c2e365c65b988b36f66ad46388293260a4fdc661922936ea643ccd39a2cafdb5fb4c055585a622473ad0ed92731d65eeac62ca5914be15644d39baf122a4e6cc628a5914be24543e589a70ab24e6cb1a859b0d066872ab9cbd114b255ccc19958518e149ceb65927327765c64be753bba4e66fbc9dd531194be29642ac91b114ca4c4452e84fd24754c465319b1b36521f2c48a8a0733921a0cbaf9310a3d3250cd9d5b1b94be298ca5987cb122a281cce19828afdb0bacbf65699b3d6298ac05d7410f06602adbdc34106865864dbd5535a2ba54d48a6581d89fa6f6289dccaf227666ba88bd117258168fedf49a3f2dd546c68d8988314b951d650c932ca36346c452f94751472452452c91b1303a297ca3a8a390f3e5a64b3151b194be51d48a5947514be46c48a49b1b030a297414891e8a363297ca3a920d363614140c28a5d052247a2c0ed81d2b07620c52e581db03a51d49068a5eb03b6074c418a5cb03b607452d97a514b9607652c8a5f303a2454ac194750ab21e0c3fd8a392362552ca6e86b5133e50447f391691fee479c7f0898d108621048ae581db636298cc0e8a6725426c6c52c958314c6297ca3a981d07b6299c19b93730992296c2ac878330b613e40eb949722d61ad44cf90030dae052ca339921343e623c8de87fb2e2a5cdca629449209e6914d1a52a1b0b613e4a4b92a0a8cf519c20f9ab2b03b60745325453995e2f4462e90cf196e4c14dba581d94b2560c52f9475377e298cd8d848307b6296c94c82990a0229740ad9627038a607491f827128a6693c901846907765f24d339718ab076c6c52d958314be51d49f7920ca5e3211497853efb636561452d4f7388de105420d8f73089a4132ac1ca67096e13f40e89583030605fc1ee93eea8eb2984d8d929928ea70245339b35068643f4aa081832b157026e048a64a9bb297c2ac94dcb8136c6c5309c0925ea5714de99b6314b94bd6d8d9c0914be29647c68e1725ea4b8caf4947537d24c147858f091afe471c6cb8e5717a24ffc657974d284631748678cb72c1a5034c5f99c117ce60cc8b7982d33fe5bbc0c3818503062a9c741927919de6b9c7ed90c709fa36247338d9f324e6e348aa4fdbb6365bbc0c28e83154e060c0c38a5925ea51d4df48f0b1e1235fc5e893ff195e5d34a118c5d219e5834a0698bf1b2e32dc98299c1306645bcc1699ff17ce7024af48e5719de6b9c8638fdb14b945566f69154addf6c6c530848d14b2297ca3a80510ab2267c52e815b0522484c0d486ab2ddd6706a3a8f0b1e1235fc5e893ff195e5d34a11960d281a62fc52c9b1b14c2297c97a9c091f1a385c971805137d2416424691c71b2e395c14c9045078237b4ce0818503065864741953d20a65afcba09af5356a57ccc1684fd33fe399ca0b952d284a50b4c3493fb253a39ecc2897252a2266dc6eb923f14b95afe52c8a5f0ab2267cdd7891522ea5afcabf85a32d666aa482790f92b7a4092e04db1b14c251d4028929914b60f04b6f8f2b227e702452e5475a8ea620c52e547594ca297cd8d947502de267c52c8559030e4bd448a94e327ae45e41238255317a2974837905f30ad4f5ed8d8a5f14b2538c7c68e1725ea4b8c6bf8bd127fe32bcba6942328ea05bc62e90cf2c1a503465b81851d062a9c0c18187238e365c72b8cef3266610cc169ae714ba331489681c5199a603c6c495d31b3e3f6c27e82451cce37b4a0b952d284a50b4c3493fb253a39ecc2897252a22625cdc68dd7324e) (q (ReplayFast.packedGroup 6 0x65340ad9aaab76b31c49fb9bb525ae64ccb1794f514b2299c52f86ab133e1e3c2ac86d90e3655dcc8d995f2c52169c48a8a0d10fe64d4bf692573682198c8b3951ea9eb376490794f527b66a62defca5b052612340b7805937be056cbb899a125996b26d6490e8aa57297ca95958122962982ac0d52b0a023a0c8bf8a670a0a560470b8cef14be2f4452c8a651cce533ca9585050a02299452e9bd714b6446cabe936aa99f6b5c3c7914b0d5664f4a6795773236535489292f70e6e649481d91db0de64cd46ec8ded198a1d3466d9504a23745fc5338a5f14c621fcc92911b32796f5e8bf952b0a0a299452c8a5f37ae298c52e957d26d637b48e38e6722fe54ac282850114ca296452f8cc537ae3764ac08e571d06385c6778d7f17a24ffc5f3989522fe299ca9585050a02299452c8a5f2c226f5c5318a5d02de0a44246815b04c66684ba082691e76056c246961114ce44ccb1486bb0dfe1bec37191833052600c92e974514362864b0b899120264a5cacb8ac9226e4c6421389230596459cc5693ac9e774bdc38187070e0a3cecba298031126460cbdf91129e7712340b7829102b66684abe992d09ee13bc80992971e764d2c5649137084e465416591ed28c64134b339aab044e0c1417d8339073e68ec893589598e2555cc4a9b77367a3334c9996d52c5e3624ddb920f25624de4a968de1284a50b4c3493fb253a39ecc2897252a22380c70296d311c2654cc938d9f2296365a9b5c29326d648fcb5b54f59bb23624ddb8d9f256253d49bc5bd7ac22299c89985a7122a283443f93353006446cbdf920b0f7e22d4deb552baa562984ac0917f14ce297c52c96290ff626dc53294d9258a54ac8bf90732b4d4b16caf878f0ab24834355899f2cc655dca6a9125378228cc8e9871b2392052c8b392c514ba49f452d98c908c2062c22c8465031a43948b1977f237a40347f4843936bd49f653087fb226655ec3ea927cab4f297c530920d14cd54ae52f8a592a5615643c78a6522fe299cb14995f35ae1aac4cf95772b4e53548e9871b266e4b6452d91332c2260a48c194c51222459c813980330de493c51985a10b6246d4836875b27294cdea95917f14ce297c9068d971d0629946778d7f17a24ffccfc90d721b243349828c5d14ba560472b8e17238e4cdc5f4951318e24fdcc8a92d71cce64ccb178ded374235fcc1695d31afe60b452f8d891b3e40cc6629346a66f299c52f8a590d56535438d878f2aee267c2ac9ad732be58a48999611305264f48c194c5146624448b392c536824cdaa95ca5f22fe299452e98472a5655f4a63826d251a653aa95ca5b14b25844533913314c6169c48a8a0d10fe54ac99a96132fb24cdcaff8a331f6222cc45b951534aa493c8eb856136fa4c62cd7ca5f17a22964cd7984d3152519490695b0aa2729642ac878f14b6544cc6483c10142061c0bf96df2ee65504c618a6327ea45cc2d3928ea517399c8e39425251556068bf8a5f14ca56045338a090a0a140499a873736f5560652c8a5f2b0229948bf8a6714ba52b452d9baf14ca296452f8a5d2b0252d4abe90c9154a5adc94694c6a193297c52c8a5d2b0209b490e5baf94c26ebc864528d8292132494680873209560ebdd9583324e61246f0984d330a6354b9296e337b56dee5338a09266a1cd4cbf5583af766bc4c9397379bc254446fb972520ee6eaa988d57d27a1669651b99a4a9cf174ca735347a60a4d1ad4dd6e535365b8a864c7fb21914a269448a58a95b611cc6486ad2e5545fe52e917f295a28e4c41517fa2fe4c4452f8a592e6e2974b7d917f14b2297c98894ad09fe560c52e984714b6277c53198070f7e5844a8a913314c95cde3c79576a2ff296452f93112b0629948bf899f0ab22974ad396fb23a5531652f899f14b21e3ca629736a2ff297c9889583295a277c5328a5d09fe611c52d917f139e28ccb7d91d782de1b0c52c962914c6474c2d389150aaa1584aff9175298e1e2c95796a123ad45fea5684ff22fd409e8139ac922995fb62d390f92fd9408e811901922994a262d09288ae6f297c52c85590f1e5cdcdbd5b4994c60f7426c92bf36914a4e1d4827725256a16df6903aa95b296452f9311295a15643bf9a8528d62974b7d8a62b50b6a14a5686a72c6a4c4452f926714c2452453283e309f269c47e8945d09b22972a45d48b292a412a7e8ca590efe298c8e985a7122a59dc50699352c263f448f75a85ac6a4c44a568a5924ce298452f8a6514ba481c26c83dd350a13e4a2e8a63122a6ca4a0f9888b50b677c399877f290258a43fd86bf13a64244b1291d10eea5becdee8991350a298aa56ca5d09fa58d49338a612622297c52c94ad14ba58d452f926726222964cb48a5b2a066ebc53254ad8f1e1564b7d8a630b4e2454d948a0d295a64d4a1a95ff21ce48d452d91891fde1ab4ab59a5d209e441c2b286672e762992dd7d13314c21fecb08957b0faa5452a81d26714c22974cb48a5f14b229943fd84fd21915bfe7d996fea193296c530892f0ada4084a6c96ff9f765bfab47d68f20955cee53091972a7626ec96051d394c62454d2a515994b2217c883924f22b149f6d6b927cac6b13f48fa8a5ca4cf4c4452f8a5924ce2454b1a877f2cee474cb1a93112e76499c52e8a5f14b2299448a96fb35fe4324b0e950314b5474e2ac91d314be) (ReplayFast.packedGroup 6 0x299c906952b236245fc53389431d0629748968cef195e2f448398c5d219e32dc6628ccd301e4ffca11960d326635fc6c49b512e9a4334b179b991c2e297c4d38a590ab2661c2828e6714ca669c52c917f14ce54ac8d8907314ca50c452f99871cce13bc27b85051286297470b8c5d19de0a446f69833247e4114b0c92130d5650accdc58339afe29748968caf17a2433c65b8cc5199a603c6c48d9714c23a0c9ff94232c1a64ccda8974d219a58bcdcc91b114be296452d8be7306657a4869913b309a6e34958970114ce250c74192e310fe281ca889a6b2e4a087410f9a8724295c066ec8de1330a37dc8e3972520ee5c04b6496e4b34f6d74caf86ab31d666e4cd389b5135e6e349588ded268614144a18a5f0ab2245443f8a070f965b3cc2999c932fa28648b3909310da413a9a1cdd91bc266146fb91c72e4a4d0c83b9aa12dca5c029a1c91b268550ae3799014a42b41dc90a942ab30f54ac52e912d19de32bc5e8907318ba433c65b8cc5199a603c9ff94232c1a64cc6bf8d8936a25d34866962f373229648bf8a6723622994a18998736ba669cdc692b10d56297c2ac89a731d64c146388a611d06385c733943d05260f04d5a9a7f2bee52cc81d8dd91bda5cdaa1ecbd1219e32dc666980f27fe508cb0699331afe3624da8974d219a58bcdcc9b8d2562365c5338a5914b62f9cb8d95e91bc66614b929077287a6eac7018e052da64b8c4708dd91bda59d4dc0543d9afe297c5e88a59287a50fc6ec9b1f2f75661e52c917f14ce54ac8d8907314ca50c452e8a61330e5fdab64ce031c0a5b4cb6496e2b30f63240bf9986afef54ac52e912d19de32bc5e8907318ba433c65b8cc5199a603c9ff94232c1a64cc6bf8d8936a25d34866962f373229648bf8a6723622994a188d971b3e60cc89d9b8d2562296caf48be721a629842468291262a399c6f68e831c2e297c4d385592fee1aac9dc9ab5030605fcc61826704e25abc872868329ca6f441d29223272e45d4938859b0b263764ac154319286297c4d3855914c66c6c48a887f140e1f2ca1886830d625494936908ea5cb298c50392e4b7033784cc28df72e4a41dcb809bab37025b8a839d07302f609b4280825ca0e754ac52f917f14ce46c48398805146e6afad1fdbef347d41cea95907333c66d8c52e5073a0e66b34531952b04da0524bf1957d36aa5d647a0808704c63d6452e93d103ea07e4d0582952b664874c25923909de0b0c165842731da11ec88c935ab59b297ca9591b122fe299c4a18e8314ca385c1368cef1afe2f449ff8caf2e9a4334a1192e3140e0524d669b032aae46a4b068cb71b2e64ccc16962f14ba331489698472e526e2c666980f0a0a375c6c49841376e367cd149419324e66a2d66d52b236245fc5338943029229949718e831c2e09b46778d7f17a24ffc657974d219a508c5f39acd25ae64ccb1798f718e26db48c78d8936a26e6452e912d198a66bcdc6941933a2141427b84ef354e66a4923986b35765d64abe9b5506b20d7404398ed27a256cc826923927c9674652e92e31d06399c70b8ded2a225c9483b9bab1bee37846eb957d33a163dedb18a5ca353250c3559b32ae03652cb808505235166a69718dd71bc266a46f697251bee41dca1550738a0241caa95ca5914be54acc7b8a6122fe299c53291bf14ba2964a9585d314b60a4c2ed8a5f12165c2c3c7855922ae63dc53087f9232e45fc533906914ca223c8a58f3f0d8667342d097cd0cc619847f78fe122ce679a8dfca372bb967363c7956b14c224943fc9107339a46fc57087d52246412c3409286ae172994a9598f714c2297c52e917f14ce2964b858a61124a1fe42ed85d729ce141428090912d6a49747d887d535de3e4ab85ca372bb96bbe41491beb1ef54ac52c98f735de1e3cb855aefb1ee29748bf8a672a5629944478a5914be242cc968a37100a3e3447e8a5b0782611c1c9839535de4dac8298737299244dc45d94a930da01549888a62a6d7297c8bf8a672a5629645328a3714ba3e34848936b2b256bbe4858f8d14b60f04828854f0d826bbc85394a901424c44824948735fe55d2c7bd17f2a56299452c85db0bae63dc52f8a6720d229642ac878f121628dc40290912b0e657cdac9c15376226bc2d0916720624e62c7bca592a56175c2ed917f14ce29742e98a3714be4244ac9936b94b655f49b5559394ce298cac987bf31ed5fb6bf6904eaa5754aca42917f14ce297c52c8943129e2534cfc8a6114ba646c52e8a5f33f229848bf8a672a562964532973d14b6452cc23591b8f1e1aac8a5920d2aee646c892814b1f7e297c52c878f2aee267c2ac8a610ff626dc93b928922b26b2492b4fbf94b60a4cc64962704c211642328a6523a6458c7df920308620eecb8c59f9a2fe299ca9591c71cce250c72b8b0f290a385c6778d7f14be2f449ff8a5914ca5cf452d8be907822974cfc8a5d2a56296452f917f14ce2994b9e8a5b238e250c72b8b0f290a385c5e895c51d066f7c63895570f1e156498286ab133e4834da38d9737fa55f49b55bfd99de35fc5e893ff21ae43648668be914ce297c52c8a631bae474c9719bed37fa6d84a0993f33266483cdd09b56b3f33174cfc878f0ab24c14355899f21ae55dcc8d86d9224a43648e9871d02964334abe94e91d0648346f68d97376a296c149848d2342)))) (q (q (ReplayFast.packedGroup 6 0x471c73c5a65b0a25a2cd3250999cae4262d32d42d21466992d07d511284a5c94a1698512146683a84cdac3352a426486a9c11238e428aa3ac3dd21e1618edf79beb30c5631e3c198c6a207385cb928ded220545ee957879f298d56467dc96feac17233446496a12c156b7e4cc9adeb7cb41dcdf2590d9bb2641a976d41b223a4bb486a990d238e39e2811ca631196408cac85adfa1b66b7c8275103b0a237dc85196e525da557c86a8e7932193e56976990d21a93e666f69892b6e76eccdb958b394c63ee47dd99c7316662d2df2d42937c9627e7858f0f313d3e7e7cf8f991f294c56245829526296a4677e9a90b6d76d4cd989b6aa7fb39f49fe511d9cfa4472952ce7d2549668e73d93fca14739ec88e529ba536428aa0dce5d1cd1510e72d9442b6a3362cda8590d9d06643284cce83213150b6741942ca5db3a0c97659ffb3fe506ac49d8932835483e907941aa82f67fca0b52d7b126505aa0cd89328316456c8a92d6b1336264cd15183b132378ac93d9271bc53c867908a60ad4b3c4cb525637900e58da7cecf9f1f394a4e2779292b25b0764c96506b926641aacfac50533e967f6a0599fcac4b64ccd6999fcad2f176cb4b59df93f228644fb558fab1e5c92b4bc54d24365a5ac1ac87b306962d6c5a8a62af0b58acbc25483a9064132973d2e714cd581e7849606acef6ee4ddb8d9736663602a95c2f937295a3e899968eac534ba418f52f98e2e1c6c97c592591166492aa8d5512aad65eea24997aafdb2454bf655ddb2f257728d8c5590f1e267c3559b46a8d7299c51b98aab34b250ccd2517fa2fe071452e517f94ca45fc533946b14be29648d896292a561ccc3bf8a392cee29843fd86bf2c3a5204cef89b723a25524b12894f14ba42448c189910eea1664a658799220644dc8bd89fd28e945ee530917b245a54ec85390a4acef2964a9591b128d645fc533961d14b60f0452f9677147255f43bf87330d7e297483696250eea588cc96931120a25eac82490a7014252a2988c94f078242448c1905329964d74988506da36245fca35952b14be299c51c8a590efe1ccc35f906d0baa296497b9105327941b652f952b28d645fc5338a3923621ccc99a89fd14b21afc97b89b5135e1dfc3ba87990dd641b42ac899f0dc21d449cd535d80aa4d72b11c6bf0e6628e43bf96250eea5214b0e8a5b226253544cf814b0dd66ef4d049a7f20a62254a65825926ba588cb0251058ab2267c88986810dce1b82b3bca670e6628e452c8a63141a169cb3b926b10fe4cd4aff90912c4a22dca6551b1a2fe299ca95946b14be46c44a1910514ca46c48bf8a672a5651ac51c894314be265cbd89abf1006466499a8a59240e5accb018a6133866efc52e953309de13dccda5bbf928628e435f92f7136a26bc9038a61357e200cb59995f22626efc2ac87832ba2052cb159252ac0727e44a18a390d7e4bdc4da89af132e5ec4d5f88032332296c2e8879f2c066004928951d2982248c83187012976659ca8b904f0cfe65faddfc683226151ae5328a592a5651ac8bf8a6714be6efc53095c5380551ae8bf8a672a5628e452e946b2f4a299452c952b318a46c48bf8a6714be685c53099df2ed6297c52c917f14ce54ac39986a70ab21dfc2ea88950b326d2ca4f939b0f42246c4889bcb13fa2864b83546b94b2296cc6291b122fe299cb0e952aab1f41d4a885a17aa5663148d8917f14be685cac795c514b21dfc2ac946b0d4e69c41e082eb14ce2994c578fd0ab1f685c17583c1315e298ad0bd8c514b254ac52d91b122fe587453358af8a02480acd6d9ad14bd670e52f8a6714c6245443f92e50f96281cce1899728b25c4439c88b5305262bcd0b58c5b18a29848bf8a6714be481ca9558c594ca54ac3538a5914be1e0cc62917f14ce563ccf5871931be1a0cd8d558f8a02563c1759532ab1f29648bf8a672a56297c532958f14b2297c8bf8a672a561e0cc628a6514b617443cf925133d614041759203338e4f3c827558f94b61a9c3c198c514c215b4b76958f125e513488387d126ee485c34186e731bd4f3e51c9611279e65748c188030f9e51eacf5ca6310fe281ccf5544d94b617442b6944d125e464c2d9948aaa572994a9591b1330e297c8bf8a6723d2461c8bf99872a5641cc530850114ce296452f890b236215647c691f72862296ca24972733222972b93c3352e4d461ea9591b1330e45fc8c38a66b30f2974cc385012a5655cca8399e2aae745fca9591b12ae6299452e907314b2694c53199870a024b6452d892f14ce297ca269a5314c614044d3855912861fec355995f20d6598cde098eb145655f4912916d2bee55a4341895912aa53fc50c92771fc66d7aab9cded1afe54ac52e912d19de32bc5e8907318ba433c65b8cc5199a603c6c499870a0255cc89d9833334e31c4532917f14c244b462e93050a024b6470b8a592362297c4d385590d5663ac6578d7f2e36378c6fb8bd1219e32dc666980f1b124ffca11960d32666d44dc699852e9a4334b179b9925625c9483b8a5914b657a45f38d972362299c733943d358e5b8c7338a671afe297c5e88a59122a4b8c50387cb29666724b72897b2f76652cdf056e39bb25b8ca1d994b30ce50a472e8e691cfa4ff4b409b00b06754ac8398a65236245fc533943114b1669ecc38a5d0a02541acc3ca5f22fe) (q (ReplayFast.packedGroup 6 0x5f4c7c68cef17a664cc9fb982d3742505c8ec9bc3350a5084c9382eb24865bd2c93cbe727d663548c199271bee6144945920928763764b9089032f1655143df87cf30de2834a69575da082297453383db2afa12049cd9b0736165f4cb07975ca1e3604c92681dd09b20fb4cc98a63257e43c452f899f1ea66f9c8d397df260e0d0c1a0960f36fe62c4233846b2aba53b4a979341353e590418590fd2a8a5662926ca5d038a2994b3d8a5f133e3d4c81d904114ce594c17598131c2e365c52e931518ba4344d7b8c7136ee37b4c7e86ab260a6b3c5318dd734aa474c50690f92b9a244c487930717a6634caff924d23da4fdcbdd986f14b62f9cde3905f20d65284a05984319de52acbc7998f33a6625ca88972520ee0f6ce028e67198a297421b843329da5464aae939f27d6102cc858e572c4570169a095f5143261948e490b5135e4b4c88587450db96b3e1759813262a6b3cd4883352c1e0f6ce0294af316229c4269931529da0f6c7cf956528de0564bd690e4b16309acc584f9f94e208ac1ba8f9eb05f5becaf5ca63141a494acf9c99f14ca24a4ae0909133e616ccaf5554ba0a64e0484895c114b5632652e8a65208226dcc6481dd09b20fb4aa58a5d31920fb426c81dd14ca4104c179587214960be53190f124a6297aaa5d99314c64afc8788a5f2a96267cc69982f234d63264db8a652082299cb2998c91566076c0ec96c12082299cb2981d325ce5e7c8208a3707b659ec240957d14be54fc82897ad2ed657744cf89b70d5615b4a7e906b33e64674c3787d1381d577652d9b07078201549cd820329515e7e5318a0d24a6297ab60d6c105d6604c98a86ab32ee5e7c78097ad031a0c3c18695dd2d36297c840899f0db21c741ed9c05268253b4b58923904d66f52b60ca63141a5b0452f58c994ca41045339653136e6324b3d89b720820bac98a8a650d560eacac39813249a5394bcf9a9114b60cd418683012c1e15b4dbe870d22fa1c7483883db380a47149a095b91f02548ac64ca63141a63245338a63141a494c52f58c994be5b064cf8f5334aa634cc17d5cd30de441c92687d1305e296aac3c9b7146e6cb41ed957d14be561cb6082932702583cc64930b2fa65ebcdc49b07209261dc90256c1929a26dc4cf98cf14b615b4ae090912b52414c2d996c12c1e6df2820d04114ba638c530904129b24954532967b14c22974b7d8a630d56296c8f9892f0ada13640ee9475136e0f74a4692bf33ba297aaeed7410efa097acaace671cae471ccaa54d994ba4104a6c95dd208229745328a6710fe5284137921ca9b3638c52d5a4b94ce20544079a4aabbb577492a8a60abbb2994aee94d914bd577682095dd14ca298c52e90412cf629844db86ab0ada24bcabd93750fa2413c2d8826f31c65e5493793bd2631577652d98e314b9410652e904123e95996b4c8bd2a0834104530920d14bd6556c289954a94352845335b45a7f6471c8515041a08206340c5981d14b94106533846514ca297c8208a5d133e29845328a6708ca11840c5818d136e0eacb1d90e5111e28dcda29665319e296c4a693812bba583cbc899c2a08329843fd94d9136e298cd2a8a0d10fe4c1cc6991ed208152863998a3929425d24cab5a4baf7e6272da2d67b14ce298440889b70d5641acda2856d349653f4973919d14bd548ea919b0cb21b57e4bef9a54b50b5444d42990cadeb4394b7a5bf397ce296c6628a5d320e6fccde754f7a9ee5704530856d124a223c3fc95a9209616cccf995e1224655acbe597412171692e39a8a610e6e15b4d259a8114bd58568539614aa2f5e3cddc9a94a9775e3cddb9a95aa5a5444d4a565fb386330ad4ad72534cb399c8e39a64a20b66dc8824f99b7863e64c869a94a8df55949a0815328dd5116045944526be5d04b2f551d8be645b2d25da4b14c1457653285b124d24572c98d931293964aea9f992ab7273174dc954158e325052c00c26f2d49494e4cf8f532bf157468389870b31f331452e911d331d57e6afc8a62b36b537c5e99556a607296c5f495ab20595f2e34397cab1472984b61856d2e86628c98151b7ac9e4e6ab02c6ab133e0f74b028984a10b375cddb91d91bae298ca889407210a46daa7bc5570e3253dcd2c5bbfb3766d6ace1c26f038a4424b5290f2ac07052c8b65605ae864e6a882cf99320e44129cdd6bb277d4416cc29a94a6235464836980eac47641cb11506daaae31c49f9906ca07f08bc5384f779eee40fad45da8b35b9588e6fb98512dca4a2a836d30531f5429653381dd23fd618e37397dab4b3155cd2c55f9920657e2a85d50b3786618cc4c522da4b6296acbdd39332f657fae08d90730c65f92e0aca5f100a242ce0a511db6a631c462e9305337663eac42c22f347d5246980949131095e4eb07921cb72348f4a385861b0c26e42952d74530054ff6c0799d2a83750a4a0d93fd21aa4fec95291c71cf15ef6bde9792a807420ca0158fdb69a500ac4fdb6b36993c3e0a38f0f1e1648e4c4f5b5bb766663cdad98fcb0c36fbcdf49860b7cb5c94ca59be4b21b5444cc292e33219649ec9399851bee42c2a21c55327054d761e0935cab435444d4a4fe59fca5682d07d52d341d6a56a96972534c947c652d864d23e16496c928a66afcb6e6cde7532587fe10449925419a8325f94c494ff59fea6a54a21911d1f2a) (ReplayFast.packedGroup 6 0x297c40188092f7e29948209653133e3d4c35592e722026cdc52f88050ff6493440188092f7e5acc82086ab2a66296cc648cef0efa5f44da1978d21ee444c3409862b19359ec62e90d135ee31c4dbb98fd260a6cdc52f880520825acca998be733766f1ca0587fb3086493453296531c2e267c7a9903b1b2e37b4cc799d33192395c6bf91d925ae54b4caa97252a22625cde18dd91b5a5eec506881b103a534a880ca6334aa28344138913121e5c1cdf38a1b3052472434086daa57f299c0ee84d93326298ca3a90f937ce60a482a868107ba4afc88091a715f2209c8b6974136fe3c5c88658c9b66e297c3fd880514ca399c92691c71c2e267c7a9903b2e556cde52e91f514ca59ec52f899f1ea640ec52e9b3709b263247338c5d21a26bdc6389b77198a37b482098fd260a48346cb96fb238e6ba45318dd72bd6474ccf88e1717a644b49fb9bc731f6502cc21978f3032395ca9694252eba33bc51c982f37126c1cb02575d9c2e603cddc95112e4a61448518f951cf25d74aaf5b37b192399cb3d8c5d21a26bdc6389b77198a29746f68a6531fa4c145339b371c2e297c4cf8f53241a40ec6cb91c726066324d9b8a5f14ce42dc4da89af2e8629944cf8e172082594c52e86ab0756539419c91ff290a0f8494189832a825dcc51c920314b62f9c7f291ed14ca36ac6d697bb2a5621cc2d89745267623747f88fef236a4724aaa552b9b5654accf84fe594ca267c7a9903b1fca395cb3d899f1ea6299c9068d9718ba4344d7b8c7136ee33bcc99998f33a66cf4c218a65207637b4a0b952d32aa5c94a889bc31afe47628ffca5d038a6cdc82083ab29ca0ce473398c914be471c533967b241a365c532899f1ea640ec70b8c5d21a26bdc6389b7714ba37b498291ff1e123c2cdf49b89305e33bcd9e9933317e5114aa08d7f2e564154c168e57282e54b4caa97252a226f0ccdb91d91bb26e849fb8bd30ab244acb4751ff94ce632452f90b72e8629748208e67366e5dc41d594e50672471c532899f1ea640ec70b96530d5647fc1769541157a5cac9da974521e21df43998a39305e51dc52d9b070526413491c944702764e2c1828417048e4c9c1a7955903fa6de2878d1ff19de43c48208d7f14ce59ecc648a5f241a365c62e90d135ee31c4dbb9933305a63f4a06984305da399cd9b8e1714ca267c7a9903b238e5cac9da97450756539419c9541216e5d0c52e97712ca65964d6e9447086e416cb68808b33e261bcc74902717ce42042ac90f326bd43c68788a5aa607375c8e98bd3225a4fdcde398fb2816610cbc7972b1cae54b4caa97252a226ee4dd0998919de60bc9815555aaaa6c3a7f2d1c71cce5caaa22cf0914ce59ec9068f0b18ba4344d7b9b3d317e31c4dbb993320826fa46cb8a65133e3d4c81d8e171bda54cc5f3998f33a6505ca228a65133e3d4c81d8e67238e385cb9554459cae54b4caa97252a226f0c6bf91d8acb3395c532903b1bda590417b914d1b5643e4a0b8dd92a5a66dcb2c53b5b66e41041d594e53192297c533967b216e5d0c4cf8f531c2e29749cd92cb360e0a4cc178be719de4ed2b95d67b18ba4344d7b8c7136ee63f46bf940d14ce48346cb8a5d1bda29943559305379a5cacc0c8cef17a63764c9993f7308660b4dd0978f312e4764a88972520ee5094a1690d527f6428cca596e51bee69bcdf951ffb1926cdc52f8a672cf648346cb90b72e86267c7a98e1714ca4104b298c5d21a26bdc6389b7714ba63f498295332406296c5f399bb378e502cc21982f19de663c8ff8a5d3192299c52f9041366e54cc52d982f2956480c8f69813075642dcba1899f1ea62994b2993150d1a28244a194452e8a3f94b209add080e53b4205939ea88b6324d9b8a5f14ce42dcba18a5d20824e6c4cf905b30de480c8f690412a66296c1d58f5314ca594c52e86ab0d1a54a4b958a0912861f1ca22895d1e723d1480f94d72d0e4d449d4915b0b6665dc83889d720a25ea28ffd3b52e8a47fc72b99d323da299481d8ded05f257d46d590f9282e376492951ffb5ba10dc8ff9238a4a754b4ddc9658a76b2974b5d939b23ff67c4ca8905b31d13f968ad8fe512b960beda18a392a8d63a672b8c5d21a26bdc6389b7731fa4c14cdd9bc72816299c90698431b2e299481d8cc514ba37b4cc799d3282e54b4caa97252a22625cde18dd932165fb4c74575dadca37dcc838d7f23b16cde532904114ce594cc6486ab146e297c4cf9b37216e48cc4a789af136a67ccdb290f114b56d965339069146e1cccb3f92e7369643fcdb28a72a1e369bc52e59f394ca57ac1d5894f20d2267c51b86ab2b823e34ad499f32f7e6d9c7e68a1914e64724aaa910b20de1b7436c874b21026c3c32e935eb1932974820931514ca1aac1758481319243c452e8a652eba077426c83ed14be60bc8ff93b5099a494abaed8c91b2e41042408a5d14ca299cb298a5f07b65d744cf8a670d1a2824a3595df12861cd439b974528f6267c82d9b0730de5704b4e547ba7366e24ae097bf28f61f04b2e575dabd6071452e904114ca6cb453396532afa5d74ba29bb12a96583ccf98a5b360e0a4c98597af20926e24b23904caebb395c5328a5d07b64104d96967b133e3d4c81d8a67146e594c7338c5d21a26bdc6389b77198a37b4c7e93052d765464cf88d7f281a504cbae9b892f5a))) (q (ReplayFast.packedGroup 6 0x1afc51c95af14b60f0452f8809235a69fcae68a6334aa2834935995732c2659482c8a5d12da1674dee9b07116e48e4b5598650ece3f1ad9fdb3f14ba2994533900d2ca657e452f88051c2e1fec6cb967b19de37b4bfe8c7135f65ddc9aa817532ee298c6eb8a0d25c6634ca048e672f76471cb978e571afe4334a099a0f336e60b4c999b772aae2f4c8e998070aaa206c9c15b3fb67e296aad7dbcd14ce4034b298a390d7e587452e8a5f10062024ad78b01100a403498a97fd325a5714b59827507565404d3f9a91066a58ec94996b7007256ccacd95bb2546593418582ff069e0d1c1a996b126b6656c8269485254a6e52ad7d5af14c55cceddc9a0eae5f298cc0c8a66abf329745328a6714be5dcc531900d2ffa09d4b2995f914725cbcb999721290a5d14ae296bb2ede6c1cdc493bf2e8642daafcd5f91c2e299c52f9773201a594cb3d8d7f2ffa6becc0a8e5734de37b46388a6319de299c50698d325c6375c5f39b5328124334dbb99332c5e5eec53391c7261642dabb7c94d14c62834bb794c3294a43e4d2a90812bfe573489054c3929a1afcba494c321dd61b66389409219a299caab9b77326658bc98590b6b02b297cbb98a633032299aafcca67201a594c52f977314c6283451b95f92e426ec4c0a967f0d7e5cccc7094c311666f74cb2581594ce297cbb98a63141a57e482c900d146e594cb909bb12f166c1c91c8a5b05260f04bfe95c5120609d4b3d97770d86578cc0a81d3059a0f7c973986d2c9e5594d6e986514360804ba194a92ff2472c85399ed1322266c387900b1faa43fc8d25bb194c6240c5338a0d2a8a25343df9bb1116a68babb9ca67201a5ff413a83ab2ee6299c8068a652ca65ff451b95c52afa50dc3999a9725ce410c52d95c72702665abb9d4e5066a0ce4b5b921d2b8a64b4bb9982f14b5410e39986bf146e41ac3cf90430bce426cdb39c00a86f55f4c9695c5262a4a4c53283ab04ea5ddc9aa98150d865adc872953f14b66c2ca1b808504c269ecbff820903ee5804791820526c65ac40cb81932aca4d64d06904d2e86697a985c9b71b2e399cc16930aa01b2974bfe900d2af60d041a196b7066e298c532967b2bda298413a99130ff6297aabdd00d2c7a2972c89c6bf14c226dc0ee998104ca296c957856d322624bcabd976f2b1a61ec7ef87d52ac61dbc3b2978d09b23fcca3a8754abdb57b452e5823893e66caaf6d00d2ffa07749aa95ed3046298480697fd03ba4954b3d996b14b645ec3559afb136e6804aa99268b04743f426c9822a4d3298452d856d14ca24bca4685b124d2679a8a9ca5b0f3e61ea806ca5d038a4032985d9b7341d40365328a5d14ce29844db97fd04ea403452d95e3261628e40bd91ab14bd408653087fb136e4994810500dacf61aac52e8a6714c226dcbfe82750ada24bc8bd926514be40343fd91532a761f54a9c873314726fe4985817b290247444a79749105e487ca5898e6aa7359ec53089b70ada1aacbfe917b24ca24bc80685b120b61feca9c927504ea6becbbb9355308e5bfc8e5961f263245c432c9a552fe60eac9519a89032e5feadfcca61125e299cb3d89b737f2299c51c8733141a21fc99a97212e9246eadfcca6337f261ec8fe9749340d49d64a189b7240e6bec93a5a0faf1e683abfeca5d23ea5ff452e904114be59ec38a95a52df6375c53191c70d56550cd38974f14b6077413092af30f2365c62e90d135ee33bcd9e8c7136ee64cc5f3998f2e8e15448d88bd3243a267c733930514ca37b46bf91d925c66064ddb9bf32f1e395ca888df728426764a1298512ca229740c6818b303959468518f951cf2557cb728e17146e6cec9199650affb5ff4733967b18ba4344d7b8c7136ee331452e90410e2a41749828a651bda4b8c52f9a71236255dcad28cef17a61544d9e993327ee6e84ba39559241a365cce998d11c2e4e9c1498be725a6385c8e38a6525c65caa969ce571afe476496b952d32aa5c94a889bc331326fbca8c93eaa74f410452e8a5f34e2676ac68d20d14c2267c3558805367663448e5948537126c1cba1977120995566b3d8c5d21a26bdc8208a5f34e233bcd9e8c7136ee64cc98291b117a64fdcdd097470e2a56942a88a5d0d56550c90e95772ffa2994971887f1bda28347338cc520ba5564d969519274e06340e9953f2ace4b4c9f1907104024adc85a9614a74f4e9caf192af14b62f9cc3c93eb205a365cda8990b25ae634470b9acf1bae625ca88972520ee606472b9851366e4a2ac68c87f141a20144818a37125223f4b9085e12b52634484895450f7e1d04dd888b5115d556682087152b4a1544abb87890f2221fc5068a612ab266acd2597bf2a2a4b9cb839bdd143622cc45a99ceaffb298c82087150d56297caa197fd2b49556682091b10d56550c38a95a521024a8c1d59559010a69c490e899f20ba29844db920d2eea58fc232818d03161184b0781d321ca58ec82b9791319e43cca7b8a5ab72b5aecdca9485344556964cf95a4b6930774da45b37adca37dc6bf9c10a08329745329041366e297c4cf8f53100a4afcd9b8a5f1012200c402899f1ea65acc52e8a6520821aacb2997bf22021364cc98a6334aa283487c95cd104e244c4879be72bfe46b4d8990913052296c889868120d641c47fc86db261e55943c48749239210e49d25101b66e) (q (ReplayFast.packedGroup 6 0x4204ad287150e366d0cbfe85010a0a1aac27e8a67133e48cc532906b100a223ccf99b38b687385cbfe850109fa299c3558505133e48ccda18cef18e231748689305200a63f4da68a650e3240ec9068d971bb262ac72b8ded17a64fdcc8a9933212a610cbc7952d34ca5c94a889ba137715f4635597d0a373571cafc57d1b002298cabe97d12372296cae395f914b96a96c079104b7db63f48669bec9f9b5d247e65bedb6ee64ccb179105260a6e828dcd7fd09fa299c53297d114c60eac282850114be267c91991b922661e3c2ac96112e7a64f4c9b911f8d02447c37386e0a37346e45315105b05a471c73391d9220a6fb47cc57d194c6299452f97fd09fa299c280850518ba267c7a997d114b62fa4d529761111e2254d888e172396497484885512b4a1bbca6a8cef04925a54db254d59afe59ec63890d135ee63f4da6930533766454a0697fd09fa299c2808a5f241a365c2828a653156395c6f6993330866e848825aa5afa2296c5f4967b18ba4344d7b8a5f133e3d4cbfe85010a0a13f45339233241a4c146bf980114c62994c55957d1cae37b463890691c2e6a94677825904921cccdb295e529aa6b5cb15814b28f22974375938125ee666ca4294cb26ba4812d52d8fd369a3174cdd9915281a365cc99984337424412db2ca630756023c9b150699afe59ec6388c5d21a26bdcc7e9b4d260a66ecc8a940d14be5ff4280850509fa299c4cf9233241a365c6ec8a653156395c6f6880520d26ce48a0894f135e26d4db29aa519de64cc9619843241e5444a109a6533b237dce08878f382a5a5ccbc90912f7e4b1ae08d5ab14c60eac6ec967b18e22f4cd4c91d9320e7044df7965f20595f4662e8a6514be5ff427e8a670a021414b3d8c712fa24fdc5e99ad722665cf4c9e57d1acf65ff428084fd14ce297c282899f24666d0c6778c7118ba4344d7b98fd369a3d4c9068d97260a35fc53298ab1cae37b4c8a940d3266610cbe8888f1c2e6e8488257d1affa140427e8a6714be14144cf9233368633bc6bf97d1133e5ff42809141135e550abe8ce172cf631c462e90d135ee63f4da69305322a503452f899f1ea65ff427e8a670a0248346cb850514ca62ac72b8ded3266610cdd09104b687267cda197d10efa5e34340911f2fb61b9c8cf5105b05a37648e38e6737724412961cc5d21a24014da699bb322a64ccdd09bb8aa872014bfe84fd14ce267c280850524ba253c532906b24665704ad499f321225efc7e69543258562ae5339abf3156202440197beb0035ff427e8a670a02297c9068a60a6c34d8c9b0835f06ba5ac4cad5a959c2e6a529f5cbe7198a2974b3d930518ba31c45e993eb30026542afcd38127a1563ebc799b7352944168ec920f220a54b4df4958f34c95ff652e97fd04ea57e4d74834106865adc0ee8265052a667c52d98b1066e298c53299812cf6608c35f900d09b2297ccf2995907ba682c9e898132b3653b4853956520e21c24af3974335ba0c2c98392dd0e2a6d229bdd82929496ba6d748a5cb11741b4c549989376e5444b92985121463e5473c955f2dca37dcc83988b23b16ba6b1e95f8b30357e480697fd30461e7c52e92af03ba656452d95c704ea66040ba90fd07826e24d839ae909b24c541ee93bf209a4dec23d99990142667cd05998ab04757e40e898232bf25ff413a99b33669608e5329823286e515c52e543794ca57e480697fd14c650dc52e582394ba299480695f92ffa09d4c1181dd32d64d54d7d82612956296c14a943714c6283452f990d20b2594cab794e4a8af57e4bfe8275304640340ee996b26aa6beca1b82612956296c14a8a5f28ae57e43558a0d201a5ff413a8a371206594ccba803b0bca1784a8a909107ba3ec4aa292f72c265904ba1912133de6b72a2bd4e5074e6564ab7945733de12bca0092e92d1a701aab7c3a732b2077426c83dd33de55bc974939b085e543416693d0aca707743559653146e24a4c7085e50bc2424426c945707ba4bdcba1939b2a1a682cd2093d0a86f594ccc98a3714be2014a1b55f9acf657e4a98905d1f6a299c80697fd18e229946f6965337e22fa4da998fd2b5e1ccc51c9bcd14ba395c7339b07371257148e397dd20ea297cd3f8a631bae283493599572e426ddc4a697730ff6201440498291afe365c70b9bdd281a504cd0788b7336e5e14c168bd32b6a6f1abb9ca652b5e57e482e9bf1201a2974d839b89209a299cb299a7f14c66584bb897432ffa297cae29bbcb4ff4034df88a5d14be296c1e09a7f2ee556be52e9bf134de296adf8ca67201a2994bfe9bf12b5e5714c178a5eb7e359ec63895f914ce2994a048a5d201a594c6f697fd04ea33bc90e9afb26aa1b0c0ba9bf114be1fec40288031012365c70b99772a2a298c6eb98070b3a4b8c6bf8bd3238e399c866955736ee64ccb17982d300a299c40188092f7e250cc6b98ab200e40044b890b4b00b395cd0799b71b5a207440d9804b7e359ecafc8a6714ca2974bfe9afb201a594c6f69bf120ba6cfc5318dd725c6297c8e39bb11c2e601c5e98d7f30da299c52e9b3f3032298ac36ce571cce33bc52e986d34de2f9ac36cc7136a66ddcc999b31367a58bc6629a0f30da6edcdf79310b00f298cc0391332c221efca8a5bb194c6299c51b9bb12e425e2ad9fd77314bd57e6afc8a67201a59ec5329653367e) (ReplayFast.packedGroup 6 0x417cd0490db0b3a6f7438888b70ece4c827a9c50514ce299443f9721324a52149068d97133e4c146eb8c7136a66ddca048cc514ba4b8c50698ab1cae37b462e8f53228266ecde38e172816610cbc7952d34ca5c94a8892c3377233bc85f9a712cc946e653297fd09fa6d0c90585050a02297cc55980114ba6c1cdc4923914b6299c43f9721141a46e4a1a86ab133e64945e98f53290a24548d8878f2fda534ca2484c92df950d6bfe84fd14ce1404b3d8a5f241a2994da18c7124162fa4da99b772b6a4c14de394092816610c282887f2e426494a428d97286a62acc008a5d360e6e2452d95ab198a4b8c50691c71cae37b473384f709de317481690bf33a6450470b9b9d19de1ccc97f926b2ace286cb5d90611f3235fc8ec5b9db73a642c96b952d34ca35fca8551b9aafa46e28a0c99f1ea6141435592332472299443f8a0d100a4504ba1977127366b7482697452c9e590482e97bf21f215449c695a511e61bbca44520ba4165ff427e8a672cf614142808a5f14ca6d0c835887f2e7a2534b908a0d0d5648344cf94352a3e2994da192e31bda5ff427e8a6710fe297cb3d850522664254dd88e170a0262ac72b8dd717a64ffcaab94a119de6cf46389b7732664834c21978f2a5a6994b9295111b2e482cb9e948514ba6004ba296bb21be581cbee50dfb36e35fcc16551faa3e1cdcbdf982921be159c2a89079135e18cc318862f2f064cec80e90ad119a232488b87df22161c4ca199b472155482e5f394a119de482c53297fd09fa6d0cb3d8c710a0a297c8998bd32aae6ddcc9993ff367a14046f68a67212a21fcdd88e17141a634c6eb92e33156395cc009305241a6e846cb984327e65e3cb68952d32a66994b929511336e35fcc1654a1affa13f45338a65368621fca50520bacf631c4bfe850509fa140452f8a651bda6d0c533913317a64254aab887f3762385cdbb8dd727fe4b8cc558e57367a64ccba3978f2a5a6994b929511377248346cb573d94ce21fcb909924a267299c43f9721141a44ccb08973d2416412cc01900f116a69f284ad8012ffa141427e850114be2994c55957d0756425413a9b4314ba13dc2779517290a4d8401d803927a26c2c91c9162aa2f2994bfe84fd368614142808a5f14ce21fcb909924a12b59ec6388a652ffa13f4da194090a0a299c43f972125c6140452f98ab1cae37b462e93050d5648344cf94a121a240146cb923319de6ddcbc59933212a385cc2199252e7a2f4ca8b967b2ffa141427e850114be6d0c5338a6510fe5c84c92948518e231748689305200a6ddca508cef3266502484a920d30861aac4cf92332f16385c6cb943520d6297450698ab238e395c6f698011cce13dc2778bd327ee6e84ce98f9d25ce1aac4cf9233286a2994835887f0e6e5efc4ed982921be159c2a889af20f25694319862f222e4cea973d2e72ace5aec8308f991afe47627ceca5d038a5ff427e8a670a0259ec52f920d1b2e2994da18c7118ba4344982900536ee21fca508cef32662f4c9fb9ba133a61414b909925290a502484a98430d56267c919978b1c2e50d48358a5d141a62ac8e38e571bda600473384f709de3e74bfe84fd14ce1404b3d8a5f241a365c5329b4318e231748689305200a6ddc43f94a119de64cc5e993f73742674c2829721324a5214a04909530861aac4cf92332f16385ca1a906b14ba62ac8e38e571bda600473387372f7e276cc1490df0aa25d0c4d795a52f96445c9f5914d321659047cc9add086e67c27ced2e72ace5aec8308f9932164face0b97caaa2f4fdc6eb9ba12a2d418683097dd08660dd47ce5925b24a64f2da1db4314b66a64c008a632afa5f4401c95f914b96a665328a63368659ecbe8908114be5694d4c80d1205252144cf86ab2bca052c8348e172ffa13f45338501241a365c6388be9313e6d4c62e99bb260a645438c98fd3002296c1e08505315655f472b8ded14ba3314de39b8927024b6c908911d2816610c02a920504b235fc6779aa4a053297c4cf86ab3002296c1e097fd0a0a13f42808a6720524974d118737112a6c4452e9b1933ea6e24149805525956a668348e172cf65f448408a5f2b4a1c54532871920765ff427e8a670a0248346cb8c7136862fa4c4f9b5318ba66ec9829915133e63f452d95ab1bb2298c28298ab1cae37b427b84ef17a66f1ca0598432f1e54b4d3297252a226ee4d4c8cef04ae09243be84c9011e5a4c95d810f03e668fcddd99b6a0d329943559b4314b62fa4bfe84fd14ce223c8345b438d565f44da180393002298cabe99f32bf22972cf9cbe733e65f44da18d7f007200ec840980114c659ecbfe850509fa140452f957d14ce29749e8905337da33bca9f894d129e4deaa9fd7fd09fa299cb3d85050a02297cc008a632fa24204da18275007635fccf98a65007255f452e93d12a7e64b48729bed19de587439999e12d4a6af2df6d05314ce2994df6973d25ee267cc9e878f223d6fb653298ab14ba298cd85923920a6385c5e99bed290a458adf6db5314ce299483598ab1cae37b463892f7136e26bc6cb9bed27e664f4d2d9b250e6a40228b1c1a1033e458acf9ca5f14ca5ff427e8a671f1a5f44da18393007200ec13a980114c655f452e93d12a7e1324b529abcb687299452f97fd09fa299c28085050d566d0c899973d20516d0e52f967b2fa2))))) (q (q (q (ReplayFast.packedGroup 6 0x45fc87e973f14b943f6355903514b6158482c983503a243f438c94150e265d0c83883ed26321c64c1a903514b6158487a9b8531c63ed47db941521fa1884bd0969314c625d4e055b85b06a40d452d9b85282a1c6487e856120b24c5c7e5917f300209bc0e898352e860fb4389907121ea1b6c0a59482a6334c6452e84d91eda6baaa41ca5d2bae13647b69482b70b57145308719206a296cc1a9878a1fb43f481a8a5b14ca24bcae28a60a1fb47b481a8a5b22fe13f487e9835206a296ca0a9b85049e299427e83ed12d240d452d8561306a45fc497892914c20baccc995c314c625d4d6d95370eca3f4ca6050fdb02e062c0c690fd32762992dc2d83522fe074481a8a5b09fa4454ba99b850316063435690fd282a4b748388a651f664c8c8f6993aa6471c6481a983526463f0c3b289690db164ee497892932760e5a7d9d13714ba1364c8b5835a2fe40d452d84fd3165638ec71903514b660d45308fb31f6a510c8838a5eb06b638c8bf903514b613f4c1a98b30ac2571453292510e32154c9c985f721ea1b62c71c4fd206a45fcc0081d12726638c1a183412c1e405c1759181302e299419b8a63068a0f8c25b826f14b6570cae291eb14be5da42ac916131864aecc1294bca02f296cc0b85d114ba136480b9b9f34426f6482898c6b1c713f41f181d12a9a136452e5835a2fe5cfc52e58b3a55e1e7c88a54eb94c653acc598a60b38f088452e58b3b166671cc1a5035a06a45fad47c3ad273d4e4e36186a7302d515648a9454a06b40d452e4feb93c2279c92e5035a06a13f4b1e503589fa297481a91f4b2a7298cca997dd119e3fac9c984cd351d40d619b8dd71bda299453192e3206a600465783410686638cb0c8c7121065adc62e90d1260a4014b0694031afe503452e912d198a537cd0898432f1e13f4d378a610782365cb078a5f0d5a074424e84972db659acbee92e318e2420c62e90d1260a4014b0694df342260b4cdb95111cce28e48e3947f17d26e24dc9939b2c0a6624c9f880523b2395cc839421284a440aa3fd2e318e2420c62e90d1260a4014b0694df342260b4cdb95111cce693451c99e524f2385c5e9972536ba41dccc4942523b2641c6fb96e53296428c7ca8e792abe395c3e58943140e51fcd53981f2d42233c46587792ecd3d3691c956520e23d343889743277d40d652f83410686638cb0784fd14ba48348fa556d94c255b481a904cb1c713f4c718a5ca2f729948bf980103a209d453196b314b645ec0bc817521fa49545308f7322fe45ec0bc817521fa4954530980103a209d453190c314be20143e597df2bb6553a7b9c4b7308a553c0a497f532b2553483780892d6e297c7c1998b100a604cbef839723da0efcab094bd20b23dcc81f904ca2f7074452d917b0d56298cbea96b322fe6004c0b81d114b6299413a8a6321f24164c4e917f3002074413a954f14be0eb41d38a6330025d4c13a906f011212dcd5892f32e962972d58d05902923dcc52e829535616276c4e8a5f22fe605c0e88a5b22f61aac4048803096e3f143b7877331fe5a7a7e2cfc5343225c49c3919931fd627625b98452a9e0524cac8a5f01123dcccf2981307360efcbe48a5ca1f35acc8bf98012ea6074452d8a6514c643e4c4e8a5b14c6299487c914d22fe64a480c980103a209d45319a79272641bcaa75929a2fe60040e882752a9e296c5318a6521f2453480c905f22fe60040e882752d6641bcc0d9393099a23ac1cc8a5d325243f4ad99328b13b413cab091ed11e2604c1cd9a79075a297cc4e906f272648c4cfd997b08de3e14d028a5cb13b60040e882752a9d5f5653097d529995a7eb4f8a5ca8e36cb499457e994ba44b46628caf3662508c81597e8ac4b5834b125b9194ce281cdc894710e76222cc4e57339b2e6cc4a11960d35a664ccc219bbf2e655c86c00917eb15754f49975671aa7a59c48245bbfa18a31c49829bbeb6ef5c946fb90772dca50a2da2c90b28a950b6c16958eafd34314bf45429b29650a4a169b4521a9626ec00953d313559ee53182c128c1634e0e69872b6e732bcd98942336a658346388c5d260a66ecdb951b994725162c5ad0cf29be60046574fbb87564e72b19ca63075658ca7dccfb91f7662d2d75d1f935d56c1ea769564a5af642c96b520baffa37dada1dbb92d8e66da96bcd7f31315756aea92d6b72731c4dc94fc594b615847e294c0b0d367646f68df6b5376a6c53255a1af1e568286ad0d50a0a61a2b2dc28b2cb55ff66bf97e4b003600453297fd09fa6d0c52e920b360e297c533887f141a46e4c6999531bae59ec6388be936a66ddc282850131566e2491c9b3114b656acb9092e31cae37b4355920d133e64946cb94851ea609d4ae3926b19de6cf4c9998432f1e41b448a85a7305615643c797d921b61b840a58419033a35fcc95982d05ce55d4cdb8393352941b6b3d97fd0a0a13f42808a5f30022994da18a5d24166c1cdc491b924d633bc5f48a5b2b5633145e9906d2372375c6f68a6536864b8cbfe84fd14ce1404b3d8a5f241a31c49058be936a66ddc9828bd32b6a6f1ca04940b30865e3cc008a5d360e141443f8d97141a634cca998ab1cae6ee4a88942134ca67646fb99071afe4762836d06d2da949ae533887f2e426494a42899f0d562834c69923914ba1ccc935956730ca5aec9cd904d2e86) (q (ReplayFast.packedGroup 6 0x5acc3558a5b2fb244942fb860524a247c4573976501b65a24975814b338e423c38a966ea3e32c048f89967297a46bcc1455c994be2974bb18dd719de40d45f39b3122fe600465794232b926b4cb0699331ffe610c6f69aa314ca4b8cbc7968b14b6638cb0889151b2e66b472b81d109fa1aac63894b318ba657c982899f07ba66ecadb9bbf37725444a10919515ce24a470b972521323facaad927b2b9642444c1928313b25a84811860b381d426684c920b2dc94656d518a6509fa45fc0e894b307ba56dcc71899f2d16156481a8a5b2c222454bb186ab222a4abc8ca98830ac242dc7f5955b2d32486c8d7860b0bee52c4844519594b646542d891072fb253042fb9c0ea9834944a60931b0c0a5d44c615817a2fe600425b81d109fa4454c0b826f02f25fd4c2299b31eae5bda892dc0f224a65ccce3908ab5fb12dc837860b2a9e6bf40f4520bb28e482ab50c99f216e556cb5095fea96745fcc0084b709fa4454c0b81d104de05e4bfa9845336607e4b7b5c0fa1b64052883c5f10bfe53027ffca5f0ff645fc27e9115255e5724355903514b661c4c3c8fff0ada5a2c532892f232a16c48839c0f0fa2436acd6d68b2ec645fcc0081d109fa1aac88a92af354609bc81a8a5b13322994cd694b3316e6ccc1a28fb90bf2183c30894eb22da6b7c4ac975e9f730d143558fb935be3ef446592acb66745fcc008a65316e12dc27e90353546445495781d10d565d8cb4599ad36666a8cd29968ab6672984d998a5b0ba621ecac29adf07ba430cbaf5b33a9ca5a24d999324b16f13f48bf9aa303a25a2ca59826f336662dcd4184fd206a296c8bf968b14ca6004ae49115255e6a8c0e894b304de66ccc60925529ca036caa752558d56296c53089b70ada4954ac8948cb507297c2ac9a82a55b0d041a28343255a629491884cd20de181c305960303d166b64cc968b22fe13f43559115255e6a8c81a8a5b0aa6494438c85f70bf217343708683335952ceb5994b2a5cb6ca4972568bad16471c8bf98012ec6375cbef8ded354629949718cef195e40d45f39b3128465724b06993335a60d0427e81d106864ab462e9bbf2e8e5e3c9828bd331c631c452f8d7f376e5f94a8898691bee41dcacf8e172dca4304df2920d1b2e399cca592ed288250ec25b99bb195e2974662994734364232df2daa32fbe29949718ded206a2f9c8bf980119de5724c7181d109fa5d8c6eb834106864ab46bf97e51bee5a2cacf8e172dca32bc62e9bbf3662508cb069933376e54448e39ad32e8e5e3c7339be4ab3f297ccd291f514b95a2eb4584fd2b3d5f966388c5d337632bcddf9305328e5f92acfd1f514b95a2e53298e30d566a8c81a8a5b2d16567c52f568b9c2e5a2aacfca372b3d440e72b8e67238e440ab45ce572ec6375cbef8ded354629949718cef22fe6004657903517ce6cc4a1195c92c1a64ccd69834109fa07441a192ad18ba6efcba3978f2a5a12dc63899bb260a638c52f8d7f241a6edc6cb951123b25c94b459b0934365f74c838df72dca3fd4a20943b328e6352b45cd7f22fe6004ae48caf206a2f9c677834109fa07441a192ad18ba6efcc718a5f241a365c8ec97631bae6cc4a11960d32666edc72b9ad32e8e31c4cdd8cc32d16641cc3097e4afbf297c6bf97df22fe60040e884fd366a0f74aa691151cae50649ee8f831eb2605c25b8f4b32b205247c898e3033a483420a8a611ec63e8c823568baec6375cc7184fd3546471c5328ded25c65e3ca88952d2e4a5a2c6fb96e53586428c7ca8e791cce557a7abc1f914b950668bf9801354633bc657903517ce6cc4a1195c92c1a64ccd69962f2ec6375cc7186ab18e2296c62e899f241a6efccdd8d97369e6edc8ec94191eae28dcd9c9233129e5e2c5324f57b1c645fcc0084fd35465d8c6eb8cef195e385ca968e67238e58f4a128cc314ca37b497195112e4a61448518f951cf2557cb728df7320e6184bfe4f4bb0025fd4b5b57dfb66a6cced518a5f0f96638c8bf980103a213f4355911504de6ca4cd28a0712866ccc53097df2bb64bacd76954d03f22972acfdb392b82567ccba5763a2fe6004ae4981731c609bcbb183ab011e3d2c7ab97a714bd3d5e9b18f231e2e065c7ab929b03215e9ebd381d1206a296c27e9b8f239d5e9e8bf83ab066e13f4ae486ab222a4abc81a8a5b2f4e664c1ce96b314c247b48f289b70ada5ae4a465aa3a2fe60040e8826f09fa298c19b84bb2ec60eac0479aa32c66052c9b694491e923dc48268f231e3266c45324f1981d600ec78c8a5f2262605c35691250c225c54b3d96712d662014d4859b1a2fe600453183372c665d8c1fe917f300209bc5319aa303a212ec19b83ab011e4db47a496331ee24134092812733623e1c81a84fd2d463e3c531917f3002074427e94b7066e40d452d83ab04de6a8c25d808f26da3d24b198f71209a3c8c7c68a5e9f1f664c1ce8f8f28720f3c954933309b208f2c71d17f3002074413798e32632298c19b84bb075666c40479aa32d2658cc7a29b70a6334c64530981d14ba45fcc0084b703a209bc27e9a20b03b062c0c6981d14b96886d1094712f5a6f6298cc4fd263245fca7783410686583cc0b903514b60d14a0a856d21fa60d44db86bf24ca53344ee89d931ca297a98cd1f514b953be1f184b703a213f4a778a5ca82b45fcb9f8a5ca1fb) (ReplayFast.packedGroup 6 0x412aaf0d5e125d548b6c009b0924714f9e52e8a6527ce48b4ae48a670bca3f7447d92592ed6297a92cd22d0bce4f9c0e9826f2ef6062c0c698010ba649646cb999318ba4f9c0e9922d0bce60fc63885d317a64fdc8689af7260a33bcc008caf36b635fc8ec826f2c7e1404a55977b031a062cb9a98591bae496c6f697d937e637dabecd7d914be0e049f381d3245a174c2f3826f2c7e1404a5595c92ef606340c5973530b22984c1f999324b62f9cc008bd319de23d44778cc5381a41bc97581f903ee07d49b393e32f25496653183ab011e439479184c924b15f669f381d3245a179cc1f99933002496c5f38c5d21a26bdc6388cef195e174c5e993f7260a6d6c137963f0a0252acae4977b031a062cb9a98591bae298447a88ef1bda5f648378cc5328e5ff46fb9c0d14bd5f66c00826f03a63c8cd969856b81b4b8cc009b731b2e317463893f721a26bdc9828caf36b6375cddc8ded2a226764da69ad32e8e703472b942114c244b4bec8e67365a6144c91928b31ba4752c2cd8db052a09bcc0083ab011e43942649acb25d6446422582c303ee11a4c2c936726015cd6ae488f514ce28dc53082eb14be240c402917f2e6a265c3e59711140e250cc3e90a91f8217cc9bf974503a642042f3995734d21dac3b08a5b37125b3481c83c12c82406cba197c12f3a5f0c8fc956d25d6416c13f9766a10345fc840977b300209bc28084612c7e576485c92eb295607d414a8f79075a6c1a916d3e714b61dbc92d5199a332299a9f3ca5d27ce179c1ed85eb245a297c998974511f65724533946f37125dac530546fab92299cc009b0914be48e4a37976b14c14f9e9f38bd314be4cc4ba288f911e6664c62e8cef24b64c14c00826f2b921404b9f9b0914b62f9c657921d14ce676c63885e50d5a4abc9fb8cc507b6651ca538d7f33266004b9f9b73195e6284da79b9b313237b462e90d127ce2f4c86790d721b24334b17989318e257241379305245a44b452f88fb1e163c34df49519253e460c7998ded1bee501c62e9305253e299485890771cce299c971944f1cae6144bb5928b1b2e4fc2799cf3314c5529e91c946f294e628c53096410ada217c8ae949d21b642742164f3387563ccabc9c50104de5e4a916c5e90bc248b29f3c5dd0ba648b2c50d30518e23174c508cef0bce177452d8be917a656ac9f358a1a60a31748689af718e26efcdad8be931424fda8eaca631bae4b8c8ea5331a66223ec47a85e90bd65724b8bd71714cd4cc6ae48a6711ea23ec998894f129a56a452d925b14b9664ecc9917f33aa2972cc9d5c53326296ca8d8fa10b6629927d0d99314b61e7c2f38a611f425b0c7d0999314b66fec530856d0f3e499435c9493309e459453256c39022296c530856d12565b0c9d0901b2c113e864db8a60a70b052413f938523f26a8a7d2cfa51f426032c43d8872471546ecc9951b2b8a2982cdcc1d32f85664ebd28a5caf370524bcd51a3b712468c52f5bfb94ba5cfc8bf4f2b94b62fa4ad595509e4f3c9c79580eab15709bc531967b315564dec9b8809216d679651b8a66b5474bac0f384cd03a64cb2dd2c9b73749638e2469770b107267c52f5119858644641b65035911e299a8fac1c514b962ced3990f2a26b09bc89a55fb8d5a1a9c12e4f49a6da3c8c7a495faab93297c52e95c9316628e427e91f4ab7f2024adf58b3b16640d44a1988314b940d681a8a5b2b92638cd518a65316645fc0e884fd0d566794dfd8a61332666e487193b0b37366e44d789b5132e5ec4dfd8a6123366ca45039a4d23325e1ccef91472f1a6d2cb05928525c9451e5038683228e54941ee843930c962ceae498e309fa2974c5991f5147248ec39c89e7327a297a91dca5f09fa40d452d98e32b922974c5991f514721ad44cf92332376253c6bf91c71cce395cd518a652b92638c81a8a5b33ca385c971917f300213f452e923b1bae37b425b9a1b36125f74b4591f503a20f74adb8fad1b2e32bc5f39b312846583486c940d28265e3ca969425349a1ad451c899f246662ccc45985517a641ac9828c7137464bdca7d993d13f626bca90983d22f63174db993e723b24214c839102a37760a4a68588ba3ea28e4c2a8bd320d648ec6eb91c71cce44b4d98942336a6583435a8e5725c643644ee8a19198a537cd08940b30865e3c52f99e525ee693470b89af2a5a60f4a128d7f31153eb69068a5eb16713f481a8a5b22fe6004b4598b331c629947d695c90bbe46ec2d98faf1f4e12dc52e9a1b36125f748968caf17ce6cc4a119b532c1a1ad4d5192e31bda43640e8826f198a537cd08940b257261c46cb984324f60eac52f8d7f1bae5e3c8e3963d23ea0de48cc95fd2a9e51fa93dd03514b65a2cae486b509fa45fcc0098b314ca3eb42ef91bb0b666a8c4408a5d3612074413785df1f5e3e9cc5984b707ba47d426c919924f657f49ec8f2325d66b2cbf08f4ca57313f481a8a5b22fe6004b4598b314ca3eb4ae485df237616ccd518faf1f4e2974d84826f20e24ae41ee91f509b255948cc927b2bfa3c8c91c52b994ba45fc1ee84d9262a559495c99eea9a35344a525753947248cab45c4fd22fe5a2cba9817f03066f6452e568b85222972ae4ca652b9245fcc0084b72d165d8c0e884fd0d5644549579aa304de40d452f9afd302e44941a29b29366944962ac8b01122a))) (q (ReplayFast.packedGroup 6 0x64263558c5d21a245fca6f98b535ee43145e995f317d24b7ca15985eb5e3669470b95c922fe37645318e6728525a94cf8d9f135e2642278eca61157a3c72d53d5c914c62664cc999a523da5f8c530917f011e4dfcd5385052cee0e74176826f31a64392d53d17f2b926694c008a5d14c62664cc991ed2fc6298404786ab26fe688cd5381c5073609bc27b84ef1e4e48dc9754f1da2fe5724cd28a631332664cbf18a61011e1aac1769a750a0a65dc13798d29e4f09bc793913f1e3a3c6c840523794c247e4c769236afc71aac94091cd2d6659de2829202b34b5724cd28a5eb6735724cc989993672141492e88f927aa2664531917f25162974b3b951d0296023c13781c52fc559deae49b390a0a298c9ea917f14ca4a2c52e912d18ba4344657942320563314a02808f1bda385c9bf8dd917a662d4d08940b308659dc0a5826f038a5f8ab3bd17f225a664c4cc96770ede4cd413790b92c0559de62e917f17a662d49458caf0d56664c4cc8e6730be33bc137980f217259dcc7586db241e1c64379903b36ba6132a8ec5f72a396ce6d9c8a5cb09b6134a8897fd36ed6ce69ea95c9133245fc5319b393002023cb7c8339377a298c53293d52b9245fc047937f33262664b59916d259e4b243b78a61266a542413790b92c0545b6b5996f927aa45fc4cc9a6f14b648742fb85f30b9a45b4341982914bd6ef6c4091cd14c209bc0e29bbd0bee17cc8b6814b2fc56ef68bf826f14c6023c90e98d32a81580e0e287652c0661fa90ed17f04de4874531808f26fe4d8c78b98d32c755be6ae499931332679447c925cb673298cae4937f33262664d9c99e511f24972d9cd17f29ca540453096b3239964e68f689292cf159fec28904b2cfd466ecc989972f621db48cd9198acff59fcdf953d5a2fe298cc0093d5038a2972d06d989260a643ac3ad87505966b72c97c985325e6834c9c5bf3a2fe09bc52e81c537e6297cd9c96f9377a5d0c5219547209652144cf86b52ea66004cba8a5d22fe609c53091b737125e2c53183ab011e1324c35932f029644c4d65578baf1629928dbd17f2652615c2668089236d6fce52f9b392df2290caa3904b133e1ad4ba9980132ea29748bf982714c2074cc2c9bf32f264664a4d8551225213245508a632bae240ca6d8fc920ba29848d18a64a0bb4134c2b905d20de43ea894d17f2652299489491a314c60eac0479acab673201452f59758d6a65d4a4296f93672297acbaca5f14ba609c53097712e865be44029bbcadf3297cb7c8a65300245fcc138a61148665d452d8a5d37124c32b7cca5d22fe298c04783ab14ca609c53096f9371209bc7c68f22adf3609c53081c5365a47e48bf808f09925be2986db2d22fe0f6c240850104de47540e2930d059a5d5cc2b512994be45fc7c69b88a7ef31748689af7260a31c49fb9bb322514af6dd392bd2651609e5328a43304e1324531999d14bd609e52e8a43304e667452f5827b04e6004521881122fe09bc492903511fa297c8bf8a63011e1ad4a25890b12122404a289b451e464cb41618435217a57c47bd8f6b06e258dc0879a8b30fa590cd9c5637933e45fc04786b5206a20445218a5b215258dc557821903d2052c36b877935166ea4d7091670b66679ab21d743290a6b72d45d8db07b66a2a996d1f92151648ee0699232659609e521982714c6667452f5827a2fe1324b90982714b94e762648f23273a590cb0d4f499e924eaa7cdcf9b1f2e3e92939c1c5300249cac11d82322fd4fee9fd95c933453e66ae48f98b16762cc52d52d189024b42c8fd801323d47568ea917eace36004b3855bf8d5656fac2fd85f14cd3eee7dd8a58b1630714c58584189b26104533572389b25c8a840c26f01d54dfe1d5917eb51f13bcd47565b84de596ac69d80131a55be6c0096f89f83073c9b35241b0024902d84d801361163c6c0098f0a15329740e292eab6df6004657942321066dbc638507fac1a6b4c83f587d8ff6267c8e552f190924bc2b88d8f3265147569169adca1ab3174ddf53fba7f64352c6ed60f2ef56006c00917ea51760048bf53fbab924feaa39ca670e7651caba9d75314cd64dec9b8a66a347468c53351b9a372299ac4dd89b14cd47368e68a669f9b3f345335529aa52299acd2d9a514cd54d6a9a8a66a947528c533506ba0d6299a93cd27914cd6206c408a66b77b6ef453358a7b14e299ad9ddb3b14cd5206a408a66a5934b245335b39b672299ad91db2314cd41ee83d8a66a96352c4533597fb2fe299aafed5fd14cd6b86d708a66a16f42dc533570fae1e299aaa4d54914cd6afed5f8a66a7bf4f7c5334f8d9f1a299abb5d76b14cd69d6d3a8a66b49b693453359abb356299ac3fd87f14cd481e9038a66aeab5d545335749ae92299aaf9d5f314cd472e8e58a66aa8b5514533520da41a299aa4dd49b14cd49fe93f8a66a46748cc5335167a2ce299ac91ca1914cd61464a68a66af2727445335c0d93f6299adf9c9e314cd5f664ed8a66b0b31cec5335735910a299acc9c94314cd49665158a669fbb28cc533504b929e299ad68c73914cd641ec839901b202299297dc76f25f5586e264961ab20337b49719900a1f743ec5325a039ea2680a968d74325ee297a884c14b04de023c85c910925a243cc0cf905f35a13d267a88f48a63b5f2497558b3b1664842bc6d78d263a) (q (ReplayFast.packedGroup 6 0x492cb30808329224122903d5c9240d5686ae495a0b78b5724de25473ab9251ca8e5d5c9239542deae490b6b2475724c915bf3ab926fcabc0d5c92f014beeae492fb14cd6206ae49880b3575724cd552cfab924b3acf2d5c933c9412eae4904ab0a35724c285425ab925092a40d5c929014836ae4920caed75724bb5585fab92617ac9bd5c9326d6e46ae49b90ae2f5724b8b5aa3ab926a8a9c2d5c927095cceae49732a8535724a1451b9ab9246e2c4dd5c93135563eae4958ea9775724a5d530bab924c2a7e6d5c91f996996ae49a64b2ab5724caa5529ab9254a2a0dd5c9283554d6ae49534a9475724a51506bab9241aa93cd5c924f1629eae498a6b6775724d9d52c9ab924b22d91d5c9364541eeae4907aa9635724a58597fab9265faafed5c92bf95526ae49548a66b572499a5abfab926afa9efd5c927bd69d6ae49a74b49b5724d265a6bab9269aabaad5c92ea95d26ae49748abe75724af95545ab925512a2cd5c928b149feae4927ea4c757249315233ab9248ca8ccd5c92331459eae49166b5e75724d795793ab925e4ae06d5c9381940d6ae49034afb35724bec5859ab926162b84d5c92e115cd6ae49734b3275724cc9572dab925cb292cd5c924b13f76ae48fdcb5a35724d685bc9ab926f22c6ad8d523056ede5318dd7376e6632c83d90714c568366578a5d198a44b4d065bffb7fe29628c1d18335356216c4297dcb2070c9c02783bd227d59e6b3c91f8b31b66345325561aac2640c9c84f4f885e3d3c7bb933ea7f7296c02a9326b34b0714cd25b9781f66e5a785cf0b2a31481e9068a5eab4353945328ded25c65682b3fca5f14865724b3f5669a2fe6c2452e52f194be267c97891429f33674c7cc598da5c66632b63d4172d8e5752a0bca651bda505abcbc14904fe5e5cb345bc5a9ca46648dc59539b5a2074ca959ff8a0a0982ca9cdad1036654aaf0c5df04de5782c81d7453205641e6eb9906a5bf433c96f8bd29f3347647cc51358d7e4512b0cd61922696a6e6fb9a9aaf1b5e3452d5417a82e67fc9719bc49e2f3c5c0755425a84a652c90393fb1cae5ef2b53ca5d198a5a9ac87ca5d198a4c14c87912d33116836a6f9a0ca9cb539453098232292297aa72d4e514bd59fe402967f2a8d5396ae4917f29ca608c402899f24ba09bc35589852e865214531928b0992023c1d5909714ba0714bb88f8ca12f5394c118805133e4974531917f25161aac4c29743290a132484b8a5c9f1b6b2c7c68a64a12f09bc0e2977137124ca2a72d5c929ca425c9ea917f14be267cc1186ab24665184a24967b14c6132404783ab300209bcc559c172a7a59c40a592bb1e92414c7e086db2a3a18443029937226e1bac9a286ef36224c7aa72d17f212e297c70b8a63011e13241d594e526da35fca3082c305da3bf477f8a651bda52fc5f39801367209bc0c195b323ea680ad9cd3d518ba434486290d7195e5014b06940d30466ce472b917f18e26dcc982920d337658bc6cb910536b633bc137825904ae56ccd01509794c60cdc84b84c922fe023c1378a5f27aa31748689801195e508ca028cef1bda299452e902b0d560714c9981e92816052c6bf962f27aa267c531917f382e1b6cd9c9b0930020714a7097dd1c2e608c72b8dd9241a696438a8d97207650b284bca5f14c645fc047909704de634a84bca632cf60ce4824954122fe600413790971ed245fc137980114c6132404783ab30464f541e0983b00aa095c7a881e9029644c4b498f6f21e644fc1659b2723553da67b4917f14c6023c9ea980104de42a4e0b8a65066e267c35a97532cf60ce482490512332550426483ab3046052c0f1814722621b5cb3696931e464d8c3b2875f2dba3d7c78a904d20be0b0c16595f11f0e5ab47bd9765070e13bcb145765aeca42ec35a9a231f9a489c86d50bba29242ea7b4cf69265d425e531917f04de6004264808f0756608c52d83c13076015412b82511ea2425c7b79149227d5e0683f960d2f02563ab3dd17f14c60cd4b3d5823ab92297c8bf92cf04de298c2829823011e634c9ea8c5d21a232bca1199e5260a385c6778dd929f24b3ccd281c514b953e6638920d2c1a29846cb907f326665dc1768ded29f22f9cddf99bb37726ce472b8dd9241e54b465799552e4a6614ca397fcb1036204d689859305166968bf85052bdd6ce6ae4999327aa26648bf8a630d566ce4cd29aa732124b244db9281239a5f8c28296b304de6a44a80833514ca297490e99db365e69bc9578a5b2c964794b8f86050c0216cc7fc923cb21345fc1378a5f27aa5724c008a5d225a31748688caf284640ac6629405038a6424d08940b30862984ae48a6527fa33bc96793d52b921aaccc989993446298c8bf8a5d038a6004047937f23364cd4266987f1ea2052c8988f232dce6bb4bb853fda7aa5724c008caf198a29740e29909225a365c9fe8d7f27aa600452e912d198a365c53099a51c2e32bc355899918ba45fc6ec8a63038a705cc758a651bda3c741e08be7218a537c86e980f241e4764d42972520ee6bc278eccc514ba3c74cd293d52b92600465786ab18ba43448bf8a632cee617cb5294df316a6bdc8628bd30de62fa496f9014ad4b45fc53195c927aa66947338a611bda29943558999382e63ac0e2912d1b2e385c6ec90dd301e483c8ec9a852e4a41dca1496a533e1) (ReplayFast.packedGroup 6 0x4e4489694df3422502c53295ab22fe1d8cde481d325160eac047932f2172620c95d55ab9bae56848bf8a5d25162f4c7958cc5195e537c8968a5b2b562fa4d069989306e62a462e929928da481caca55a1b7e637b4a7292e31cae399c96797472b4252ecddc8d812292365ada1dbf336865682945ca5d14b60a4c945597fa9464b3ca2c985935a24b3ccbf8a5ea51745fc52e928b2f8a4ad48bf8a5d37123c3c52e86a714b62994050878320be703cd968a5cb81f620ce07917f14ba6fcc5f48c5d218a6cc486b98012c1a296ca7294a331064b3cdc48a651e2653c435390d90782023c54680cb24225b7c02a8c7136e6521ccdd940b2ee2656cba183113326472c52f8d973086071472b9a0d33a66a6ae07ca5f22fe6004a728559381e245495d826f2d065e62787d04d14ba3c3c3538783202a297a95aca5d33ca45fc95a93fb290a296cb74811101aa032c06b83c11f366004bb881c5091611eccb7931d31e660ec7c49a8ea2ef45fc52e826f038a4baa99fca5d267e43ac19098ed31e607aa95ad17f14ba5ba406a80cb371260040e29856a7f745fc52e928b14b65ba406a80cb07824fecbe292b514ba45fc52d96e902220f049fd8f9b2f8a6e2491c84c9098e130453192e9294645dcba2991702a641341659a8b35ba521c967988320a6624492e8a5f35a260a295ad2b514ba1a9c1ef924b300207a4c41814b2e194ad63539801259e656c95a5799af32297295aca5d22fe296c1e09b892cf24ad4826595b94ba4b44bb8528ba2fe297494594e5259e528cc00995b270a45fc52e995b25162994a728a5b2946600435f92cf04fe5f141e09b8901425e5c2669891308266e482682cb25a259cc9cd8f07264d5e5e52e917f14b60284a5198012f361afcdc49239259e05241e0979720de032c9088055290e6d4c23897b535456d4e20d98a714bd4e16b7480cb2f2e6244c2c9ad1327a297acadca5d22fe4a2ca728a5b29466004bcd97c5371248e41e0948520966144cc9995b14ba6fcc8bf928b3326395ca4294e514ca4b8c5f49b3114b6528cc008caf28464364bcd8dd72f8a4b3c89683c1098e1304662902b1bda4e14d51848b091a11ecda9964929be4844c469a11062236aca058d973086563c6bf982cb2b75e5ccad906f0196297ca24921125fa24548539137246a5eacbc99784b54729748bf9137371248e452d94a3029209fc1e0939b35ba5dc4ba284db03fa080cb20904d34ee6a8c90c81bf037a032c06d88d1230a484417d9368a70b45fc52e8a5b2f8a0f04dc48f9b2dd2035c065811125d24e6cbb8974527094a2e9458a5d22fe296cad197c537122974d96949120994c9e8bf8a5d24224c9c06597f0af3745fcbcd8a5cb07b60f4b18531da63a2972df9ce1733cb67948bf8a5d37e65d5479082912786060c0bf903522fe2974df99755038a3c84af78393072a0e149e38a64a06b299449495949e4345fc52e975537e607141378f2104c20e141c98395206a4f1c5325035a2fe2974df98cef300232bc0e29b6f206a5d54d3293e733b209bc7908261070a0e4c1ca92e118ba5834c99907f1b2e31c472b8dd714c64c1453292e312522fa4ddf99bb1bda674cddc95d5328e6634bfe9420a5c345fc52e8a6125c247b45319735300207140bc96b7290e297caba998b28923c9c88784cd22a264e45324f27a2fe29740e2826f30023c9cc2b52e1a2fe29740e2808325c24d9a790ca5d2eaa0a4c52d892914c967668bf8a5d2eaa6fccb108a5b12522992d32d3e734ca1aaca9454219bee5084cec9954aeab29748bf975537e607141378f21072a578c52d85e10bca634c52f4f2194ba45fcbaa9bf3038a09bc790838d2bc6296c2f085e531a6297a790d3e734ca297c85b975514be4f9c79085e10bca608a790d17f14ba4f9c4db8a612e866c2481a8a632e6a071452d8f21052648e4d9d94852ee24e6c8fc8aa324c2689ac69d3e730455d56d32903514c65d5452f53e794ba45fcdf9903514c6496c52d8a65125269949f3975514bd40d652f8a5d22fe6994532903531a6298449283ab37e6023c0e2826f241a496cb1f8a5b0ada4aac791917f14ba0714137980136124bac91c83db03ea07e4c98842cb1a745fc52e83ab14ca6fcc52f90353002023cd3281c504de1324c6992eb2b8245fc52e9bf330020714047826f25d60864c6984c90756297c5329a6520a655048a58a5d22fe414c1d59bf3206a60040479a65038a09bc49485e12ffe5d54a728f49066a63728a5ca5b371269bc92d83c130ae452c1c984f709de42dc161911906da5d0c7b590eaab83570452e917f37e669bc92d938107260e54d9d95c92e1d570652d89292b825ffcd6598232c7e5dec0fb818d25de43949805823b5e66cead32c80514bd655672b99550a0a6992bded82d2b1d3dde8bf826f011e634c872576ba59e5daab0cd61922fd3c1e02a9486a6135c94c83907728514c0698090492612662a781d17f1e063c1c0e698dc9e0345fc7808f0705e658ea9c8c26f22fd6a6e3fd8a611bda29946eb99532b1d460ed0894df36a661545f453c5a2fe1404953549189020f6ca488153086e4f12d15c05524956b068bf84c9011e6b047919a2b209944f6269913cacff55f491f9048a73f131c9cf5a2ba3f24ad2ccad17f053a298482283c1332a68aadf9d17f37e64f9cb3f5491a2fe)))) (q (q (ReplayFast.packedGroup 6 0x267c7948f250e3a51549b2995f211e40543ca92c1029640dc3059af8b5bb67948bf8a5d35ba0b34175850130264c5484f81c504de60041ed9b2d2092583cbd694af31625c42d6ed9e522fe29740e2850104de57ccafd82eb30264c54c6d848107b66b748ea92b3086653b4b589b892f926814a55934d0f3e3cb438e8f1f30f2478aaf9d17f14ba5cfc52e95f302b61ad452f899f259e48cca729a4d29d259e45329709038a0a44db1945f0ff646acdd4884f109626cc4269639209654d4b6b978cb6c72974af9931536c631748689721195e508c86c8d7f29d22f9cb06940d2cf2297c6cb9669290a412cc7197e930862994a7297093102395c9678ded2e42451452e917f0522071413790c50d6a267c96792332e4244b46578cc529be662493c91bb17a661648698f0b25794516bf49240acd32974df9917f1b2e071413790d12e4232bca1190d92c1a503453294e52e12620472b86b5259e59a44cf92e325ee260cbf49843305a6a6ce0b932f0de66922af9ca5d22fe6fccdb18a5f1afe2994a7292e32e1237b4b908caf18ba4344a118cef04de07141489b092be657bc27784f71cce056c24691451b2e69ac8bf8a5d05220714137826302fe060caca86ab133e57cc9198c5d218a64dc62e92df219e50ac5e9593797ce64dc82290532c3169aeb06907f34d629748bf99931cae5c84db18a65038a09bcaf991451b2e57bc27b8cef1afe37b46578c5d21a2508cb06907f32665a9c9205a6bb26660b4b5391d92d8e490472b972d34d66104c42935337864cbccc69308a7c32974df493e12fb949068bf9bf314ba471c733826f29ca4b8ca5d8dd7011e490426492731f31451652e917f14be071413795f30d56267c8a25881a9ca62048dc5b6394ba6fccb909b6331b24b3cb3491fb1bae298c6578a651bda53a49718be73662508c86c94591cae481c9db8d972fba35fc815999514ba45fcc6c972136c659e452f927917a64edc65794e917ce6cc4a11912d198a40acd0897ef29be4c54c7884ef2aa2650ca8c978929316656a0698432f79516652e9b6323f6298c532970931b24b3ca2c988114bd636652e973f22fd47eeb90979ab4e745fc52e80ed01de03c40869a7323f55b1e6f696c6a9d353a453298d9332a636452f899f0d6a4b3c8a2917f14ba59e45329801327a123402c83c1208a60a482890530bbe52c47eb95fd04de4c5494c9b2f22ee550427798ed225d414652e9829327a63648228a6514be12340ad829d00b24b3c1e0905124c66c54d8b974534e64154c8b80a1374e41240c19a92b74f0714dd354e994c65394cf283c129d16656967970928b2620452f5051a2fe297482292cf053a6004a429af331c609bc828924b257a4a64cca582994ba636435a92cf14ca64f452f899f246612340ad96692e120f04b3c985935a24664d8b982935b21544a4297d90c7a18dca6d98e32672689cb2084372ad964f652f917f14ba6fcc532970931b259e4c00993d2aae37b496792e31cae1ad413794812e92412cc288caf18e2500cb5d995b28160714c91906b24f24834d26899f369656fc8dd8d97308658b47e694731fae57f4af0821b317e45fc1d59109273962fe6eb958f1afe60b2b5dcc71210640aacadca5d225a32bc9678cc52305520652e9bf3195e31c4a019083225a59a4b3c948124c6656c6cb8cc520565d14b5d97dd1afe5034c5f99b522fe29741d59855358166d66eb958f305a460e8c199b53421555e8bf8a5d2cf22994c6c9801327a09bc6578c712806420c8e386b5225a5c2496783c1290a0f7c1f092f729023314815974324f26c544cf8bd32f62555ca6f9a11281662448bf93f72b8e626ac48d5a11bae0eacb3f9ac100aa69cac9ed67931b24b3cc2c9ad1327a3d3ed68985930a246eac6cd80122fe67945328a5f05d61404c0998d92cf21e7c1ed86b509025c249678f4f31222974b8492cf078259e47d78fab20ae5514cd597172c825d1499e9a2b23656246c4881c514b96246c48917f14ba59e413798db07b6589cba48977209656fca688fcd20a63f5cafe93c5263a0b349595891a2fe29741379b2d31b6589c24082eb0782624493193292e8a013c9f19663225e0cac98e808327894f8e17593e32ba26a727a7ca5d365a0f6c24082eb078259e40e98f4f2a8a66acb20934123664784dcb843732c53d3ed68985930525344b3c51b3b72e46cc7a75679b7920f6c8bf99e514ba6f241758a5b07826e24b1398db365a59e4a798501379153cec0994f3310e4d0416682931e6a4f12ad0d5a114c96f268bf8a5d379259a4dc494e532fe48e452d86b5259e4a2c1378f2b1bae55f4264808f1f76043c08890b92fce47acd5696b305da6c8cc3a924b36556ab68bf99e514ba6e24bf38a5b07826ab4901834906a23e24d22904d2ee244f497450b994ba45fc6eb83ab2516296c04790b914ca48fca7294a30d6a4b3c1e0948507c2521ccb093352a820154d609b871e264b4497898b29e5729748bf9bc904de6e2435a92cf14b60f04c0081c5052629947958c71363a016424692bd25325504789988314be4514c594f2ba2fe2974532928b17a63cac5f49b3121ae6004657960d260a44b4b349b8929ca65fcc7790d937fe6eccd08940b341a5682de4d17f14ba59a4dc494e532fe63bc5f49b3125162f4c79590d721b26f246578cc536c2) (q (ReplayFast.packedGroup 6 0x44b4af9850509de297c83f8cef1afe6fbc919507f94ba6fcc8bf9801195e57cc638908320fe636c52f920d22fe297498a84ef300264b48bb98ed04326d3452f98db21960f0428281c51bda2994a7292e33712052413f913f01de013c079948730ae4f2482982cb267e0dfcba1960125ee5844d79507f97ce6dacb0699330a0a6d34bcd8dd7361207146f698db14ca5394971827f2e12471c733920d1b2e41fcbc786ab2d4e674cddc9b43331a395cb92952920ee654ca1499071afe4762df7dbef2fba4f840de96eaa46732bc63890832c1a1afc4cf923337e631c46579403281a2994a7292e31bda44d46cb9413378a3ea47d397b120f63d3ccad8e572f796f16df98c71195e500ca06941314ca539497197091bda6f148cc8e572b1e60b46629182b25b29748bf9b4d325a4c54ae38a5f31b60f0427798f1010641241669487241a4784c81847b2d1a453cbe4965aa90f45fc52e9b4d325a571c82482cd290e297cc6d95f3219614146389801195e500cbcd9b09038a09fc91691d52e864bdccc996bb1cae64cca0598391eca64bc6bf87fb308560e6cf2917f14ba64b4ae39049059a521c8ea847b361263c40a4983933160e9c8269a77037a453ac21dbf314ca539497197091b2e610cc169a9ab7132974df9917f04fe57cc6388a5b17d26e24de49621078269bcdb5989f19de432c0bc824d02ea1414277980131e24c5452f967f195e375c7e099990106521c82482cd23aa5d0c23d92f72c92664c908988d1cae0c446d58d972d4e5e02cccd17f14ba6e24916931531e20714c00817914b60f048bb98570596666452e82cb08f643acbb887fb37496666ccc97f103fa0284a4384289f8345fc52e9a0b071e020c0508fc0b69b45fc52e98db1bda2994af98c7118ba4c1435590d135ee6d34c7e974714be35fc9068d97322a6fcc8bf8a5d31b657ccba38a5f241a365c17682e7249635fc6388c5d21a26bdcda68a6529ca4b8c7339801195e5834b3c8505259e69bc6778be704de41fcc9990d533fe52acc1691d92d8e5b2c52e99e522fe0bb4173924b011e61cccbb56cbb76e5c9483b9429320e5b2cdf79be931e64ca2b3cca5d2be631748689af718e26d34c6d9801195e5834ba38a5f241a365c6bf86ab1bda2994d3a96791cae33bc98a907f32666ecc920591594b62fa4de49a6f337633bc282991530024c54866993334ea32bcb178e5736b64902ba3dbf314ba45fcaf98c7118ba4344d7b9b4d31b61aac9828a6529ca4b8cb848ded1cce5d1c282927919de600413781c5361232bcb069ad33266620472b972d33262664b9193d325025a9c6cb984333a65b1cbe192d737e629748bf8d97038a09bcc0098db29ca399cb1083c1345269cc6bf91d937866634b9290772852641c1d5808f30e63c5cb3f52d797ce66ecca392d732166634b92907728526404bfe8dd729c25f74c6a57c394ba45fc52d9b8907825f0c9cd98b307be0f84d76805534c1620652e927919de57cc62e90d135ee31c4da69801195e5834c999ad3262a5d1c28298db1bda299452f920d1b2e610cdd98d7f24816ece62e90d135ee5a9a93cd7470a0a297cb3cd5f331b659e4c0094e917ce49e4dd99bf331b657cc6388c5d21a26bdcc7e9b4d14ca6004b0694e917ce6dcca05920d3086365ca7297093102395c6f691c71cce6fbc8358d7f1f316ecedd9917f0756023c2649b2cb767375cdd9506b98ba57cc63899bb21a26bdcd065747b7e657cc6388c5d21a26bdcc7e9b4d14ca636cc00960d2e8e53a45f39b732816297c90698431b2e5394b8498811cae66ec967906b37de37b48e38e67341a35fc7cc574794ba45fc83595f318ba4344d7b8c71369a6004657960d19de69bcd69993317ce66ec86a974714be6fcc67798db3106417c5329801195e1aac98294e525c6399c9068d9733a65b1cd4899e522fe2974d378a5b038a09bc04795011eee4cbce0b91772d0a6924110997321b56a466eb9bb9331a5c9483b94293202651cbfe506bb3ca29748bf95f314ca636cc008caf0d565394b848e6720d657cc62e90d135ee31c4da68a6531b66004b0698fd29ca5c24a748be733766dcca059a9114ba45fc0e2826f2cf20eac04784c9359649e452f5a919bae6834d4895a0a0d733bcd37826f038a296c5f38261302652ac8358a5f241a267cc79932920b241941d5808f265e705cd6591772576692448a995f04421e543058715337e65cc82790630f8a4724e0688aea0cb6fcc86a8c5d21a26bdc6389b4d2c1a64ccd69974714ca53949718d9733a65b1ccdd93051bae6ee4cc6972520ee50a4c8099472ff963ce52e917f37e62994c6d9801195e57cc86a8c5d21a26bdc6389b4d2c1a64ccd69974729ca4b8c9068d9733a65b1c8359315260a5c246f691c71cce133426484c731e6375ca7690652e666ee472b998d07f61f2cb92906f14ba07d40fc9564a0df41dc8bb942920de606caed9901314e233448997fd17a660f2dd9cc7118ba4344d7b98fd369a32bcb069b7328164c14cdd9bb314ca5394b849881321e56868e395a0b523620452f58dbb1b6298c8bf99e505d61404d489adcb65b60048bf8a5d04de0714d6558dbb1b62992c6acd7f31a9636ecf28a5d22fe5c24c6d9b2d05d6600413781c52b8a140498a98132bf66b74d48808325d64c74c2b98ed20ca6e2452f91c520d6) (ReplayFast.packedGroup 5 0x5c94a129907265e705c0a594db261e2184beb58dbb1b66dbc8258a5b2e92660a906ca5d22fe6d3452f973f24196836c0095f318ba4344d7b8c71341a4fdccdd8bd317d26d34db798db136e1ad4967879f2eda5bb4c2c8ffaa9cb6d34c6d9b6f29ca67943538a5b14ca24bc52f9639136e1fecbb585df22a553968bf8a5d2e7e5392cf2d9e514ba45fca728a630a023c0491f92a69e074b3cdb7d17f14ba57cc6779b6f1e065cfccea90d49e076d349068a5eb6df6d34db7920d14bd6dbecf28a5d22fe6dbc0e28f030a025dec0c684652c756dbeaf9917f14ba6d34c6d9b89038a6dbca028cef14ca37b4ddb983f334a57bc27b86ab228626dcda65143a2863604cc98e57205664caddbdb4d136e60048bf8a5d369a57ccdf998db3712298c6eb9bb733aa496c5f39b733772663453292e31bda33bc0e29b6f0a025894bc7972520ee317463899bb14b624bc2b6826f2c7e4abcbbd86ad1cce5c24982971f24ca41c4ca399453202652c230845d28365584a2090212f766fd4a1d5933b26667f49205993b32626644c45bb7abe66e24c6d9bf322fe2974da68e6714c6299497197091bda375c0e29b6f280a09bc677920d0d5626dc6c091d9205664cccfe9bb72f1e5c9483b99552852617c93f99070a0a67fc92c8fdd1b5636b4df5994934de5dd4435883f14b61c5c97c9167229944b68968a5cabe760046575b89b1b63652da6d8db14c1435692d8be721a9636e8bf8a5d37e637b4c6d8a6529ca4b8cda69b89225a57cc6389801038a6c2498a8caf2f36420ca018dd720fe5accd058a5f1afe020cbfa9177098e6214b3085051f826afc5f38e5736d65834662940d29be6844b1794bb301e48cc677566194ba45fcc009b4d20fe682c041917704320714bfa84c72cc2052413f91f931b641fc52f96b32e8642da8fcd1f922fe297416581c530026d3483f9a0b010645dcbb894852ce6531c9679b14a3f347e401d991f22fe2974df981c531b657cc355931536126004da6907f34165fd4263808322ee62146bf8a5f2d665e6c6eb8c71195e500c8418a6529ca4b8c8968ded238e53a49678be734ea33148159b6b1cae537ca069a112c5e4c2c85b591fa98e647c1be80eb1e52477c974567394ba07d40fc9672a0ff679452e917f369a071483f9813273e297cbbb9b4d20fe4e7c6bf917f14ba636c96795f31bda2994a7292e3369a6e24c00979b1bae4c54d8498f1225a6fbc9195777aeee52ac0ca92e8a73f45fc1d68471273d4ba68bf8a5d262a6c24c7881c53002052413f92e9230a53b42379357278141fe8bf8a5d369a6004bcd8dd7262a6c24c788ded31b62994a7292e33712))) (q (ReplayFast.packedGroup 2 0x44b4af99bf337126d346bf8c5d21a2508c72b902b198a4834d7b94df342260b452f92d521b25034a0994172a5a297489695f337126fccc00917f29ca6dbcda68d7f18ba4344a11902b198a6bdca6f9a11305a297c78186a7349a4b548e38e67038a09bcb849549341a267c3fd99ab23b24becde19923331a) (q (ReplayFast.packedGroup 1 0x6b448dc53dfa7be5392d68c9b7369946e690394e5369a6dbc8dc9ad13721481e5329b4d240e45fc52e912d2e7e5e94c6d9b6f369a4b3cb318a5ea25b) (ReplayFast.packedGroup 0 0x9ef920736de4b24da653dfa7be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000040a00000000000000000a0084010000820000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000040a00000000000000000a0084010000820000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000040a00000000000000000a0084010000820000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 59, 76, 86, 91, 101, 103, 173, 175, 182, 230, 235] 0x840000000000040a00000000000000000a0084010000820000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
