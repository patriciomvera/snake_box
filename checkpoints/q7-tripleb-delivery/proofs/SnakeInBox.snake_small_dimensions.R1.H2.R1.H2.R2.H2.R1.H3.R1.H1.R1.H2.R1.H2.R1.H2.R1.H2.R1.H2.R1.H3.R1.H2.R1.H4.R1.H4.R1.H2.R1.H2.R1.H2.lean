import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239464869)) (.fork (leaf 0x1e61cc29833) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15229c52889) (leaf 0x151872))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10a60d418)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf15db256)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13a844)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe35bf37c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b5))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x114e22442)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x610a212422843084)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xff5f73ec)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc758723e)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x144681286))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf61cc35863)) (.fork (leaf 0x1762b45582b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x110619268)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023fc78881)) (.fork (leaf 0x1a22c448889) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf95eb25a)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbfd782ee)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13c8c8)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe9dcc252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f63cc6d8d3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11be3026e)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xced96242)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1386694d0)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc33857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd9dac248)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xbbd702de)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13b846)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe65c5388)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x117e2826c)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x18620c21803)) (.fork (leaf 0x1b22e44c889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1025fd3f8)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xcad8e240)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13666527e)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x146685508))) (.fork (.fork (leaf 0x10c145) (leaf 0xe05b924c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2b44682d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13583a)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xc357f2fc)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x12f65727a)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1922a444809) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xeddd4254)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xb2d5e2ba)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11fe38270)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xde19c17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x132834)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x17a1041e82d) (leaf 0xd259d338)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13b66f280)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 94] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21dc39867) (leaf 0x142854))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd7da8248)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x20230440841)) (.fork (leaf 0x1722a452889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10c611266)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x10f18d) (leaf 0x149862))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12c8a8)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb8d6a236)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x125643484)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x104a07) (leaf 0x14585a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x128820)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1de2bc558a7) (leaf 0x2bd))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1368bc)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644b889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x130830)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x120810)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x145683504))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xdedb624c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11161b268)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x5)) (.fork (leaf 0x13625c49883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfb5ef25c)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12d653278)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12a824)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11de34270)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x106605262)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd0d9a244)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13a66d280)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb024a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16224447889) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbdd742e6)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12964b276)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043f841) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe7dc838e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1378be)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1035ff3fc)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x121892)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1376674cc)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f63cc71873)) (.fork (leaf 0xf61cc3585b) (leaf 0x148689288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe25bd24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x113e2043e)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x6a054)) (.fork (leaf 0x10e195) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xfe5f525e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11f80e)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x13165b27a)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15623c45883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12b826)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb4d62234)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x121e3c272)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10960b414)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd45a1246)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x141852)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21d439855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x124818)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722a453889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ae0e41a)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x19a2b44680d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xf25dd256)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb7d68236)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x124e42274)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1f61ec3583b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe3dc037e)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2c45788f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x115623444)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x640a813024043084)) (.fork (leaf 0x110197) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xffdf83ee)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc7d8830e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x133e604be)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1021e43a859) (leaf 0x144e82502))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc5588b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x110e1a268)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023e478881)) (.fork (leaf 0x12e25449883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12e8ac)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x12c651278)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18628c41803) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xeadce252)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x138840)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x105e04262)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x122814)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1408d0)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xee1cc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x12589a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10ea1b)) (.fork (leaf 0x12223c46889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12d82a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xbcd722e2)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x128649276)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043f879) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe75c738c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de39c678c7)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x118e2a26c)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x102dfe3fa)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcbd9031e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x136e664ca)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe0dba24c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15787e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11361f26a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x5a034)) (.fork (leaf 0x1aa2d44a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc4581300)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13065927a)) (leaf 0x1da3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13623445883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xee5d53a8)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11a804)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1398c2)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x108e0a264)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x123816)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x13be70280)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xbe15c27847)) (.fork (leaf 0x1722c454889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10ce12422)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x19e2444788b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb9d6c236)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x126645274)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe5dc4250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2bc5582f) (leaf 0x63e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11762726c)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x101dfc260)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x134e624c2)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f63dc798e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x102145) (leaf 0xdf5b736c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2b45582d) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x111e1c268)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x7)) (.fork (leaf 0x16a2644a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc2d7e23c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13d84a)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15226444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x10114b) (leaf 0xecdd2254)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xb1d5c2b6)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11ee36270)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f86e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x107607262)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13ae6e280)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 13 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de39c6786f)) (.fork (leaf 0xee19c2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9611421803) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x20238440861)) (.fork (leaf 0x1762b4558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1348b8)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a224446889) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf85e925a)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x11d88a)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12a64d276)) (leaf 0x2023846f8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1298a2)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11ae2e26e)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x103e003fe)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcdd94242)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 7 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e638c69873)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe2dbe37a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622bc568ab)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x114621440)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xfedf63ea)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc658523e)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2444688b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf05d9256)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x122e3e272)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x109e0c416)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd55a3246)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13d673282)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239454869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e675282))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a453889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10ae0e264)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44888d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf1ddc256)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11b806)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13a8c4)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1f61ec3585b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe3dc024e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11562326a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2402803004003004)) (.fork (leaf 0x10d197) (leaf 0x14c868))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xffdf825e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc758730c)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x133e6027c)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023c4768e9)) (.fork (leaf 0x106a0b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdd5b324a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x110619430)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023f478881)) (.fork (leaf 0x340580a012223846010) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12e82c)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x12be50278)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3945a875)) (.fork (leaf 0x18624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea5cd252)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c728e3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11c63126e)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x105603262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xcf597242)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x140850)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 35 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3945686d)) (.fork (leaf 0xee1cc33837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12581a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10de14266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f636c5d87b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf5de4258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xbc5712e0)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13b8c6)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043f87d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be35c678c7)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11862926c)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba15422815) (leaf 0x102dfe260)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x136e6627e)) (leaf 0x1ee39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x144858))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe05b9370)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1358ba)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xc3d802fe)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12fe5827a)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xba13425845) (leaf 0xee5d5254)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb355f2bc)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x139842)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1328b4)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd2d9e33a)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x13b66f4dc)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc33857) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd85a9248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xba15426845)) (.fork (leaf 0x1d22a452889) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10ce12266)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf3de0258)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb956b236)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x125e44274)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x15e2ac4782f) (leaf 0x2bf))) (.fork (.fork (leaf 0x10615d) (leaf 0x116e2626c)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644b889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1308b0)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x120890)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x134e6227c)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdf5b724c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2b45588d) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11161b434)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x85)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x12de54278)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x12a8a4)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xb155b2b4)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11e635270)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x106e06262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd159b244)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13a66d4d8)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdbdb035e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2b45582b) (leaf 0x154878))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16224446889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf7de825a)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x11d80a)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x129e4c276)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x129822)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c678cb)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11a62d26e)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x103e00260)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcd593242)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x137e6827e)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f63cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x148689510))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe2dbe24e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11462126a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x72064)) (.fork (leaf 0x16e2644b893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xfedf625e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11f88e)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13e84c)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12b8a6)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12263d272)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x109e0c264)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd4da2246)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1418d2)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1d439855) (leaf 0x13f677282))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a453889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x133836)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12c828)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb8569236)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x125643274)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x102a03) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe45c124e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13683c)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13225c4a889) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1005f93f0)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145683286))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x12689c)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc5582b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x110e1a432)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023c460881)) (.fork (leaf 0x13625449883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfadee25c)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xc157b2f4)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12ce52278)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeb5cf252)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3cc738e3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1388c0)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x105e04406)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x122894)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x139e6c280)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23bc678af)) (.fork (leaf 0xfe1dc33857) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdb5af24a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc568ab) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10e615266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x110a1f)) (.fork (leaf 0x14224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x128e4a276)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043f861) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe7dc8250)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c668cb)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13783e)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1035ff260)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x121812)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13766727e)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f63cc718b3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12789e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x113e2026a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x5d03a)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12f82e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc4d82302)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x130e5a27a)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xeedd63aa)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb4561234)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12163b272)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10960b264)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123896)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x13be704de)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b284))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd95ab248)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf4de2258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xba56d236)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x126e46274)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe65c5250)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da394668c5)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11762744c)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14620c11803)) (.fork (leaf 0x1b22644a889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1025fd260)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xca58d240)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13f84e)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f63dc79873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x146685286))) (.fork (.fork (leaf 0x105145) (leaf 0xdfdb824c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2c45682d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x111e1c436)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x87)) (.fork (leaf 0x1aa2644a893) (leaf 0x14b866))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x13d8ca)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19226444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x10314b) (leaf 0xed5d3254)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb255d2b8)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11f637270)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x15a29416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x10760740c)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd1d9c336)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x13ae6e4da)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xde1ac33863)) (.fork (leaf 0x1762b45588b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x10fe18268)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16228448889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf8dea25a)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbf57723a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13c848)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe95cb252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11b62f26e)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x131832)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xce595242)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13866927e)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e638c59873)) (.fork (leaf 0x1f61ec3983b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe35bf24e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x114e2226a)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xff5f725e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc6d8623e)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19a2444688b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf0dda256)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb6565234)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12363f272)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc53827) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10a60d264)) (leaf 0x1e636c69853))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13de74282)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xafc72e4f179c721c5478ac73b1cc53c4e12c8e5c9e2301ac2d24f0f89f21ecc26c4f0d89663c0445c4f0786d222f41bc88bb10c23c1a785c4b511620334784c0f501ee3982783c63f0fce1f02782c2bb0572397271cc8b90e2238e438a4f0391620d0403480c49e0322c41a0806f01893bfe15782ad1cb93ad636e8eb49dfb0a341498e609df734f46a64ea79d4e2dfa77ccea716f93bde7538b7a9deb3a9c5bc4ef39d4e2dda751cea315253bc67518a909ddf3a8c5474eed9d462a32775cea315153a267448a849dd33a245414ee79d122a02772ce8914fd3b8e7448a7c9d1b3a345334ee19d1a299276fce8d14c53b767468a609db73a3452f4ed99d1e283a76bce8f14193b567478a0a9da73a3c5044ed19d3627b274ace9513b93b3e74a89da9d2f3a5c4e74e8b9d2e273274fc9bf1d3e3a2c4d84ecd9d3e26b2765c8ab096d3b2645584869d8f22b40954ec59152045a761c8a900e13b06456804e9d7f1ddc4ad877a9d7b01fc75dc35901cd3ae612a83c49d6f1bcc75ac7970ee93ace2b1892d0ac13ac615a8e5c9d5f13cc2b04ead8aca139429d4eab9cce12c437484aa9d532e4432b8b929d4f2dcc7358b749d4b17442e985d50bae398c743c6d30dae2322740c20709fa171a6b8c0e71ae203b2741ce670dce1bfc45c8e9180d2019a746ca5b1cd22972744ca7909fe29ea742ca6911de29aa749ca95152e3a660a7851b11653a8e5438e7115113a867508a37148d3a867508ea31d1e284474e8a031d3227cc74a89e31d263a147448e8d1d223a0c7408d4b1a9225ca740ce8113013a0e741898e9d233a444cc4e8d9d1a269a744ce89136d3a1674289c69d273a4c4ea4ea39d1e3a7474d8e951d2e288c5128a13142a283c4ff8a0113ea27bc4ee89cf1d463a2c74389af136226ac4cf8df513393a8e4df80dd13713a865138a349d3f3a7c4cd8e6513393a7e743899e9d1f28147378a069d3b3a6c74c89f09d373a6c74e8e8f1d163a1c4e089c3137626bc4d889ab133e37cc4ce4e9d9d2e274274dce9513bd3a6674c8e971d26274a74cce9513c13a5e4e48e6d13953a564eb8e6713b13a4e7428e8f13893a167448e8513693a267468e8913493a367488e8d132d3a467488e931a92351c4b84e939d0225fa748ce8313193a3e7428e8b13653a167448e8513453a267468e8913293a367468e8f1a8e35144b74e8f9d0225f2746ce8313153a2e7428e8713413a167448e8513253a267448e8b1a8a350c4b64e8b9d0225ea744ce8313113a1e74289911d0e3a246a08d3f12d13a2674089769d0f3a0c4c24e859d0a3a1c6a18d4112d53a1e74089789d0b261c741c8ad13053a0645489749cff0024494800a9cfb0024493800a9cf70024492800a9cf30024491800a9cef002448e800a9ceb0024484800a9ce7001446c80069ce3001446b80069cdf001446a80069cdb001446980069cd7000446880029cd3000446780029ccf000446680029ccb000446580029cc722bc45588c49cc322b445488c29cbf22ac45788c09cbb22a445688be9cb7002c45380089cb3002c45280089caf002c45180089cab002c45080089ca722740054e519132002a727c8810015393643f800a9c9720940054e499046002a723c7a1001539163cf800a9c871e740054e418cd2001a71fc667000d38f633280069c77198c0034e398cc2001a71bc65f000d38d632e80069c67196c0034e318cb2001a717c62b000538b6314800a9c5714440034e298a1e001a713c50d000d389628580069c4714240034e218a0e001a70fc505000d387628180069c3714040034e1989a2001a70bc4cf000d385626680069c27132c0034e118992001a707c4c7000d383625480029c17129c0014e09894a000a703c4a1000d381624f80069c0712740034e018936001a6ffc499000d37f624b80069bf712540034df988f2000a6fbc477000537d623a80029be711cc0014df1800e11c40024def800e11bc0024ded800e11b40024deb800e11ac0024de9800e11a40024de7800e119c0024de5800611940004de38006118c0004de1800611840004ddf8006117c0004ddd800611740004ddb8006116c0004dd9801211640054dd78012115c0054dd5801211540054dd38012114c0054dd1889e00226e7c44d0011373621280089b970fa40044dc986ca00226e3c3630011371612680049b87092c0024dc1849200126dfc247000936f612280049b77090c0024db9848200126dbc21f000136d610e80009b67086c0004db1842e00226d7c215001136b610980089b5708440044da9827e00126d3c13d0009369609d80049b4704e40024da1826e00126cfc1350009367609980049b3704c40024d99825e00126cbc10f0001365608680009b27042c0004d91821200026c7c0910009363604780049b1702340024d89811600126c3c0890009361604380049b0702140024d81810600126bfc065000135f603180009af701840004d7980be00026bbc05b000935d602c80049ae7015c0024d7180aa00126b7c053000935b601580009ad700a40004d69804e00026b3c025000135960028023000d358e0028021000d3586002801f000d357e002801d000d3576002801b000d356e0028019000d356600080170005355e00080150005355600080130005354e000801100053546000800f0005353e000800d0005) (ReplayFast.packedGroup 6 0x3abe2b28eaea1470f0c48a83c0a0ab41544de5049a0923442850d0491a1d3a5674a8a409d273a4c4f4503da07a27e284fc8b90c821e44388509d916a12cc84dc8b50baa16a284cc3e307aa231a84bc6410e3142565f1829517c9424e58d85d916394246619873d1869423e34b8695101e22cc01e88b0a11b15d40cf8e631ce63982845cb5920be2d5a844cb291636241c58e508797c61afc5f250858e8e2322841c8b1018a23a406150819cd60a8c81a507f8c1617f283ec81d07ba22f283dc23d071d41e6094838ca0ef0db483ac3db20d541ce3ca8774a0e30ce41a28f4b1d7d40be791902f1cc541be4298851119141b67b988c910a2211a835c3c312220eea834c7390e6a2322833c4b520cb22c406688dd0191418e1f08145078d4186240868ea0bf188c10388b6a0bb22dc0f38fbca0b722dc0f381d71d3f06bc0d68e5c9d1f13f42ac4e9d871222f2806c3e720193a6e732847a9d4322d42d689390b513b5e45a885709c6169276cc4f50ba61722746c6e90dca397a744c0eb11ca03c2751c30305fe231a742c77912ba1dd282bd0571d0a3a8c7448ee114ee3a3476c8ed71d423a6c74e8e8f14ae29645138e9f142629244f280b911613a7e4f68a011d3e284c52480d113e93a7e50789fd141a28845188a3714853b5e76b8a1d144e28ba76cca271db228c45228ea114b13a168228aa0a0af2ad4559905715463a1455250579dc229cc7748ef11d2f411454f4ee19dc23a5c74a8a4520ae3b645194e9794aa3a5451b8a3e9d2b415c5138a2ea0b33b5450c50579daa3b5c50f4ed59daa415c82c8e951d2e415474f50599d2627aa82bd03d13f541564dc84931375414e5b28e7516cd41465cf8e731741413e5d6867b175d4136637835d18d9412e45d8ce51022338a824c8bb1a1a401c6854ed19a5a39f469750479a6a39fc69b4ed99dae288476c903d1d3a27fa76bced7208e3a4c7685047a07a27f2749c9e5116a279c79f88b0a08b2a548228a951d2622dc2908a96a08b22cc0a98a969d532e4c75488bd047e2e42821cf4b1cbe19dc3ba5041916a215c81fc4eb0b4940f64fa808113ed40ee5ee8bf117e62f8c5f28bd7122e2f3a81cc4fd0c3a3d327b8c84910961bec7b8503790ae16044245035846e097c110503389e6157a818c8bb1c6e38c43de502f8c761a5a816c5d50ba63c8a812c6c1204940ae45a84eb116a215c30a85aaa05316ac45a502789d616aa812c6c71cc5408e45a88590b4d408666183971989381e2ae90171c0e398a80fc8bb0f8625443e2501da02a17847b3501b8e1e22e280cc5a31169405e2ac8e1d0ab940562f185e71e45404e14f829b1cc140466198c351f5a1d3445c4eb185623ac275cc3d91d71403e1788dbb05ed403611e8384a01722cc0a683d102ed402629b88b29d333a6429088b6a00f218c45a500587920f3446350038c16183c45888b30076031a800c3d102920ef27ffc8b703460574220820103a93ff604f80a31cb93fee1bb83751cb93fe61e583cf118d3fde36886db1cc53fd645c86410f0e1b9c42a8ff38e2222e27f8c7bf11753fbe66187eb19893fb678a82f31fd71d243a78e629fd31df4499877e9fcf0f0c48983bc9fcb22dc10181411e693f8e1c788f107113f863ca879b11913f7e11a830d05e53f7644786fd09a61dd27edcb1b03862c727a5c6fd1e953f663398e5e9faf00bc4584fd58df619cc3bb4fcb87b23f2a7e9c8bd07b20f027e8c7430e82398a7e7c7ed0fe223227e6cacf15c93f2e11e828a9f9322dc28b86049f8f0da41ec83ba9f8b1c6445c4fc38caa206c7ae4fc186d23efe1ed83ba9ee721a47b94fbd83ae22da7ddc7d912aa1f727dcce371cc53ede27084d89f6b33dc73c8cf89f6724040eb4fb1840203c27d7c66f0ef93eb6619830718693eae7318fa98c761c627d3c62701d53e9643488711ecd3e8e47180ea9f43301c60d4f9f98f639dc63e4f9b9a2e3e6a7cec64111753df67be8d209f373df468f4f998fca1f8c4644f978a2a13e479d4f9590da21944644f938fb622f27c8ce3b1c7e1a327c7c1b1116a174c2e74f8d8c8a22ea7c5c58509b13e2635d8f609f0f159c2b04f858ace15ac4644f8390420eea7c0c6b5125a1aca7bfc68f12ae1a327becd1b1cf634727bdc6730df618bc3164f7989fa1f527bbc59b0b32397a7bac87509fa17127b9c87111913dc62cb85951cbd3dbe3378f509edb22dc0d38f549ed7173c4a585c69ed3156449e855a9ecf1ae435d88c89ecb195c45e4f63916614d449e85329ec3219c43788c89ebf2c6c0de8b1c9ebb1ab44ab86aa9eb722cc29986911c4e3c8a7acc64110aa1efa7abc1d9116d3c5e78b88b89eab075445b4f538716243c1c64f518de61e5c3bf4f4f8b26180a7a6c59310ea17127a5c6fb1cbd3d2673d84269e8f22dc10181de9e8b077c45b4f4384ae094472e4f419cc63c8c32486b29e7f01bc25a88b89e2709747894f1180d23c4479ec85911713cee734858b09be136279cc12907093cde42c88429e6b077c48281d89e670c141808e609e632214429881511353cbe73f888b103221b444f4f2d8bbe3c8a795c6110c262322794c6af12aa1aca793c84912c22112792c7b10f66397a791c6bd0d6e398a790c8b7087606b40ae81d49e3f120c35e86929e3b1e4c3cc88c89e2b1cdc78a4f1b8f121e0c4644f19857a)) (q (ReplayFast.packedGroup 6 0x3bcc5c4504fa09e2f0277ad1771dea45ec5a75177a2ee45e459c5177a2ea45dc5915175a2e245d45865171a2e245cc57c51719db645c45734edb9dc63b6c5684ee3a08a3b8c55e4eff9cce355477f8e90a08b3bac8228aaaa0ff055c45b814502b641fc4594f439aa2353c73280491e8600b28e9ce67013e01a40d28066a11b15c40cb908c9f17148c3d48e6909f2138c7c551d18c2639f43c7881510be226a8e7c8970989473644a84b8a397083c08c504986c201ca768c423045d412e2248050a07b111c1164ee19dc228ec81e904b14a13bae7708eeb1da228f27dacfb5209146468c89048a32b3ed48ca51c9a32246528e3ccc119a5471665f8cd2a387330466851c1997e33428dfcc97195946f664b8caaa377316474551b99862311a8dbcc2f188d46d66188c44a36730bc62251b1980e30728d7cbdf17e946b65f08bf4a3572f7c5fb51a997c22fda8d3cedd17953a9e5a18ea6a34b2d1475351a396322cb28d0cb171659467e58c8b2ea33b2bb4581519b95de2c1282bd05715b93b5682b8ada9dc33b8476a8a1a9dc3285c5164efb9a4a3bea76fcd231df53ba66928d289de3348c6945199a3322b1274bd1991585415e8cc9057158d3bb67768aaca333466474b8ef11dd23b7c7708a74a3333bb455851979dda2aba77dcd271df53df668c8f7ca093342482451959a0e4122850cd052141464e68190a09f6b33847da519199be3ed282accdd20a9463e66d90549d9b3364766518d99ae3b328c5cc9d209b46246464e8b98d63a2a767cc691d9d3e7e6338f9f209a31d27cfcf9f190546268c3918918c2413463851899f3e31fa8c3cc4b230b30dc8c1cc21230330348bfcbfd22fb2f9c845cbd11d53413c5de4edd971e3b72772cb8d1dc93b9e5c58ee6a0a32e1c777504f9de6413c8288b851d522e52828d0511745413e8278bb09d4f2d547534ef996a63be277bcb511ded414e5a68ef49de745ec77990531696422c5ad5053a0a62da28bdcb3522f32c7c8bbcb0922eb2bd48b9cae322e32b3476dcab91dc741145534eeb949e40f2822d04b208a3bac7718a6d149a3b6a822d0451531412e51c8ed1942e28a2769c9ab1da5411e4d48ed29df73bec8238ed11a65411e8238d3a9df73bec8258ed11a61412e8238d389f6b3ed467a904b19d53ed67da8cfea0ab4154679904b19d141567da8cfc9d9b3b34678904b19cd3b367da8cfa9d173a2c8268c789d173e7c6434ecf9d9e413463b4ecf9f3e3212749ce93209a31ca749cf9f19013b7676e8e931d522e72749d05117553b768278bb89dcb3b9476e8ea917353b768288ba89dcb413c5db4ee79dce3b947548b989dcb41445d34ee7a09e2ed2777ceef1dce3aa45cb4ee7a0a22e92777d04f17653a9e7538eef21162d8a777d05316e13be677c8eef21162d82777d05316dd3bde77b8eef21162d7a777d05316d93bd677a8eef21162d72777d05316d53bb67768eef1dbe29c47734eeda08a2a7281ed03d1dda3b9476e8a6ea07b411454d4ed39da640f47498ecf1d163b3482a516f89da22d28b6c36f117a1eac45d516b99da41f467750858f5e138c2c590e2a02330cc61a9011210945a673586770c9e18b28b3c8b7029a41728b2ce67095e12aa819c5652065458e45e841120f540d67359034a2c3399c04a807900cd457e05981a3040211040ae81e09f6f39a47db515d9cce01f4033515b9cce01a415380669ef739ac7bd4f8f834e3e3a756cead11653a061008e809f23215c3d688429e1f39a478750599c7638fc82c8f90a2b30f5473c8393052e0faa8abc2f7121e0be28aac4d30b0e3aaa8a9cd831b1a0bd28a8c2fb11ca0bd28a7c8b50b5a24bc2d54fa39f4603ba7cbc7b31f2d45367378092a2970e1445e51498b5222d28a3c5a71169451629e88b2a2870b7c45c51419cd618b289fce79104d44f63e088baa2771f5c45e51398fbe22f289bce7b110544d6739866aa2671f5445e51318fba22f2897ce7d089544b606488b0a257180445b51298bfa22da893c7171171449638988b89e5f1e6c7974ec789fe3b1a891ce6b0441448604088af0981447e38a88b8a23b39b4251511b9cee1e8a88cce690221445e16e88b8a22b0b8445c511385c622e2888c2e71171443e73b8366a21b0b9445c510b9ce2144a884ce6700cd441e06188b0a20b03344585103818a22c2880c0c7116143fe06588b0a1fb399401650fb9ce6093a87cc387117943de1c788bca1eb0e3445e50f3871622f2878ce7907d543be0be88b2a1db05dc45950eb9cda0172874c1731165439e0bc88b2a1cb05ec45950e39cd21362870ce750431437e3e188baa1bb1f1445d50db8a7222ca86cc5331165435e29d88b2a1ab14d445950d38f8e22ea868ce7d1135433e30188b6a19b169445a50cb8f7a22ea864c1db116d431e0ee88b69e6b3cd445b50c59cce12aa861c605116d43062ff88b6a17f17ec45b4e7f9cfe114285ec3930732231a85dc5d31ed541664ac86929d2b00f424288b29dbf3b7c74a8a531496292407e88b09d2b3a544588a2714564164509809d142942e610081e09fa330cc7e88c34a16f22dc2fe89410c0142d60ba88b2a167097c1328e5ca16302c40568e5ca15f1dd44ac877aa15b082402380e6a1572b242b68aca9eb33d6445d50a99cfe10dc22850a79cca19c4248847aa14b22c404d80fb018d) (ReplayFast.packedGroup 6 0x383c2e5535d867e0d0c4634fe5916e02647f2535b8d62405c791525da4ba22ea9acc235060245429abca4b01fa292299ad33522614d5619c8330a6a722ec27493518c6e3fc29a7ce0b1bea397a9a6c0a9014e1dda964d2c911714d2e06080bd22854d260249347806243f29a2c78d06721df29a1c8bb1cc648d431e8e3f0d2d4d0643b841f05f548b645a85d324594cfe45a85d309d240a299ec6550fc14cee40888baa29322cc40784eb1ec5388e8668e2322914ce611c9122a66f387c2ad53359c6e44ca999c5d926214cc645b81e7029a3d5a997c56509e23aca963cf23258d4a6e6018c1918564a6a996cf231cc618f434b532b9b2643ba994c7a510894c9e43a9258a58b4b1434b5325a0fa1aba991c41308053ab6459856509ca3ab44959144a64321648a4531f8aca398a98ec63122814c6e58d85db16394c6645a85d509664c4298bc8b50c2217448a7531598264c4e6138c3ca62322d48a3893522913b865138ee09da701b48fe52c183ce4b0445a5047a08e3a54769530f97862f5a986ccc310063312985d12d1ae6440a984cac903122b2a983cc33062630d2982cca319714c0e45a88b91c3212cc81153019172190c454822aa5ff3bc476f52cb9d1e13f496552fd959215d456552fb95e62bea97cc35125ef03bc8078f08a5eb080c7ab4e159636177458e4feb98663fac61a4e199c32385488f52f3916a13943089028a5e313c42e78e270ab54bbe7e28e171fe54bb611d914aa5d713c485d52e98c6a4502973c1a3034a3972972c1f91ead4b8e03a914ca5c322ec32088111c054b7e35789530d614b7645b81e702823d5a96dc92d1e814b6645a85d325794b5e564857115954b565c08f8d17054b4e62e91f318bd4b460f581e5118d4b3e7849100a59b136c87152cb9bfe158294dd1b923ce46ec62a91bd1d9e4a6a957c5d1255d4b2631d86971c7a3f12963ce63205e18ec962c92b0d294b0e27487e9219549662e99258a58313ac459502783ce22cc0f6902711694afe79f9102a57b22d40f681e72052139445952bb9496292408081071cc14ae68718e5ea56f389481452b587ca39fa959ce631e2a192439952b19d3222ca957c5d711914ab66158c40a557098493b52a9916e080c0ab8f54a54f0f641e252a58096482a7b6c2011ed94a8e7918e632543192435a529f8baa451a700d0d51c02435a94ec93520114a6e8e08c95252e329c94cccbb19994a5e8e4918f1efa464c7788f9b1dbd3f9645b81e71fc949ce0d3927f126249ca94ac5d51cc54a4e28a85191cbd4a4657d8b0ea51f1a444a68692a51b12c4862528b87b649e2944c4b30e354a1e2ea84bd0b954a167358e9ea5073fc471290d2a50311fc74d527f89e2174c2e6527d9c5638842e64fab8c82380e3478e030d2d3c5e45c8f171e2a12cc7d5527b917219044308ff2a4f3055c1dd527782ae0f841dd5275916e07940fb90c8a4e713c47c7527181660804073526f917212cc91c526da19a3854814526b9176487491a52699172218484f4fc98c163f22933c6830cfe434a932c0a1014a3972931c60b2482181a930ce5f24923a6a92fc1ab035247c292ec4e91006432a92dc411083e210292cc4f50b99495e8a582f109fe02047b55255847e1cbc17852538c16494628b86069c9b3934464524f828a3efa926d07d07b21aaa925c15d02be3ac2924c5250a46397a923c527077949160a48e5ca48718cc32391409c0f0d4404d83309f773eec45e4e338d561abc7198e06a483147c28e8e5ea47f120474d523d824a446291dc8b90962218491c4fb78a3a3eda91cc8b90c82479291bce631e46192c35a52359176434c86e863d246713a47314e3ba1ba38ec7f852318f0a1e2c7cc522fa05a3c8c916c4e9228d3b2e45c92151d9548ae3d387a91cbd48a631b9140a44f22e425991491c32447a912c157028a22cc3058e992185488e31a9168a4271e9c9095221882a1084420521f8316063c799521d8fce1fa4731521ba2da0da445d921990ae210a90bc63722d1485603788b0a42718e48b45211877a23e41e2520f90ea22f2906c2232245482e01880a5028643f2904c23b2245481e30788b101423c0a902c1ab03523972901c181030a3cca900c1e703ea44aa8ffc37306e23972874d0e911ea42d28fec181030a39828fdc0b306a20cc28fcc1ff03ce05040f04fe39fc622f2803d007117547de3d288baa3eb00cc0ac90fca3e70d143c888b8a3e3099c1348e5ca3df1eb43d78e5ea3db160445a51eb8f5a47a63269140a3cf31046218fad184e302460951e591721e1c7f951e3916e145c30590ce9e6322dc29284d5217d39f63c58e7d0c263cc28f0c8b1220a238488051df917a1074093914aa3bb01b489651db993e32d2749cc8f18c63a4a8eccc391899475e8be8c28a3ab303c6144e91981e308a8b9cbe917fd45e68278bd2a2f72efc5e95051977e2f62829d05320a13bce5908b369ddf2c8459e4ef5a2e22c2a8bfcaf71615461e57b8b109db73b6c5725045a08a2b028c4caa9158146168228abaa3172aa455d504da09a331c8c58cb2a09b41348c58cb6a09b41348c29189192141368268ca0a30b4614749918718c946168c19185189d460e8c09183187546068be9181184945f68be917f182145f6845917d1801422e754908b17d53aa68278ea917a9413e8278ef51dde))) (q (q (ReplayFast.packedGroup 6 0x10a421783f907e60ff41fd942b07560e8c66a943507965044a149057242a5054a1b88b7116a183c458803521de3644751804103fa05faa1bd41f2232046c7995215916e5044a14905711760f2c16382d1242a50dc5528eed156e2afc1e8933b11762eec73488b715be39b46ae8d5f27ee2b4c574942f223205ac08a8b47116a2bc442b86090c1a2bec8a388b1144e4aeca188a151dd6462c7e693750de61e5c8575375a30e307c7d693751e961874798537596622b7c9ba8eed156e2afc56c8aeb15a62ba45808afb162a2cac59f8ef91dca2f1c50a919b233e3a9c8d38c991176302c6248d1317f242bca198cb121ea4db45e7866f210e41cc3cd91af17b628dc7d08bf122ea46cc6028b272376305c59d91bd18563bdc6208ee718aa2f0c7678bd727a62fb46538c0319764c548e38c511f3e4f546518cb9199e463c7da8f7d26ee3e6c850918d199233143ff87f9119150de6ce88b4a86b10ec45b8893116e504445994191169367673488b7283e215c307911928465094458884d1e963cc47998ea320be36746cd80f921c150ce45d8857116e1e949358ff11c2218dc862861d249242faa18c4d72836504aa17c3cb1b2250b6751819903e243bc01a88b0a85322ec1e582c7242a39a445b88b1116a503c42b90b72806135c26a84d323de2134a128035283644040f78ea2a82b060c8fe8317062a3fe2a03d407116935ce28b90d6a83322dc30e91e2a857485421d88b711260fe41fe9411285610ec45b8893085210bca0c90571166052445a88b1006a502c0cc819d1d45506645b9411242a50640a4940f117641046b990b709ae5052a0cc8b728225064459542ba85622dca089429116950ae4599057208222eaa14c1491cd222dca0f88bb10ae508ca12884d1e96509e30e8f30a84b3ccca02920ea84744643d288bd023e3ccaa10cf311cbd507e0898f32a83b1e94439884c9ae735dc6b990e6a83703dc4585419916a22dc30e91e29ef7191c7bd54178c3a478aa0ac8b1242a22cc01a91e103de503c873819d1d45503e45a8115281d504e458860b0c1e22cc01a9100a823162445a540fa19a215c45d540da2de439aa05c60b0c1e43b2a04c8b71b2218748f190e6a80f16248205405823e052488c516fa2de22eaa01c4d51e9550069fe8d71201e39829ffd08717d938f634b8e031c7a398a9fec0f500ee03b29fdc8b70882029c99853f98542029c1a79354a7ef2b245658197033e39829fac07f05e14fce85a8da121d94fc606c80d322ad4fbe27f84fd1d394fb607c80fb118d4fae151823b24194fa66e28e60a7cf01f48ad53e5888a10ec42153e3829642d29f0c339068a19bc7f44eeba6ae3baa88bc8b9222e24648a153df8f1a0d7418d877ea7bb39c47314edba19e24cc8615185a3de48a294bc8bb22d632f48e393a5252d4dd69bd9374a08f4dec55b88b1208e289c8c28fcd26de3b6a94dd16b25a64df45f98c0517da4a6a9edd16b252d46468b59190a3774b4c8dd4e93a6fa4b4c749518da2d646327cfd2d31f3d465e9bd9196a0a74b54829504fa6f64b549bc904f17b13b9e96a8ee69dcb4b5477251a7a5aa469a74bd37b1d2d3bb69bd8eeca08b4de49bd9044a3334dec8cc517da6f24b549bd917d18453aa69bd92d526f23aa28bcd37926f64b548bc4ef5a6f64de477a5175a6f64de48ba5181a6f24b549bd9180a1174de49bd92d521162ffa9ecd37926f646128bbd37b26f245da9ebd37b26f23b6a771d37b26f23b8a775d37b26f23baa770d37b26f23b828b8d37b26f245c4588519d9daa46728cdced52335475e9bd92d526f2475a8e4d16b23913ed68b58fb4a32b45ac8ca5055a2d641528c7d16b231d46fe9be91bea37b4df48de4ecfa5a63b3a745d2d318b63a2a9ead37d19254f4e9be8c94a7a322c404d833322594f3e20c83d706aa082c21a8e7ea79b22c407b803522094f2e0939118a79308ec17853c7a16a35d487253c59d32053445953b59172397c9da86351fe54f0e0ae815f1cb94f061e088fb07894efe2f485e51cc53a8645a857b0baa3a829dec35901da03ac03d80491cb94eee45981e7029a42d29dcc81d07753d9611f8f64a76f43fc46d912ca23f193c9745125a24a253488f53b58dda1bbc72f53b390ea4ca642a9328a01322cc8a2893720114ec6184830f118d4ebe79f88b4a75b164c43b8840a4b7164c92d53ab90ea13f42e653159172302c7d69314a7531e9490e90dca74f47bc9c08e5ea74b33346678fef196232e29d1ccc326c233129d0c8b704020264864539fa6f24dec77190ab1f994e761e8814d27370ef448f83bea73322dc0f3814d1e894e5e1478291118d4e563cb8780a72719d49c8c7870eed4e3e1e8814507814e3684a8bd717762f0a9c5cf7d23263e6c9bb53898b8e250c2e253878cda19c472f53858b0622d29c1c7eb074222f282bc60b11694e0645d88550c723fc276ad37b1daa4e0455b937f26ea415a9c0ce9720ad4dfe9848aa2a6fb32248b68c8aa6f729a445d916f14d54de682388b0a5a74b4c45853779a563bea9baceed23314b7645b809904064b729b9c14d07b20f1a9b8c8b10146079c0189102a6df42ac552536d917a08f49b5c3d922954da60f692c121994d9e41e883522654d9645c84b30e9e406a9b1c2c30582440a806d00d11794d8640188011cc54d7e45a85d52622) (ReplayFast.packedGroup 6 0x4b8e78492e29b7b452c6de90f4a8eb22ec2738ff0a8e722d42e99310a8e31bc437a8e5ea8df1bd425f90c4a8db057c6a7825d0066517aa35c8b7111e397c7bb84d3217d51a607c80fb217a3c22844cb2b21122c1c5875467916a216425990189fab1e1c37393931faa397aa32d0c711d63d52a31d21d22614e463739390a8c30dac904545f9cba3ff487e4e15a6363854731545d873a231aa2dc519214d51660558fb8a8af2c6c9df8b1ca8ab22cc0f390eca8a70c447a45451833206744634fb980f644226d8c095012e39726d6cc41199a315465d8ecf289f4f4c6534d95847a4542a25c07f278d513621d88b71126513445b944b1cd236547a550d18c1a202c868544da89a10ec45b8893289639a4a278dad087210ec45b83fb07e60fb46d8944b116e224c7dc544fa84e397a7dcd0af06ba3afc3cb8f4f05ee4ebc7dc544d9b5a0fec1f983ed087210ec45b88931b6222c437d8fd50f0e50247c694190f5a22ea6d6c43b116e134c73484d51cbe0fec1f983ed1b6236b4a0194190f5a22eaa25c589116951264859112a88f22f41ed914aa81f4ebca075439917a0f6c87a4d9d873e1fac45e520f89aa134c72f543581ce23a4074523d82aa48f27a7c78d0f0e444a9a9c8b709aa4d4a7dcc081218950f62c9944590ee21326bacf6522a1506633b91410c9a19448a84dad89aa39a42698e5f11623e3431a9408a78f0bdc48682f4a81322e488888e122294d4e6ef8ddb26a622da6cac8b70c3a3cc2a15c07f05ed36c66d8942b117210e421d88b711261e1c45c86e71d7d4ebe9d788b0a16b22cc1e890b49b234d847368e60a84f509c45b542386ba0bc29a9c60b248244a2978c59310ea2132911ce6d061a398285ac03b216936c6a1588b91cd210ec45b84d509a6397c6d88f250dce488a6d8cdb1087622dc26a8e6909a6397ca1588b90dce224c1fc83f325e2187445a858910b2478c45983d111764cec33987870c6a49bc8f7935328454bc645b84d51cd2134c72f88b9117647bc97888b5116e162442a8639117a1b9c6c88d95023e18748f194091b8a398473693c70c1e427499f83c11cc619ec92154239c064d0a978c8b90c721b9c978914aa81343dc978cf651adf19dc8a0543f824a452a6d8c439087622dc458942b112610a421783f907e60ff41fd83b1074636c49d78ff5117536c645b84d51cd2134c72f88b90dce36c445c86e7116e135473484d31cbe19cc3c38fe90c6a41f445884d7287e22f41ed83d31ea235bc1ae88b71eca1a9432382f1010201fc2c9861d25e25024a0f88b91b223a7445d8dc5284a508c7305409a23213fc7b4855b1ed617144598829116a00ec70c908d281135be8a0882b107e3f14188830b27da231c83281ef116a505c4594db18ce61e1c31a8fe9287e22f41e9879b0f2a36c4188830b0e9a231c73a88bb230a1a6c6b786969b6322e47e288591169505642c90cca073020403f90389adf202c40288c8a8471d3c7368e62a83f22f408f91191b4a3a72a1fc6e71e4a488aa1bc0812071509645c863910aa3f12a15c43b116e224c214842f07f20ff4a159425286e0ec4a1f88b709aa39a42698e5f1162500c339941f1b22508c6b7941509ae36c46d693df2615505645a8589282a07bca0c88b2a82b22dca0d93c7282a478c6ba94449adf22ec8f78ea307a6485c45e5423a84622d2a0fc8b72232507c45b84d51cd2134c72f867309ae500ca0d8d6f116e39a4a0184d509a6397c3398e6d116250f47348e5f116a04540fa8589117647bc31b918510ae49b4814913d1c563ee2a1ec8b3116a162430e91e29adf50549e6930b1ade22cc9ef8517287a03ac82f8f4ea83f507c45988b50b1250d2a1fd4370762509421d88b7112610a421783f907fa50fc45a919b116622c401a920ea87f22dca1f88b5116e42dc8cd860f11663674a1c5445a0be4382a21c6532281508ea1188ba9b5b506c26b8db11b5a50546b780eaa883215c426543f8b1222d2821ceb70f2e19e4821520f916e22cc9ba88b50b12502c85b5437a84a10ec45b8893085210bc1fc83f307fa50dc1dc920f116e22cc45a85890c3a478aa1ec60b116950be3d69432a86b22dc30e91e2a41f50dc33d8e69116e22d42c4920f26ea22dc2c48e69286a22c401a88b70b125022a1ad119286a0454a0184d509a622ec72f885723de213431b9185227a3d943e7914aa41f507c88c920f117650bca019422a877135ca0d93b6a873507c88c54338ce648a28cdc8b70b12182c85b5375833206747515435916e18748959435281550be45b85891b3a183c85b5437916e0f040a488b30c3a50dc2c488b4a86f478c45a4d9d9b2a36449e390e51b363ccaa12d42b087622dc4498429085e0fe41fe83ab284a22cc6ce861d23c622d26cec58911694d4645d8e5f23de4d4290acf4b109950b63c68787228541c63399140a82f505c45b520fa82e22daa11c8b70b12364442b9423109a3ccc08f920ea84b39a445b83cb117650941e58e69116a41c445b8d911d4650b426b9215116141c688c816b02da22dca0a88b50b1222c4751810320e2441aa12d41f284a22d42c488571b3a508ca01884c9b3b22dc2c48d9d216d41c645b90710c3a3cc2a0ac4d72836441290ac1ef279950a6092920ea823417c2e6542d916e162485b860b285950d601a88b0a85710e421d88b71126)) (q (ReplayFast.packedGroup 6 0x22c49f992ceab2b22e442c8ff2ab270c9419482f0ab2322e47308f33044a44329eed3dd1cc1563e9d790c50b1a22d2992c3d92649563604c80fd01d9562e1199122ab130bdc17a835d1eca1ad2769d111222608947695587917a08f48b18d9f229544be203912eab0b01fca3e5583916200d48f0558189ee4212abfc2a90dd622e2abed50b1c7638ac73154458de651126c3c2fb1b0e0bc2abdc411083e2122abccf29091e48daabbc8590dc2211279bc6e71e6d55d644786f3108155ce459803b27754dde6098c2d2372525c8e091c91efa4ddc7cd9193231e333465d944f296a31048f39571a122307a97dcb292112424c97d556f916a40b48a7556d809a3a22a08cf571f665042ab5cf23205e120c94755699c2e1c143818e3caacf215c45a4d9d9b3a4e0c73054a9891e52a29dfd3bf1169559699d901eaac70f440a683bcaac3555c4b195529c6719e4719555f97c61b2c5f2555d964e2bc48bf555b9932328aa9fc5172a7e491aaacd33b219536469c18d90a90f3804a4390d6aaaf1c1c38290caaaab19e424886aaaaa71c1c3828ff0a27722f48998963227555463c3866f1fd13f262bd88b70c3a505c4998fc8a5ff466465788bd230e2c9459d8ef717862f5c5f68c031826309c61e948f29c632ec8e3917f1de6414c8bd91731d2247646528cb9199e463c7da8f7d25fe3e6c850918d1992332c7f78c9b23b5553e95388f71f8d45168a2892b21ad553645a84b10b1a43327d7c7871f5d552e24785690ab9410e4478ddd1bb613548214f1d8ace15ac78e4d919b3a3642aa4c8bd26d60f64aa3cd9f21ed55164478f772839550e1e8814d1fcd4dae9b588bcaa8337746f0851509c213dca91553f87a222caa9ec88f25e154ee45e8129288d3ebe3cb8faeaa73537c86755378c12186486755358b16163472f4ff797c63fdc5f2553389ca174c2b2910aaa6322f41f38f38aa5f53c4420552d80fe0d44178552b83ce22cc43094a2a3332d24a6f8b46a37f46fc8cc9529157d46668cc8ad6aa532b2456588ff156d549e5fd8bf905521bac45c5525916a215c8665523a3de4ae2a90c8bb09d61904a8fd0cb2a3b258c7f8551ba78a491c45b5519a0fa0eeaa8bd07d07b244c2a8ac331067a0ccc46355138f4a53926ddcdb91b76443279cc8bd08263ce2a88c67525014a9e1b492a6aa1f05449a4550d91620d0401d90829a9f36c46a7550b917644f44a790dcaa1302047b2873106b20bc2a83c1870306231aa82c44102ae0782a81c8b510b21604988550186a235c2a7fcaa5231222cc5698ad526122adc8c554fd916e029c0f38fb3916e3ecc7ab4f6d9eda22daa7dce231cc553e631a8e8d228153de43a858124b24a542e654f5a9363d2c3ba54f3987a30fc8488c1f1d2153c615486e7117153be3808ff0a33f1b9c8cf54ed831a064479950c7916e3ef447690c6a33f2154a7252ab88824aaa8d1d1a3233e2c6c58e8b13120e2c1aa75c8bb10ae3fc2a74c7870dce1e02a73c8b510ae49b2726c1a72741394e7298e4ca9cb210c4a5884a9dcf11144478fbca7a72f8c36c8be4a45f48bc45a51bba3764f4a745ce8b27a546f674591bc9def3bdc7734e979d2e2b5a8dfd19915b14f4e9e991bea9c74f4c6544edd9f3e30e46294ee59dca4b5476e8bcca9c33b945e453d59dca2f1a7cfcf9f27a93b3e62b8ecea96302d4a5854dfa9be07d445854df9166185445a54b9a3e252e2a56cde929594ce66ab9338a5c7358c97151859bc646129d4d3a911754e9e9d388baa4e74e149395227a44e22d276dcedb116d53762c48f90a80b044ca0254db83ce07b496090d69acf037c6b380d723c14d2604b9348a23f19b488f54d983ce07b496090d4a4ab107c92a51eb8dee47aa77fc8550f4a210a90bc7a7242d47d612e91f4a0f322f420990789a9f353c77f5495808e52529f5c25906d64faa809c6c520261b2c9ee542f8df650baa2dc48128b551766618cc520425172a32d465116d48f61b6923ca24b449445c54d78afe12b425d90c4a9ab069405a82b522b9484e3729212a9a73e344548228a9a33e3445482269d874ebc7615189a32e46228eed1dd1161533e2228846a99b01d407654a18afe5282a65d05f04024e22a64c0ef11da03a2a63c859108d531643b8846a9870dac1b68e5ca983162442154bf8c82218438d54bd86d222f2a5dc14d116552e633d87870ef94ca63708873265152de4398f26a96b315476754ada95a22ea99cd1ff267138ce2488e32a96713dca5554b1816e3972a57c859108952b690e84e9227952ae27190e2a95315a42af52cd89de4b32a53c5812889529687f88eb220d406645a90192199528e45a861509d640649b454a1896251baa4fc3530661527605580af1cb9526e04e88b0a93303b446f80eea92f46ec8de5495812e050c9a354939dc64f5c7e69309156d524661e948fa7aa31447cf548d8ff2331298fc569263d522e1ed88bca91316442c78e5ea90f38a473153a5917632646518cbd238e47247be93771f36464c9d2918ea90b2f8c48b8be4a3b347647495483916e145c30e90ce9fb319d47ec52a18f2e4a82a40c43f112622daa3fc5cb12761722a3ec20101d951ee0a3814b1cb94ede9db88b0a8f3224c45b501992864062a3bcb0721262c3c5924f5f917a0f6c879890f28713bae4588a271dd53f6e7ed8f5f118d) (q (ReplayFast.packedGroup 6 0x309c74594912ab559ee59f8ef8acf3330c6ce8cc4a7bb0c4c9ee5209a41239729e4c4111cba3c149e4567795a6580ab3ac2011e8959ce91191d8ace3326460f8c2b2372525c45d8c1323ce309ca5a8c992bce513c6618cc5261a4e941d09223292159be15d965aacdb01dc18982f2acd7423456553399e0a4ce472e566997da581ab33c03b28a9459625d9164accb1e1c9078ebe9def2c9477b5663a3163f32b30c35d064a3fa2b2fce9500761a3ab2ecc33186a4134188830b28a1596e03d82f09def2f5c59d8ef71785596627a87e909d2174c88550b1a1623ee2b2bcfcd15f959567e6917ea7a72f8c5f293d30daa2322b29cc33186a4c1c9ee5651a1423e6ab27cbc517ad4f763a793dcac9b45fc779564ba91e2f0c61e8bd72c93309cb23cbed2c0e304a9bdc85526f559167ca884cac872b2456593f71cde4de294dcc1f16264bec59f8ef927aa2c3c59291ad17b62cec5f88ef71e5a2f0c8d88bd7253559066139490ac7f2cec77b563d9f9a2bf458753e985f6361c9f4563b846e0bc2b1ccc2b2372479ca4b9637a96a4704a278cbb199a463c9c550ad80fe42b2a58d4b103c1414e55288b3187a53cc98392d322e64fdc8bd9177a2ee414ab1ac0ad00f6039a94cd29927b558ce30e932eac63190442a92eeac5f330cb008cc4ac5b159427390daac570ae4a305297982a309ca799297187958a60f790ecac4f13eca55501d80ee52628fac047012e47d280ad0152039508e7b294229dd73bac72e562580663d0ab11c2b30676029c1984dd19f463744a1a562180fe50d2b0fd05f217d37466e893ecac3b0d74a3e551189165442b0dd1791d5245cc84a8bbaac3345ec8b94e319c6a38c47e25617a1aa4d3c80c4e19916a12cc70c9310ac2b15f42bf8e5eac271cec89251839e36460a81fc8b510c240fab08cb1b0bb22c726d5cf551b563ef2913d2271cc5520e45b8593290546668cc9181183e42448ec560f840202cc7aa531d8c8e4c72b06c2b30676381ab05c4f721c5406e320901a9f9f3f3c89f5609916a21842759018a6fb2adc9be4ecd8b0222d29bed3d926f947a631c91e8a09b4c1c73092d398660c3461a537d9f9a4dbcaf151839fc21e02911cc33186a4c1c9118feaabd70474af5537b8c823fcaaeac8bb0c7e57529bcc5710aea398a96ac8bd243a44e47dd864b09ea398a749c4f51f754cde42c88b49c4f389c99b508b8b1616349da4fd79fae422aa49d17922e54bfe619830b186955e67919578a5cb22dc0f192e4a52f3eb460453778baa174c95786c31cc53bae7829034a327464c7cd4ec189263b02addd5bb1dd5579eaf39376aab7579ca71955b252d549eaf3952725fd578eaf195bb29253e7ea9395e32b763e7a8ccd5272b76578c8cc8e9325aa4de49bd918318994e96af393a4a537549caf3929aa08f56ecaf19046a73f578cadd939ea7b7579c9ed516baa4e578cadd919922d64dec9be92d325aa4de48268ecca2e7549c8b9504fabc656ec8cc904ea363549c8d84fa1aa4e3e82822d5bb208945f6a9395bb2bc646648be5179ab76578c8bc4ef5ab76578c77a5175ab76578c8ba5181aa4e578cadd919923014f66add93d8a2ef56ecaf19176a7af56ecaf193d69dc756ec7714ee1ab763b827e6d5e31f9945c6af195bb22e14676af1919c9dab578c76a8aed1609475ea9395e32b7646648eb4f7dabce3df27cdd5e71f35581ea938c02ac0b578c5755603abc62ba2796d5271809407680e8f2d1ecd422e01f90fca52b174c94a4ea9abc6549cadd8ea922e65214845538babce46549c556019b3a39bc9b055ff89fe4db2afec41d2a7557ee27194eaabf345fc777ceef1ded530642b94c0aa5f211c4b2952eabef08ec17a55f586ae39faaf9cd99072157c66d38da521dd57be32095b2abdb047caf5c113223157a637394c6a90b52145e755e7abce22f4689887d1a29579e689841f1a29579658a9088a9db417c0e6912aa43f487ca768ea2a56f38ac95b55e395be4e1457055e187a24842aefc8b70882459aaeec7670eb23f12aedd44f1975576633b86791cbd575e78d8fc4abab22ec3f390d2aba722dc100949d219149160a892449de73bcc82951d380fa0a9c8e955d19cba3ff4782915cab9f3a448ec55cd9036192c33c84910d61572e32586b0ab930be447382faab8f3ccc15282e8ab8b08040a681e7013210ec0f055c3840202649cc55c1ab7628dc9ab8ee2ab7f4cec1df55bd9dd656ee509949b1429557657e8b0f2ab956e69ea8bdaa0e31bc483855b78b0a161c72f55b59ffa459aad9c8b90f0e3f12a1fc3d1077d47fe45e91ff047a50faad8c0ff053a443aad7c41d00fe0bcc7b28235047a3c24ad786b0ab4701dcad153e3916600c49f153dd861a1d249ee55af892603baad6ce9500761a52ad5c8b101ee560a9fac41d27e956a6182807722ad569e45b8589216d515e03f959aa0772fc481d8be317ca557c5e186c528ae569677b8b251675404e5f1901317c9568e1899156ab4310041fd8fbcab3f0a8c72e559d854a53eaacdc2f112320bcaaccce290ab5362e6c58e60a9f73ccc9ac82f700ee398284dd09b29f544468a18d8922213e7e8cc8f9f26f64b549bc918318a53bde8cc8ef6a0a746648294ef9a3323be28d2d19923493a9e8cc8ea69d5346647545179a33245e2845d1992115565e11e8f80a59f) (ReplayFast.packedGroup 6 0x3a2c51b90529beb5a6445a88b30cde247c43087870c82373cb65923b24de19041de8e251f3a47bc41c8df527215cee13d827921055ce69d796df220a03547ef5557911e4614b749390ab331e1c32096cb24f655a427484f12b32555ab9bc66f0f0e1e5c9399199ae664a2639d9288ae673c8cb9992a2a0a72adc55288b32bc6414c8bf948f1de6538c8bd8cbb22e6471c8cc8f9aae6b1cdc9398f231cc65cce24792dead335a6448f8dcf07795a6645988b1116e079c6e786412c565a6499d866f0f0e597c86381af035a3a7c6b3945eae6302649ac8f0924d15cbe7c58e5ea573492495c572da20a4edc74a831f1f3a0ef2b95c9310b9d5ca691594331cbd38d671a8e629c4b4cec1e890d31fe2389471e57279cea2322b92c8552dcd5c8e99d8696ae43330c662837d2cda3642b87c8bd1e2a1c7c391970ea8571054a15571f9cbe48ac2718ff0ae3b2f5c7798bc4ae373a7c0f381e0aa8b410caa257198af64a548a7570d8caa1e5c7c5970ca81f503c87f5717a30e5abab8ad33f245a537c9d79082ae27403c9674e8fa4923a3c72f5711a6ae2a94459917720a645eca47917329c63a4465d91c72dde46648ec8b3125a6079cb6f5703a9be079cb81570f89e644ea8f4c79720863f748f791e91cbd5c36aaa8e5e9d1f124430e8e8eadc70254b715461a7e63982800c3d1123e0ef480081511e0a518472e570b8af64a542d750e389ba438ab84c2c105920bdab83c8552a793bc67788edeadc322f427e96e0ae0b22dc44796e92d795c0e45b857b0c3a430ab80d49d21715bfe447885528895bf60f791e0adf7173c498927eadf351dcb1f569d83ce0504b4e56db880e5b6ab7bcee123155bd65ed96f397e258127cdcca51972333c8c78fb51de23e6c76f56b1ad62304ab3ecbdb17e23cb48d9967cade300ec19d9102ad1b4f6c61e968d199959f65eb96052cd230acb3e564d916a2bc4849964cad470c4c18596a2addf329465c8ccf231e3ed47748efb1f3759448c68ccb1932476a8ccce9123323e6c8ec56ed97765b3ab75c2a51d460bdab6ccf8b2db1373e45d83fb07e610ec45b8593087210a41d883af1b9e520445988552dce22f41e9942711621e1c75f949b09a647bca22884d28c2190433795512cc222d4b74918528323d9434d92551b0e5134b3795ad1cba4d1c069926903de3a8cb4095eea4d3441488091e1275e49a2b74c4d3241e4924ac056e78f4a54f2b72c7972aa15b8e03d80eeadc322f443d865522755b7e9f98f0aadbb0bdc17c887d1eca44eab1cd3212c715b6e45882d705b610149f693b6adb3484c90756d7985a3102b6ad20f27295b4e7b28fe2ada32b240cd8acaad9f41448439668ad9b134c9ca56cb8f0e56cc893c92f224d4e9664c9607264230ac62094b5289e32ec9d291c7291e472461e8ee9184e3bec60a919322e6463c5f2955f199a0a7cb17566bacd62b227bfccc31b2233129bccac926f22b2a772d4e327493b4e45c83411da547fe6aa8d5123fd353e6aa8d571a9d53e63398de529f155066f285952a8151b66a98d5128d946968d28ee49d4f3a9c77251a7a34a469a8d8cea7234d3ba67be8ee89de33df47784f2d9e5a46c2990cf2d183158167968c169d2f3a5cb0251bfa37e581277ccb411df1580e56a96029e7f107c43e88bca2b722d4884915b1e7e4c8445c547b813251eaae8d2e72ba155163799544a117251c8454e199c3222e2ac4d3c72b115af6b5e88b6ad435a8445c56a9ad5222e29bdd37b117158b6b1688b2ac6358c445c51e98dbe47a2ae2c1a72b8957f6afe88bcaac3558445d4f9d87a24cec7ce8f7e9c9b393445b56c9a2da11141e154ad9bda52b2a1dd43b11614b8e6b092e2a30b377c8c256c78cf609aab13c7a92c4d589604b9624a9db526ca7652cd8a2a4b327e4cfc9116d3d4e7a988bca80b0db4a024fb78b1e1ea427d8fb69d8b45bc7625297a52e4c52b62c03501ee061402090eaac3f039c938961ea72b1e1c9ca547b83ce51eab61c48b25015b06a6f81e722514a3625f928cac6f525c6209636ad6b21ec30e96b4ad7f18742bd8606ad7b18742bd90bead772c9477756b9a7da478294cd1c125315ade7e69186ad1f471cb4750a1a89e328c65d8cb9199a33248c790a0ad6b13f49c45313a6263b3ab59d5ab1e65439e87288db21cd53fea7f9602ac0f2fbcb035003916200ec801910103ce433ab11c43d2c4551eea3d90b8ad632f0cb4256afa1262c92913ce130e35388e45a8e392116388c9134dc99b9259fab56c08122ad3e6e96b92fd1fd558066618cc527465804ad5926ea1433ed48c68f7d21423ba47cd8efaad570d64b3756a98c761d24ad956a7854a54341689150a9e745cca7956a58f061e543bf56a3a8a23982b4fc07f2c42124cb4f56a189661d3c892569f85e250047b28e711e461ac2b4ec20303c137f60368e60a39f473c8904e059c0a37f42ad569ba1de45bc7f85699916e519479a80a31d3d407e04085ceaa4f4134a935139917a1f9c3259138a46748cc80f569780fe0824a1a56959af2440ab14c1832c515a4ea718cbaac470d3c1299622ad233f34a9356278afa589ab47cccd27b55a3665d8ecf289d5a2e7b2959aad1322dc7fe905ca7ff4ffcb035687916e029c82e568597ae59a2b2dc3512cb55a0e6198c352d030c2cb3fc311118d59f66208c13296a))))) (q (q (q (ReplayFast.packedGroup 6 0x22cc9648787116a49ec9d788610c825b2caab907d2e4218742bd83d923320d44458809b08220acc337891f1b9e22cc0f393cd2e5a5bc41338269063e3a7c84181e12b5a035435e9736ade31e1c93d93af0136079cb78886124de48ec32096cb0cde18741de933b1f3a3894acc8df323dd4b26964831f276e03dc6fa95691e4537d604d88b510c256b495f97151c62537c3b28df4a5932184937923b0c825b2c3378787116658341de933b1f3a4b24701965f1c7a56646f98ec9252a13c424491cf0b9d5ad683e96b5056619043c38861117a13f47c58351242e3a3cb6e923aad6b22f427e887b2d6a1cc489d5691900a3dcab6dc8610c821c6c9d796db276e0ba418193ecaa4f07cc897556989e255a26fac763225538c61ec93251f02123c7188e62aad31af481693dd2d5a173ab9bd3dd05ed466633787870f2e4664b7dc4f10ba65beab90d557116a22c46e788b32e4222dc0a69687035e06b48f893fb014e079cb15973720b55c8645e84fd116e0534b4381af035a47c49fd87870cde5c82aabd557117a5c94ab456dd8962455438d8081060e5b72a11cfe726760f449618e3cad330ddc7fd8f051f71489e7fd8eeaaad3555c45a88b10f0e55a4337907d2dc20a9445988b703ce053445e84fd10c219046e78099218e4cc49c2905f244e244cb4c5227a44e508aab4cb332aae312445a909310c22bc458388b1154a3bb455b8abf0f0e190483e8dcf18125b2c93d926f2b7a462cb018afb28ee58fcb708c1f2ad222cc4898df4aad3421c5528eed237e2bfc5898b29166659eca708bcf17b62fc4b028ed5234246948d68fa1185646e43378ab7157e56f48c5960315f64ebc45988b703ce053466a88bd0f0e19049ab8099218e4cc49e681af035a55a41d28f1317762f0c5eb966923ce52d474595271ce24b5c8269690aa4f3c8cad68a3727e6411ca935423a0be4e1445e84fd10ea3dd499383f722760204a119578a44f12cc2ea9226ae43417c0d793850132079c0a688610c825c84b9b8ffaae430ef4ab1933b2586380c34b902f205a12cc913d2270b9d5a6645b81e7029a4d2404c90c720b606bc0d683751dd555a604c81e7029a218432097371ff60ef4ab1933b258655a2b9bc03121fa035c9344df5916e079c0a693490132431c82d81af035a0dd47755557916a41f445995571bea0e0c1c092172e6e3e2caa896e506ba3a3c91d96a722a95cde83e88b507b222cc6e788b12aae37d41c0838307ae0f4c43086412e6e5a641d29720ae6f1e1c45a927b275e2184937923b0c825b2c45988b1116e079c1ec8dcf2aae37d490b8381070619bc48f907d218e02649c281ad26624f3482f973720a60e94885835d2e7200c4ad68f050d7a3942829c8612c560ef482d933b1cca5c7ab53c0812b355c8645b81e7218e026499892e520be5cdc15291511d460b248974e51a7ba4542885d05f09fa22d43bf957909d2174c3f4933f24fe442c72887d310d621e42b78f671f01555e337814d02a205241d988b72aa25b941ae84112c563974b378f652aad37d61ec866f210e2f3c1eb83d3123e22d48498b07154a3bb48df8af115fe2c4c5948ed5234222c455b8abf1b9e22cc6fa95512dca33541ae8a3708223b848c5960315f651dc77c91a5235e5c84aa8866f0f0e190499d83d10d2e1a6caab5721877a5c8415293592b524fdc7e6917f1dde53845ed8bf11e5a5a9c0f781f31d4635d4aab56a787b25b947d68c1f2366421c5f88af1154a554451b8ee1231622cc1ae82a52b5210449ac93f71f9a45fc337935719aa32c45e78c49116a424cb5396e5054a1044aa8835d0cde22d43c3864111660264ad594fb2aae4fcc34d95acad4f2cc47798bc517ae59a49908c2b188252d47458a2722f245cc94b948f29c632ec8e38f9b2aae47647b2917d2d4e2eeab90d08721262a9477691bf15fe2c4c5948ed523423be48d291af2aa24d5c51b96e5183e0d74658866f189221843c3864111663024b65927b24de3e8482393af2e4245fc77794e117b62fc4b028c2b2372414c5dd973b03de07cc0f38b311de62f145eb966923ce52d474591c12e2230cc97f967eae2330245eb96691826309c513886124de32c46249093156e1e1c61e948f2aae538c7188cbb26f23e6c8bc91d922e63a42829ca2710c249bc3c3927b181255449ab8a372dca307c658866f210e31248498ab70c8222cc5e18bd72cd2304c8f38c27296a3a2c8298b310132223caab8e310d364de4ad697109beb32c41ec8c49116241f46e78df519aa5cd445988b703ce2ccc3379087179e22d4849886115e22c1c5528eed156e2afc3c38641218e02640d781ad26623c4c82f8bbb2e6e104415295bd2316580c57d94772c7e2f0c5eb9669146e307c8438aa51dda46fc57f8b13165259ec9ea8bdb17e24c8461591e71f5a3b548d091a5235e3cb48d994b51d164d649ab88b303ce2adc513904722fe3bcc8bd9173252e523ca718cbb238e3e6c8ec917d15922b2cb2181970d6e56b4b985735966622d4849886115e22c1c5528eed156e2afc3208c092d9649bc51395bd2316580c57d94772c7e421c5e78aa51dda46fc57f8b1316522cccb3d94e117b62fc4b028ed5234246948d78fa1116622dc0f3866f18924d5c8638099035e06b49988f1320be2eec5e18bd72cd2304c61691b92e6a307c8f38c27296a) (ReplayFast.packedGroup 6 0x4ebc881932306360c746d78dc901aa455a98dcc490f0e19bcaf796312d323894ade931b25ae1e948c591a12cee22d48d88b012ab959f64599185116e2eec66a814d1666247cb6d8aa51dda2adc55f83bd2cfa461445d88b3116e053405388b510b23b349fd905f123e57340f386410f0e0c9c18f83231fea57bc93793af257e4c2cad695691e4559f662495bd2316580c99b88b507b2421c5e78d01183e2a9477691bf1daa2c048d191b1235e2c1c58992fb2cf64f544598af1212630247d08bdb17e2581461591b7160e2beca3b963f17862f5cb3e966918664b4c60991e72d52590c61394b51f9a3a2caad917f29e54616b6d91852d4222c28c2c8bb111e467c3d787ad2cc953ce779948f22f653cab50d6a11169405e8f794e49d83164c30e888f233e509c3d787ad28d55a86b5088ba9c6b01ec8ab56a191665b6c2c996a106720a8471a8ec103ce053404c888f0cde57a4a6e841f2dd24d648fd9017074a124474d8e95259d3b06b6d96a11d8238d629290178542164c1a88787111e467ca6e91ef2dd212c475594bf01024a061839156ad435b6c320885907b2187483e96a1250221642fb852529ca48ec8f75281ab66223c337923b24de467ca6e91ef2dd2124494090171c6a4612b50c593111e48ecb50919ea537096cab156a1a84e47baaaed1af21262c1c5898b292cf630246588c1f27aa5574619930725a65a849fb8fcd15fa3dfc94d555d97b62fc4b028c2b1f4232c48d994972cfa2f0cb1f955d18823f34a5a8ac915964bf4a27819f197658bcb4756df910e18348674ec1911e5374b824ee99dd23bea825c4151e0a100a713ce9f2d395a1e1339686aa7b3c94a9e550584ce0cb474f9504adb7555c45d57098aea156aa8acd6b1ada3e8ab46d1bd184e4704b46569f8c3a15ecb7d55cd8cf60ef2b8fc66d0ce25c7ab43c8b71d3e5a1ab09c8612c255c3e9f692689f87424c777570d9df24692991d3af2209457692283bca6b73d9432a952ca30b4614924935aa8473d9439082faac2712ccb095699a5de38f47e250b184ce42c48f856a3861a5a8aa88cf672b59555eaab83db116222f46e7972525ba22caa7ecc3d1d9d5a7604c969cad9b20143f190d29f5f096caf05557a0fa373c45988b12aae3ebc45e88b510c25b34a7e95111b9e22c4b6689132d320ce4155949ead33244c45a8faf117a22cc6e788b12aae5b3443087870c825b2c91d927b24de4ebcb4c82b3275e508c81a81510292499472e81ab22b95446b6c9511264622f490b88610f0e1904b868797096245547e1871b091e5c3aa88d2170cde3e2c91d926f2492397cb8695110922573420a82b3202e417c04d83512d3d4c8e15583391c0e0eb420a82ab06720d44703942b24be55861678402a93f026ca4f54fd916e0534a7e56cd916a3ebc45e9557116222cc90b96cd1f16223cb3255cd9e46573473150e183724382b4cd50f2d3206ac7fd569986ee0dd4a878db12d31508e43087870c82508cab084e31fb155867f3933b2ac15b56a708bdaa1c730fc7674fafaaae22c46e788b3123e22d47d790e32daa0ce415983511c0e50ac92f82cf26455b563c382b310c2104c1eb83d30c825b2c93d926f275e5b546f48e710566026c1a8807f2856403c18893dd1e124f349db81ef063e5452871c8b31b9e1e1c45895572d9a3ebc45a841307ae0f4c48f955106ba01fc87182a52e12566ca15823b059e0c1c20181a91b625b6c0f983cf225d438eaab8faf11661e1c45896cd2aa201fc1ae88b524f64ebc8718151029256ba871d557116222cc3c396cd21c6526c4478ebea1c70f64aab88b111661e1cb669551116a49ec83e88611f5e4ebc03f841306ba1904b658fdf2476438c7388f091f464edc076849320be405c9248e6b1c4e35ac13c96c704de412c760857b2dbe4cfa713cfaf1166373caab891f116a1e1c458866f2d9a55441ae86412d9649ec9d7907d21c637a4274807f08263f7c7388f0901da417c7d184931c4e38c415d83bd20024cecacc4e318b1250ac8a796df27b95b561ec866f20fa3c8cb6a8e30ab5f3c149e4916183564582b6fd4df2799438e1ec9557116222cc6e787870cde5b34aa888b524f641f41e983d710c23ebc03f841306ba1904b658fdf24de3c8cad696d50576438c1d296df03de07ccb4082f32b5e3d941be86b1092637440df83ef28a5438e48f83bd20025c8ab6acf2306ba19bca1593f52d523d94731848f0d615b36ae288b69f5f0f644598dcf1162555c7d7907d0f2e19bc3208787116a218494496cd2e653e768818e951f393ebe45b814d03ce3ecca7e949b1f5d5b363378641111e47acb6692492daa16643d784ef21c5555e45a95572e425ad483e8641116a2184b90861d0af60f648cc84112aae0acc33783d707a622c43c38dcf1166026c1a892c906724d649aa83b3074a549cb6d8709060e35d48ab80812a3622d42bd88610c8222cc84e85d50e8a537c30686090b964b3cb48965eaa3748bcad68f810eca1d8c90092cea593555c83e8641116a2184b90861d0af60f648cc835108220acc33783d707a6247c4588dcf11665b2c93792c902a223dc0a483b32a3658ac7038e5d067a01ecb2d82f71eca0c449ad93ed09265b8a964c787116a49ec9d7886124de1904b65955720fa5c8430e857b07b246641a888b101360acc337891f1b9e)) (q (ReplayFast.packedGroup 6 0x55d64399574ae7f53c41809408ae7b3ccca04573185ee0d7435556f1916a215c8a357118d76205c3585137a0de44da9b9c3d126e5596eb2d88baa0a7414c13082550cf61b9cb8896f0ae6b104411e96ab216559fe95786cf1d494bfe4079600ae231e1c45d86410d3e4b12885c855221539467bb9220ae7319bc9ca56b582ae5ad2885d1ef108553be36e96e4aa43369c6cf817ea1fb025c87e5053911e22ec45a860b09d6218482994072a9a54843d692411176203c45d88b520a61624305940710c213acaa6888f29de47bc30e84d50c0d54862c488bb10c213ac40794efa9de210a829c517117622d4430905306d2548445e5053916a15ec45a860b111e414c30e90cea0a710ec93b55799eee210ab92c6e72e495b767d091b29e330cec78c949ea39f083473f4ec9828a47f40bf572baa1e3972715ce2b2e5649f281fc4b1207d37d695785aeae1712ccb8557378dba216c39c95eeade319ec3c38fe8ae5b15a486d54758c822154b008e3d090247bca3a565b90c25482b48cf6521ed546e40784eb1eb14b262c4888f1e6d548645d880f2a415ad622083beae432164aaf501790aa405a912c04505320a2a980c8bb101e13843d78f58a98b164ca624ed1917a04a4a1c54c78b12531a830c67520c1371e16a8dc71da24c02aacc6dd25115476a8e9558a30b055c8c29224a943134ca504eb5abb23ad289bd1371191449e7ec8e3c9e2f3c5c78a9126aabb0564aae5453a0be3b6a6e8d37f2ced561e45e84112b0d566602682092c41400607d910e9c6333548c7568f824205fab50c5c712921722a46d48d19853b461a48ed1069544a64079128a9e722f4208936ca25325743748e8d1fb24182afac40f2be950fe0a2943eab6f182cadb9128a0c70f4483156a9a31242acb3b55698f0e3f64b3051ff917a10448ff55cda85e483ab7fc59323de5bfab10c3592c41428660f929723ce523c76790a0aabb055472e4dc9869e0cc2b8bcaf115f65c5c45a4e158f62447aaafc84712ce210aa66c0f5299946ae5e791af23562f8c5f2955f17b61b149ea8e151b5f2c9477c5323a4925af2b7ad3d52de946661019634a74b56f49d2531ba6361b9cb6d531b916a4c6c2c9919907b622f443a93fb911e57a298dd19907b64c6a8b9c8b1144e5702b77ccbb238e5bbab43c2692d0d4c6e98d86e72db5556e5f88f2ca637466437388bd10ea22cc45b88b50b022164a6792dd116159f6779909311694cd645a8ef521263bca9d2d1892ced599eb3388b2a2f34cec1e896018c821a3a760c6410d314b2e45e87a5259558e63b58769217d44c62e291310b994cc604c9330a3331b9c8cc5619979e421cb0c5671a2ce06b40d79670a59722f443a84fd1eea4eac96591319c2244c29bbc6c126ed5c0e458861d29be5c0c8c2c933219d583612d960ca66f35ec178573ba75e5ceab38cf132ac551de57d9476a3334664b3896db117622f47669328a33322c4b3891992db6223c2c98877266e211a8ccd6db233259c443b8ecd266e211a8ccc8bb104259c41ec88911d9a215445988b701324cc482f8641233222d2b38d67111614a067f9871b05424a02b38c8bb2db659c48c283a30762164c9d988bd10aa22ccb1c8443108e107ca7287ad0f5e110430e832106520cbc3c38ec1241e492490091650cde190442a88b3116a48ec2589359245e56b4967563991221e1c8cf8ebf0f5e1eb49075671a30a5b6c45b96712c7222c2b38c8bd10ea4cdca678581116958e6b1c8581116958e645d83d9179e461445b8441166611141d7878719aa0e8cb6d8d012766467c658866f146e4d5c75f9047144e190442a9087154a3bb455b8abf2b7a462cb018b07237e2c0458992fb1daa468cb3d91a5235e526c45981e71892307c45a8af121262beca3b963f29c22f6c5f88f2d193259345e28bd72cd24c84b1c8c2b2ce23314b0091b718121ed497e8e03292e3eb41a0965f22f24e941405131a2624cd493e8e62a30b5b6c8c288bb117a3b349d951859166461445b967d26364e74458827b11660f4445b81e72ae602648b38d931e063c4a98dd67d2636335445896db230a0f6460f8fad16662eec5528ab72b7a462c680955aac9b2c1cb26555ba10e2f3c5528eed237e3b5455b8abf2c062c048d191b1235e2c1c58992fb2cf64f545ed8bf11e5a46cc62488b515e2424c57d94772c7e2f0c5eb9669264230ac62094b51d16556ca47929722e645ec779917f26ae28dc823531ba63622c287dc23521f54c6e45d967d05420ce498d83a51c0d4c6eb6d88b3230a22dc0a68ecd27660f64b3e891f19aa2ccc68083bd116a2bc460f8fad210e2f3c5dd8b07154a3bb48df8ed5212646848d891af15fe2c4c594967b27aa2f6c5f88f2d23660c8c6588339014e22cc0f382a1156e2afcade918b2c062beca3b963f17862f5cb3493211856310498d9357146e411a98dd17f1de645ec8b992971d9e3a2c64c944f1976471c9ed8ccd198633141be837b07424fa417d82d1261559f64599185116e59f49ce931b116159f6b3e88b0a63709ec13c88b307a222dc0f395730132459c6c98f131af2440ab3ecbbb07b2421c66a918516662f3cb6d8d01154a3bb455b8abf160e46fc76a88b32cfa4cec45d8c9910aa190498d88b31176190442a83cf2676461445b81e707ae0f4c9fd80a70f0e19bc7fa95ef2cbe) (q (ReplayFast.packedGroup 6 0x16241fd83ed085210bca4086e70df61bf4b9f940924920c0c6d996b31e12537ca298e88ad235a443c393912cc2448c45d86351c2a134c8f7922928323d9416882c9229643dca1d8d9f2b8d448e45b96e509a622c489180f711765b64bbf88bd09fe4d64a7d90f507365de2b48c8b1281222dc732858906020c0c17f96fd2ef237946f1969126963c2445d93f3032a215caa2880f26a15a46744905f23c65a446f188bb032a47bc90b922921ce22f47b28da52be55a46799937521d6372c45d91ef242e5a44914514387f60fb48a186e726ce5022bbcc8b1116e448c7848db309a65de2891c8b70b12478474494df20be448a8a1c3fb07da0fcc1fe843b116e450c9b38d4f281239743c3944d2cc25db2b5cd6b911763e4c21d88b70872520445c86e70f0e3afca4d8f4f07f60ff4b6c88bd1ea2397488493af24f53d4621d88b70872520445c86e71d7e134c1fd8e69289a57649078f512cc2568ca12510980f644227c9c8b90dce10ec0a88f9307a224841e08fc91b9d3e4e21c843b116e3d3c1fd83fd124252043378f932d7222e442c87872aa24e4426a949b09a658ac92295690c6a3f1497788bb23de48a4712869b07824b146e75569916e19bc45c93912dd222ea888c8b9087622dc21c9481222239747349664ac573ee49d7927b1175444621c843b116e19bca4088b92722134ca4d84d52dca59841fd83fd1bca385431a93b5117a3f149d795a31f723baab5cc43b116e3e4c4588f4f07f60fb41f983fd085210bc49096b91bca378c8888ddf1bc6379433788b102a2025c9a3962b0c6a55a445d91ef24525064bb882d10592034c9db562b82a222c4a0488bb242e22f418182ff2dfa0f2c1e983c0a223450c6a793671cba5024a2695692ed95ae6a4084390cde10ec45b8f93116216247a783fb07da0fcc1fe8d4f248a5ae4a0487872dca4e44b329661293639a429182f71cba00c49a3970301a647828a1c3fb07da10ec45b843929de1e5c9f09143222258aa9b3c3fd1a9e0c1477556fd9162025c01888c727da5bf2bb8cf650c9a566ab5ccf4f07fa10ec4588d4f248a22dc2c48429085e52041828303289a36c472e80311fae3ccc6d984d3216e5de4a6f83cb2d7136ce45888b70b1249246d94f93887622c445b85891e9e0fec1f683fd085210bca4086e70df61bf445c940924920c14181944d1a9e36c49228e5d00623f5c7998db38c3a478c86794df23c24fcc1e593ecaee713fcbbf88baaec722f40c0818523fa08d4bb14d4f80f6353ab15c0691dd7513472e4f4f9e9e3bac45e962b1dd65204490843b085e10a41f983ed07f65dcc45a8f4f117236dc1d483af077236cc8a584ff21ee367c45b8e6b1e664dd445880352816569c26a84d32efe22ea6d9d4091161448ead390cf09a64922775d481124210e421d83f307f622d47a78eeb224619ec6db88b709fa40e46d9835d0f2e0bc26d9c81b1cd63f749248db31f25448ea408921087210ec1fd88b51e9e3bac45b85891cd6448c7b2823b2ee21bf440d936709f21874a105545a2de13ac8724db389aa429c6f987790d0a1aba7c9ce6b2efe22eabb8d123116e08ec7b285890cde5dc475f90af20e61e2c3cd88bb10ae1e944268865216e206c30492311f2a3d9c7c99711100a150489f4eeb9ab2354c6ab8eeaa83b215ca0e57719cd65dc49074f4f887622d4bb988b907f60fb41f98439124252047a788b52ee622e445d88571b663e3421d88b70b1239ac1fd83f308722484a4093af05960b4c33788b100da4544aa2879720863adc7ee8e5f2ef647bc2718ed72eee50c46ce4f4f8cde22ec42b8db3116e16247a782c5060a392437e84d31fba3adc1ae88b105e2020403f90c5216e1874a6f85a10b3a420c7b585cb006a4fbc4198d9d2a15392645b85891cd63924924861d217d4b8e97181bb0382231abbfc5891cbe47bc27192b8a83b1bcca0e577da6760f02aebc8b70c12185c895513d916222dc85b924929be429c74a90829c930b1445d88571b663e342c48e6b09aa483cbbd91ef09c650ec6ce8f8b2eed3d3e8a88f4f1edd554e7f98fc50b42554c724913ca0d341a4aeb577b9176135490784d323de138c89e5779916e162485b919b29be4fcabbbce9d09fe4ae2bbac4b11fa94e3e1ed938eaee710e43738e6b087652043c38ebf116e22d4b7488baaee33e2c45d52b7a4da4adc731576f916a2184aa691eea22b537c305950d1165360e2ec92e29d4b19bcab555638876558ab3fd67f0d9a3a9281ac375206936066c48d8105ed36366c68d8305ed512645c944922294bee57d8b1525f55db66b08d5b00ee3ccc17b56e1917a206cb70576b91624b448f05769860a01dc07a914caecf10eca675765883a0bf2bb1d3e91fc55d868b6957aad5f56f48cb8abf2cee2bf48b896af116958a6b1488b2aebf22f411d836b2bf95d7611d93f4aeb733349c5d18f27155d6644786e710855d5e45985171d595d5619c949ea24b4ebc0349124ad3722cc0c280352d355d4e1ed836921455c9e3a396810e9a5c9aba8d24f11793f0e8ba8fc2ae9f5c5c77c501d81ea4072873d0e711655d3651b935727b15d2e4479664ae932eecb0c538ba32a4e2c8c988931de148ee45c86e924755d1e3279228ae8b22d42589608a88f0da4a2353f7a7ee42ac45957438102039aba0c593108141769c2858920b9) (ReplayFast.packedGroup 6 0x3c22a20c58928815056a0a88b49ad335a445a56b99b6239740238e88a90322d4a408439087622dcb5c8f8d23ca4cec33788b111760ea447b83cb2c5616247a783f3085210bc77595390f5a1ebcb32920f117242bc85b8e8506ba537c018809721fa478407c80d32dd554e67a796b91f1a58ac8f2933b07a219bc4588eeb1176215ca7584e92a72479445d88571e9e5ae47c6962b267610e43379481087622dc4588eeb0b122134bba90d30fa253ac27584e322de0e8c1d488f707f60fcc49093671cca00c404b8fd721de50bca0c8f65060a367487b50ef9cbe483c7ee90b706ba537ca7d95f121de366c87a553991721e1cb4c536787f60fcc21d88b71d0a4d9ca0c920e9dd722ec21d88b70dce20f445c94eb09c63d2ca018e651d09479621d91e529365ae47c683fb07e63bac3c687572a7222e4aca8f4f07fa10ec45b91e5116258aca9c88b91a9e4914bba83fb07e64d6477587572d723e342c48429085e2484a4080f91e123704751861d07a606541ca91e321ce3664b6690f4ab2b4edc1658dc0aa731e1c775c43b116e4794269949b2eea58acb5c8f8d1e9e0fec1fe8eeb0dce2164a9c95951f8a4ebc7dc944d1e9e0fec21c91e529360ff421d88b71dd61b9cb5c8f8d2a7256549d78fb9248a21647e288b109a61354bba83f3085210bc49080312cc20c44b5188bb2db247bc6e393ed07a60e5487a90f709fe3d946b7977e9b8f36fc4589105276e07bcb4083d3032a0e54878827d1b8d5a8e1898dbf116200c478496a31cc24edc7eb803f04ba371c8755661887647941fd8eeb0dce5ae47c683f31b81513672e8e69289a5764b3095a29b8322dc26984d5117647bca0c96e8aa731b9c21d88b723ca22c4269949b09aa5ae47c685891e9e0fec1f983fd2902353c16c82d5059a4edc07a944d117639748f780310c3a506488192492a713bae21d88b723ca22c426997752c563d3c1fd83fd1172353c7758f4f07fa10ec45b843923ca22c4b1588b91a9e4914bba83fb07e64d647d68c0b144e56f48cb91bf1daa4d5c51b84d32936135460f8dc1179e5ae47c6858916623124214842f12425204018861d23c62a94a7f95e316022bf48d18b1521123d84b3d94df03de469476d8af12e2e148c92491872c7e33548f494032bb25384658966117b646a47d091b32a2a22ec8f7941922823a8c7b293c6aa2b2f3c5ed93591f5a307c78494fb1fae0974a8a8bbb2c9a2f0c81d96192d9e581494b8e911856523c8ec8c41296a3a2ca7196ee9dd73bac72e93671cd2455ca0195d92cc14f1e1e9839521ed3d8645893f31ec1479621d88b70b1210e4a4091e5087622dc2c49481216e537c458919b2eea58ac7a783fb07e60ff43c687871172353c9ac92450cde3a140188097259d479675f86fb0dfa492430e90beaeeb10e4a40977511721b9c8f287871d7d479621d88b72eea22e442c88bd09aa1b9c269953caeeb22f4b66d481087210ecb5c88b12c563e3445b85891e9e22ec42b8f8b0f4a47a485b860d0c1219bcb668e851cca3d2c8399644a3d313542699168a22713aca754e859dd60fec1f683f307fa10e4a408d4f26ce397417b944d06ba01b43bc8e850f1a444a7b0cf0923c145a67928e5f1e9645a27a8c06d276d58aeb158439087622dc82187970de65ae47c6858929023dbc33790af0f161e147ee8f510a463b6c30488bb228647bc2718f61100a53aa7a8c66f1f1a483c8f588baac5710ec30e88b69b83370445c962b116210ec45b85891e9e0fec1f983fd29020d646a7972b1aa23bac9b382fd047a22f4a0e88ba9b8310e4b1586f3087622dc2c4948110b23704439884d0f661ec49078f5122aa1cb48574f51916e1624379885910e621343d887b3241e3f526e0d6b9124222f41ec91631b82561c11e88592c561bcc4588f8d07f60fcc214842f06b251a47a8807705fa1cf418295b29ea30d647a7944d1cc25cac02196e2ac5722c47a783fb07e60d64b158439087622dc7a886e710b25204b5c8f8d23d25dd426a84d32a7958ae45e823d2d56361cb15577590b21b9c45b96bd0a465dd48f256a386225a8a8f4cf512d720fec1f982cd23d23d4421d88b707f60fccb5c82cd20724f1a8f4cd9511793d464588f4f07f60fcc1fe88b906b2353cbb6962ba89a5caa769d2031da55cae859972aadcb3eac731514390ae47bc4264eeb80ee01ec77556b9887622dc7a783fb07e60ff421c8429085e2484a4096b90cf60ebc8a188b90dce2164b5296e5290210e4b5c867b087622dc8a188b9116216247a783fb07e60ff401d962b1cd2513445d8f510f1a18748f44f51887222e4373843b116e520475f8f512db222f2b15c8b11e2636c445c88590dce3ee49d7923911755b963c396e52aa24e44b30879b293658ac269949b09aa22e442c86e70cf622c42c48d6b117657bcb6c91ef117a2134bb984d309aa47bc45c86410f0e2164373808100fe1874b7492eb29f25a647b2880510164abc92b577385ee03bc97b925506224fb4a7c83952ee63d4ab15d62b222147a645b91e9116203d47988d891d0a48041ae8d81220d362645880f50dce526c269920f276e47bc31c8d89283135a62c4860b2081450eb5c83b9075e0ea433d8439087622c445b8f4f07f60fb41f98429085e2484a4091431cca35a46b68d6b2d225ae46b58d6d1ad20ee421d88b1116e)))) (q (q (ReplayFast.packedGroup 6 0x43349628e1909be18d4963920f2d864ed27ffc26904ce4494973832306560c9c1968fff00fe42c4ae9947d017a22c2b40cea32d025b2eb6588b8a9ab53549f393af116a22e442c93b4a24b22dc18f8327065a19ec44791251c5a5b047c4938524be42dc45a94df2336182430688b32d7a22c444793fb117a1b9c20e94e90f0e01fcbba85251d560c1c45d910b096252fa755c5250a46223ca74879b0dce1e1c75588591bc618d49da8fc5257e1d34a884eaba492170c7554f89a24a22dc4478f89116a369ca6f8e2d117a107419388b7111e19ec89296c10dce4e54a968235233622cc6fe93af1fea22ea6fec8b1063e0c9c19690b11bfa44b27c4d5a71169369ea6f8e2d117a107419388b7111e19ec89296c129d21b9c03f9775272a54b411a831f065a0b4485888b5233622c489688b31bfb501478456c1a24a22dc44796c1233622d2b60c8b91c5a22f420e8cb1224a22dc4478cd504b62eec133826106460c7c1958327065a19ec4598aa5116a569c304860d29be22ec64c95bd10ae53fcb6091f1248a0db4093807f2b5637f46b08d65280a044cb3c93f724be369c6808c0b179e421c5988eed237e3b545788aff234646c48d78fa111723eb497d967b27aa2f6c5f89605236a22d451388b1116e16244478f651f120bac60f8c2b188246f48e093db199a32eca278ecf262a59a45eb8bc32c7e5c5cae08fcc9f130bdcbba86f31f023e244234da7a3be3a741d28da721c93e2635c8f889bfb01fc45888b91e665d9411a8dfd1b755b064588e2d117a1074892826106460c7c193832d1cce01f49f3806924be22dc2c4888f2d821bcc37d87612a5a492489e8f65217e587cbbf854f1eb95b0645b85891f22530489e91ee9c5b38b43d288ba9c5b38b437d867b2e8e22ea716c2611036449445b888f06460c9c196867b1c5a1bf43b092492d8258e4310861900fe587c7ae8f2926b61ae435d8f3f082a212483788b49c5b38b445856c18b1222d2716d125116e223c71696c11eee42dc7288e6723e2378449f89410a4e22cc79788b5064e223c9108db30c12183444782610cf65c4c03f888f244209841918327065a19ec3cb87952c8a5c4424992f7023a044c88c925f298222eab89c7811f021e1435d96449bc339446f088b72d821874a354db39eca1954a964e51916e223cb608f77224a42dc130881b06460c9c196867b249242fc30c807f1ca2587c7ae9711116a1e543068f951b655b06130881b224a22dc44783270cf6149424888b50b124304ad395370c1a4884310935b2aaa5c443ca9645a0de5912716c8b7111e0c9c7168f650caa54b49108589116938b61d383b704c2206c89288b7111e0c8c18f8327065a38b429290a728b6555474a87972d82160445a56c180fe22cc91096c12e2538b645b888f04d238b47338ffb1176559cabc4e2da24a22dc4478f77216e098440d8323065a19ec9248e5f217e13e430c807f2c3e22d47ae9711243618343ca8f952265449645b9125064e223c26a876b09a63c94728867b1c5a48a445d4e2d916e0cb4191807f0eca0984892881b064e223c26a876b09a63c947288f5d0926039c104905f0cf63e0435d86b92492483c7bb84f9219e158471688b51b665b7c7ca4e518c9e39449ad5125916e449426984d523de22ea892c8bd116e01fc45887650ed61d7c26984d5111e0984191831f064e19ec89288bd083a0c9ca298f650c9a54b2a29c76b0cf648a445d5125a41e3ddc73491f1116a36cc92a8f810d7a44949e394c11175449644784d509a622d46d9807f116222e479b885922c244949d787251c46455ca1893dcaa6f54dc45b4db3a28622eaa04cf672e7f3f84794561f892612447bb961eaa0301fca805691877623dc1e250e9a1d222cab31c8bb0f4a215c9354fbfaabe210c45e916d1f7d5576aae8fc0ab6f56dc45b537da6fa598a6b6c9651081441e9e183baa1e722f487b88f321e536260a288b29e63162442b8848a22322c4459803b1ec1380645988b509d61604a6f902b1c024a52a7cc16502c6440a8eec0f523b93d5610092e71ea958de6e28c99186658da860d0c1128a42fa975c80f116649146b7577380d25162b33c8b307a2599a9d6c8bb09d6215c71d54c5911e1bcca62896527595bbe83b836b1cb940ee42b8844aeb32154bac564d916a162445a84eb0c16539a9e3c06922c1501e9d79406aa2b13ac42b90dca3d3252c2df90289db7224c45b4d539f5a310281fd03f116935666ac8d531e0a10541785089902622ea6b7d33b0779371e1ae83510ef15b66b3b90ab29fd5a8e0a68527116d59861ba837707fe5a22b31cab711662a8c8559662a89b42cc7e35547aa8e452a7dcc3d307ae4fb270bc20d1d4556ce45c920f0c7221541ed8369028a520426a8f4b09a647bc33992392b661e1c70b8e250785496e26a8f4b241e496c7dc942f1eca5b9ca234fb990ae22d292dc4d51e96134c8f7893324b55b3626984d523de24cc92d4dbb916244b46dd8f08a88718dca214d99a70a069c79350e79eca195417a4dc18b0221d4793559581f60d340764d9b847a5522877c8bd103644ea787c5991e1d520645a843b29023f244595367ad5e58faa3ac8b90f0e22ec42a880f2bde58c4a3a577586ba1e5c17b4e858c165052a9cd3af21993bae9d7933311693d3e61f948eac5739e475151e59b4e) (ReplayFast.packedGroup 6 0x4264afa5477834e22d45789476a0e3417c30e8f56a9674cec83e83c2aaff47bca604e2f89aa134c45d8e2f2afe17c42fa94b31cbe193431b9070ab6b4a1c79154b3a96622d2a0dd33b1fcd38be45d84d309aa47baabfc8bb2afe22f445a8f8b0be217e426a84d310ea500c8a1557f917655fc73596e9116955feabf8e2f1162079ca0d949b029a56d4799925f268e00c49f891e0a4bf506cada957f117622c426a949b24be4d64a7d8f5106ba4f84b4096c0ab6b22ecada957f117638bc45881e709aa134ca4d85f9029a4d1c0188d6723c203e407d80d901a6455c1818f891e7e104420b8ff923de4fccba095411e953e260a6959b1eca3e2421b8ff927e650bca3e55b589aa134c2fc91ef2d0239747349405280656d292fc4d509a617e479f841123de5a04b609740a8fb550472f4f89829a3e2448f83d728f93e260a683bf1d063fe2a3ecff9077955fe45d84d509a617e4abf82a523de530445a553d80624782717ce2f11755b0672e8e691e9557e658390932bf138be0a68e2f2d8254f421d947caa7b22d42fc8e2cad0322c42fc82a72ee622d40d78e2cad8317e4b6083d307ae0ebc4588e2f029a549c20888b5054a22c40f3949b2dd239aca1786fb0c6e35d417f83032d025bf40fc8e9f03c15b0671688b49c5f22ec71783a7074a135426996c1082222d442b96e9285e1bec7b2953d2a8d5b062fc88b51c5b135426991ef2dd21beca604e2fa8363ccc71788baaba7104415293589c5f135426985f10bf247bc45a88572dd255eca1786fb1aea385e1528842ab6b3a7cada541ba93622c40f3941b2b05372e8f788572a0150f619c8f50ab6701047444e279c4e496e13494949b1719ec7e05753a6765d4ab66c8bb2d9a362aa55c80f22254ed645a885709c64ed484256cd8df65ba445a4e8386b642a26c5c8bb1b163a0c45e85f10bde17d42fc84d309aa5b348f788b510ae450ca5584e327695b3626a8f4b2d9a496c09083db06d2483c26a8f4b09a647bcad9942f287a215c45a543d9eca22c449984d509a6526ca9e943d21ee0a949ac8d751e123ccc90196b3008200d487581f303de3a246e58e16a76b16e48144d8b917617e426984d523de530445a4e839d0621d42fc88b51b16500ca2088ba9b1717d4b1388baaa0b080c152843b06a254149aa4e838f661ec49074da38dce442a742c56d1d65422ea7882a1276622e2a6ac7872c01565e7b29596a5d322c489690ff1d2a536274dc47d091a3a6a831d05320c622ca9c3d38725d1444e88988baa173523c7d68c3c9c474e14a324f118f4a22ea8adc2a126a948fe28f923ea7cf526c2f88f44a1631dd43bf949b0f1a3d42a3dc23d06b20bf2866c8b3248243529fac3db28fb0da41e1527186da0eea932c2ab2ea9447e12d943e9ea322c47848f511cc156d6a6088b4a3bf22f411e91dea6fb56f49be539fa73e578c459570186d222f4b80837707fe0dd4a4095b50dce0da445e916d223e499437388bb111e0da445e96651f1622d2adad5b5116d5c06459965b116952ee3e787cd1eb949963739264a80f3c8c794526586ee0dd493288bb06d222f41ff916d2902501c4599167111e21549785407acb622d2b57c4930402039a74bce97159246fc7768aa5154623f45655069a0d222e2aa9d55311715c7eb8f88ba9f873f0c45a4f1984a63c6278bcf1711715c0eb8188b6aa0b09a4a824f559eaa22da9ebd3d72d5d4d9e9eb9366ae0f1b9cb835719ae3222d282bd057280d5456a8a88baa2bf223c9c85447a88e22f2ba3c7a72e8d510e3d394429c57388471557398dba5ce2831c25520c5549e1a19526a51b1b8c94652c3a58622eab6fd6df116d584eb0988b8abdf57bc45c53cb86e606a49e555019092257c42150c1a18222da9e3c2af278d3c3e2918f0eaed301b4bb45035857240d2ba1d05f2e855cdeb9b88b8a54b098c9524e158dda3852a87c2652a1d5aa6b5494fe9abf357c6ad93f69acb35946b093f6a6674ebc42c85812665449674a91029fff22c47ff826904ce4494973832b116a5404a6f860b22be52ecb805501864e0c8c1309501224a01fc938849328fa3d749fa90cd0d7a3ffc134826725ce0cb445a858928f61354269875f0ed6397c73491f121624f9c8ad93af1e22167c711547b9ffe22d4a3e9125111e09a413392e7065619eca7488b923a651ec45985172d7d4fd67b2864f0c9a4fd445e547da24a3ffc447876528fa457ca6f88b103ce22cc45a85172d7d51f6892832d064601fca3e826904ce4b9c195832723e242c49d790b91cce1d943aa8fff04d2099c89292e7065a053445988b128b64f9ca6a88b51172422c74250b9a17202f44584e8589be3a12a80d0cd065a44941009501064601fca3e8fff04d2099c973832b064e41f440d881f117a10746d191f121623a0c0a688b3116222d42c4860b1cfa362a741d0b9017a22c26c5d01522b5368e45e815d06da049c9e581b71b7a368c6c550cda19a0cb4195912504d2099c9738e832172079c45850cd865a0cac892826904ce4b9c74190b929be0c8c03f947d1ffe096c13083270cf622cc86690b11cd222d49da875f0eca483c9628e2f1f014ed628b888f2d7d433605e88b09d0701fc7ff826904ce4494973825b064e0cb433d815d02c205349e190b11166399c9d788b11d064f9c45a88b90b12182c756878710b2)) (q (ReplayFast.packedGroup 6 0x3f32becd2dd0b02182c44796cd24a1411e55b8e972bc628dc77091972ef65f1c5809771234a411cba757d7abc65f5cbec90d52f424b7455195bb2d515e86bbd97d72fb25e8459980991dda2a8c0f3814d2f863ecc753967b2f82378286ad7a116665f1c5808ea72cf62bc497d57d9abc622ec407885709d6145c305888f2a825afc26a84d326a15f5eaf188bb101e215c27580992fae1b9c37d86fd11724a4c1a097d90c16072482b90d522055f6659997d92bc6111445d8857087623ecbeb858110921b9c45c809904022bc4b8b8dc10b7e22f481593eb25ce3d12becca371dc2465c8df97c31d4e59ec6f08af115fd5f5e21d844529c95c36b3d8ea6ae2f2ccc8fa8ab72b7a3a5c8cb97c315fe5deca10d4211d4d578e51b9357154a3bb48df8ee129fe5f1c4598a272bc65c5cbe8970cafab3b848cb57d38562381abe8cb0115fa57926f0cb0721263782be7c0f500da033abe6c88f2f97182c2bd8fa924a15f268df97c79daa2c048d157c5946e4d5c822520d8546483289ed16d298622f489e88baaf873b548d197c195e22bfab60d6c1116536268298d88acbb59740c981952d055efe83e83db0ab159ce9c19672acfb45d4b3e57bda2ee5d228a2d14511655eee45891f3225952a640d94a8a6f722e497f934f26f539fe106840f086239fa874d2c521d13ea645a88751f5222eaa16c6930d223e34a164e8f90363a3a7d4c4d309aa3c944478f8b28065102abcc3392af1357645c8e711aba398c9ee8fa8af733984784803f1f455ede7b38fe10d695ed6a87963a9d6f223c75b501b90c2406aa5ec3db287d5c1e8b69707297a467ab9ec8b9054a5cf2bd9cc1f2629430e459822507a2518286ace9500764352867d0cf1266430abd8d07d07b21ad2bd7c8bb10ae1e94b318e63129e52b29adc57b0c124d6abd6c66f2e655eae8b6906aaf532b245658d5f0aea58baa31d46311795e9e9419698a9633cfc2088844ae8f19bc37d97469f6302647848fb0ac17397c26f960aa20f10ec8834d558b021b9c9d950ef89fa43ba8bdd48106d2100ab03d6692c0e52148bd549f8676527ab1dc3592c75355e6ab8d55087a52c2bd2c67b04c248dab60d6c121b548de7918f291036123c91b57a3828a4fd2bd0d1bf2b7a465abcfc25b08720f1abcec4ff09fa53cea5e94f2a5934b244b393faaf3722f4a61936ca7f311049fc5799aa9624eca545797a78e3fea866c8b31bbe376c407848121995e56a6f860b21915e4e77884451dd1559e12d9566af23526c6e790beaf1f0d440764f3b89ee3cea9dfcdf1277d5e3645a858123d22112bc5c20107b20d7c20c90a8af1345b49c283ff24315e1e37094c6af0b06849d8575ba89e5d6a7f9c8b91fe65b6abc1c20b1cfd3fce7c68ff2aea345b445d87a52ea15e0645b844125b94fbe0a08f469c9305347d94ed785f245440408f3f0b895dee55b90ab2245508697d967aaee32bc497d556987a60f5c463543586ba50d29bed37d22fd373e04c88b0a84b54bcacd53e9a7d243daafdd5fb117544266ac9204a08f28dc4589357208d3e4e32a881b2aa936963d29440a35b0a9472e8e9f2ee546a68d491ad290a2f6aacec4112b3957e655288b3146e3b84a7f95f91b4a4c248b98fccabe72bc497d4da5946e3b84a7f95f911624d5c823563b9cba3c14b1d521787c242626acc35900fe08dc6ac558b8466562c6df9150a31756f48c5552d856654b2aa2c3d107814d2e7849469046a3f8abbcc0f500ee03cab1fc8bb0c7a1f9c869547da8fa423aa3bc8b7166651dcb1f55c79b7236fc17d5123957e59daa29ce8d2aa13be6b3d8ef928ee2cc2869d0d3117557e645a8af12e2e58fcafc81a7166148a604084bf06b2566aabccfff1c0d494630e9250a1cb215c20e88bd0f4a4392a97cf3f29e20fd4a9750a1a8d252626a9cc1f1816304c6168d53237a4c54767944f2386428270ece1d1c523eeaa8fd51f1175559e220939cac8b39f47b3571386a256126d9cea31e6607bc0819582aa73504ca9c93b69d6f483c75b522191721b747e251ff917a0f9c8ff511d8ad244726f0cb13165139463fb87fd119154ce27895329b1f2f3c84396849b0b36146c782f69eef2b2456585730aee2322837d16d07794d6e30b8606ac7353c4152952ea4ef3fec93b561f9166061401c900aa27b21d481b4dbb87c20954a1f4efd9dfa0a2aad8c34d2b61483611b920ca1cb3cfc20a8848a27322f43d29138ab830f64ae0526b9bde37ac935933b1fcd570613083baa1bf22d42c49028a1a7434c49c90de9acf13ac29f5575a2da55d444786f31acd51269d79448a7b741f41e14eefa73e2bc48bf95bd2d525c5c45a96111ddd37f683e9690a72b203c8654da79166182c8a45511916a182c81f4eaba96a523c70fce8b1dc951a6a34839507364fb270dce1b1c3d4ac6b4892b10775466e6cb8ec8a8fb253c3484e1f9c3e40a2b69c6b31e525b4a769ced321d94bb697688bcac174a4cb05574189d643327c4d48127e9359e90d88bcaeb732ec8e1975aad8324fc86c4eff8dce3bfa7e9d16d0f4a3f4ab40cd631ea143a645995ad0d2e4cec8745163917a0f641b49162a7e30a9479982fc9c23173470885c4a68f120497f525f8f4a5302a8ed0892a3948fe6ed8fd9247d57d68599276a22f02fc05d9116a13342cc1dd4dd79d3e100a6eccdd91bae) (q (ReplayFast.packedGroup 6 0x4c7c73184832d814e569ca88baa5030bcc48d82f8aadb080cab6534ba69622f29bdc03b068e07cc0674ecda0fa452aa89c60d0c123e92aaed1f12ab95d5ebab88b2ac67145cb1957578c165d5a952c1af2785427e4079350a0a32f148285169a66a5d226f2cde50c6e22ea6f2cddf1bc637948b44f7990ea3de2877c8bd10ea43ba719c1252b3f0a9cacf5017a02e21543b987710ed61d7ca4d94e522da1ebc3d688b1241e22dc2208e3306a2427c3b9876b10aa53943d787ad241e22dc2208e33254a0d448b69513117a57045e78c1f11624d5c51b8b33144e465c66a8d01202e1dc43af949b04b63ffc5dd8b07210e3b343208351116e22c442a92ff26f63a549a794a325024a6c7ab4ecd91662a9476697812b7a46244238ab7116a2bc472a95e5161e3cfc84990d52df245fcb3d91ab2daa2f0c779955b17ae5d24b678c15252e4c8461691b923ce3b3c7458ee525823024af796311f3e568cb35509f9c0e35bc9aa833b2c024d3c84f52c1983e3eb4ad493591dba4fdc8be529b81aa4782719c7730ed62154a7287ad0f5e483c45b88b10ee21d7c0a6815d116638cc19d937b067222c2719ce3304b647c49a3929a9c671dcc3b5885529ca1eb43d7920f116e110445890171c0d4a6e73391eea02f21543b9876b202e0acca7287af0f5a483c92588b6a02f405c42a87730ed60acca7287af0f5a483c15088b725364a4c7059238a02f22cc1598327065221543b987710ed61d7ca7287af0f5a41bc8bc82a1269e3fd294dc76b0ebe4a6c1509630a5370acc94d8e65064e0ca442a87730ed6526ca729513202e45b445e928b2b820eec70588b120fa0a84a5190711c654a6e7588327065221543b987710ed61d7ca4d8e6905660a84a72951322da1eb445e928b1ade57041dd88b126f641f494d8e3320e2537c96096169c675e643b587650ebe4cbc7198e6323de382c71c52a590ee1dcc3b588470b0222d2829d053254a22caa45d16d0f4a522c83552f5916e026497a56a3916e3d1447d90c89d07106c741576b91624fb404c976aa3d718dc8f54e999d325a8c45957f18fea398abf7d357208a5f6cb3d8daf1df22cc4587969d15464622bf6c4392d695fae66187ff19895e7e1e8979ea52f307c94b57e9aab6521479657e7ab7a5dec5525457847a10741ac9456afcb01fca3d57c7956e5f1abf1d6f32c0a5216a428bd69ae301fc6b84ebd80923af2a0ac52928295f86a6f860b1f794dae1ae834f0efd5a862e585512d4154a627588baa17b148cac056b5a3e23f02ad9c0f72b654aae45a83e104c20a8445c92ab2d6a0a8415882b5056e0acc13088b50b0222e485e88bd047a54a49b556b5af0222c2955c8b320a622dc95596b5117645b484484eb1eb14dae45e88bb2a5e486c9b581252e5622c2a94c8932ea20acc15088b91176164cbac50bda76622ea6e2cdc5217956f6ade96772c0654a48c555e7981222e465895e6afbf22d484995a4a82f15eca0b57dd9de64fdcb2a57dbacee4dfc7705717acaa4dfc8bf50f3917a0f648794da1acce368485a56ab882208f4b555103882256de1ac823d2b355d06459880f2e81359e45b85172182359cadb50bda17a370c8004d67901e14943058ddd090215146b357c1a9be12048a4578386b65e0aba0c4812e8156ee1ae87972b393aee0268ebaa6ef4ddc94a57a19be650b27e6c6410f0e1a5a894c64122515d3e3cb86f50e655aa621c9578afb31e5c37a8774a08f1e5cbd655e3a9be41c2be8c61d0b8945761e8915c9d4f0d741a890aead2b0f6c7644d7d9afa5a52770cee12cee580ca9496f6af8f5f5455f96032ef62a94b7b53a591662a8c85593a4a47f4624b2b90ab154950868ce9420ae1b461c72a91a31bc25c326a9cd53117154e6a9c88b49b6736cc4585045afaa4112b02cbf32c094c865f993209e5b2fcc79651a997e24c82a70d4e123513f0ea708bdca7ab4f548d44dd9a7aa2f7274bce9715fd396e74b8b009dab3a5c76a51bfa37e2bfa72ad1bf1601461e8df8ed4a73f4e7c8c3517fa73e45fa8c4d39f15f956f6ade9188a32f56f48cb4ee19dc2462276bd33b20fa0f12ae4d5c91dad3726220924b1b915476a8e88baa30b056c8c24e579cae395472d8f670cde4b12b83c88f2e0d582eb0a960a9ba7374c6ec53b592964ed29c3cde5270d4f5e9eb8fc2ad0f2454b43513d9ff644f273fc35b1cfd406e80d88b89e77145479d53f984c24fe26abc1af1aad43be87788bca93f094ca4f53efa7de22daabcc2a12af147768ee88b09d07081474150d190ba4342845c2b3211552aea5588baa7cf4e149f34ddd9bba48fabb9c2a72ee54cc699888b6a94b52944584fd7815e09740af8fd6a51b15fc94653bf9bd24efab6ccb312b7a465c8df8a372f8a4d5cb6c97c71d4e15ecb3d97d1273e505c5525171946e4d5c8b854438ce61bc4a21560d88725832ba0c8b30c165d02bebc7a51b8153fe1a89696af875f0c45b858929fe505cbe1888f116d53febe18b31154a3bb48df8ed515e22bfc8d18ea72cf64becade94fea843468ca104e4983ce3922be1d7c32fae578c26a84d323de22eaaf1d5e3208e1114be1860b0b124942be1d5e32b7a465c8df8b332f863a9cb3d9197237e42ac5788aff25f659dc51397c4a08f578c82397d915463bb48df8a371dc25aa458097c721565dc48d2974f22e6) (ReplayFast.packedGroup 6 0x59a49908c2b2372479cbd9943929be22c46b3960d06a2026c80e84931166482c33786412ec6484c2a59627092243a2bd9c8b918165ecc7d693552b563b3c13396791d16326474f8af1289e2cc48bf91c31de65d247488edd194632f4666918f1f6a3bc4b28918d199232e46588de52a7143a6907878710c20acc33793851d1a397c91d8e670962535c9aa91f11b2648bc87457638f0e22c445986410566051445e8fc106d210447d1831f04ce5d8cb2f8d7d265639726b3cd670a96589c248980ca0ff19040a2907527ea3e8c83f86970d3a514a6b3cc49183e2f3ca1c8a37144e22c48cb97c52fb639546f08ef92bf25b548c391a3234a5384a6f90872ab619bc30686091166051466a88bd196241d49fa8fa317762f0c64c8bd72cd24c8461591b923ce525ca5a944f1976471c2a58f4d11725ecca47888f194632e4667918f1f6a3bc4b288491091e42f48c68cc919863314a46962f0ffe3f84a7a95aa9e9b22cc33787870c8241fc34b869d0aa64214a2955cf9172302c7d695cea17f15542a58f8b217d43463c590d0abe73954af98ef8a17f483c85f53b5aba63a2407a8f0902425a52821c3db028a05fabcfc3db06d25e7ac13c78724414556552860b0aaa152c8675439a87222f442b97472dce1bf4b9756a18af612f42ea96a0a45348a48aa5439a872609c2bd90431166182c27590cd0cde1b9caa886a522be223ca1784d32cca49049da9142a08750e43c38641028a19bc7d186e72aa21a7483a8696b04f50e433788570af6609ca1c90431172223c42b84931e9a359c86e974725e21bf4b9750dd87b60da4b48888f1162124c86e8f391eca50bc2a996e92d2e38e424886fd2efe22d286ed0dd1bf237cc6fb90a6a1bb410c60f88b91f5a302c84394391e9a2f3c5139197230e2bc48df91a3028a41d45dd8de1234e46bc7d091b3160e32c466a84931ace3e8c984888f10ae32642bd9093189222c486e84eb154a56f457d8a3722e62c3cb4e97ef2caa2cc4adc854b091e5aec77996f32e065c145e196ed2e9218dc6a9969b2c5d43760a284932872410c45c8f4d1ace3e8c42b88b11c7643747f88637217a0f6c1b49691028a3e8c152888f0cde215c2bd8f4b26a2483c7ee94d71d7e38e43c595a92d3a3644aeb8f5f2a62048473695bab04f22cc305880f09d6593473e8dff219a4cfc86f981f1cc647bc2eb85d10c7a3f7486587f51fc154c6447866f241e4d447a59073215e535c3cd8e511cc5359e5e78145144e465c45c8af1237e223c8438c991f5a307c6059093189222c43d287ad107a1ebcba8948b196233549078bbb146e5f1471c93572d3a5f6cb4b948316625b6497d8b072cf65be48d7980117863e8461591b517ae3104a4b9669296a5ecca27948f1976471c7cd91d91d225d24779917f1ace2a927a6c1451f460a941b483db10ae10442bd823d2d220a1c17d82f10c3a02042a98f4d0f4a20cca9885c49e9b01fc2bd85cf1e9a1754ac391631e6639b491a58258cde47aca2287af1d6d608e26997d8aa73152cb824fa3a6764fd2821d44528721e5c337904323d61ebc7ee8e5ea88b15ec42b888f288955763d787ad241e15ec4479119284e47ba88cc4bf28de1674a3f5439a87222cc275860b219a203c88c955d0c82218491d91ef1fe150e688c864107b6447cbd1933b06d25a4433d955d10c21b9c91d907f23de1e1cbd3507f9be61e1c8bc5483a3122a943059482aabb4464aae88b30c16203c27590cd2ede3d626b4d3192c124cfc385902ea23322e41b4841110ae1624aae88b32232182c40784eb2c9a35a43d288390f5a1ebc6ff90cd267e398c72f863d1cce382c865907f10025fb40929438aabb124c42b85892f4622c41ed83cb055610448bd8405080e026cc01955d27da0d447d151199166182c40784eb1bfe542c71d92b6aabb0aac8bd840507b60da4b4882672f460f3c1e5814511620ce404d980327da4edc03680692aba049488c95ed1b7a45bca9c8e60a46b4d8491a582190c2190494187870dba3eac9449342aeab0984baa581faa1638ec95b579f828a5e7a905c26924155e16b348c412f0960764478f4b0eed606e337915eb03318f43e456b7ad6e5f7ac0bd6071825605655f97dab02721ec92c5811a78e5caab97c4912e5d603ebfd8ef29c37386c9368e62b01b3d2c42b96e6af2f47d4bcb580b8b12223ca0e5809a12636ba6b9c8b30a8e35cac03d6692641601677a96bab00710341aa91cea71b5b549c6580197865f8abffd6572d6d37fe6ff8dfb21b15f8e7e197e2affb530c9c757fb95e25952bfcc25b066a47ea83ac36920e95ac6ad296b0a50308c48e58ec49e631e947984dbfaca233548c6513b8b6244ec45e57af9e62211c37e91eea27716cc94a864b227537c66f48ded1be25eba6dccdb91b7e4a02aabc2772aae41aabfbc66d23d55816373884ca71b5bcc9c696049b5b30ac6d6938aaeb73f2445a55e7996246a4af38c2b1f5a5d6abfacc2b2eb746d46209497296a5d6abf9c40d0812231abc2d7b31d55387e7488c43187a3b747678e1eaf770d741a89550a86f424460f8c269f473e8ca1b80eeaf73025cbdc51059162419488297bb1d2a5802b68cac915965b44bc293f69c7319ec1ae83230ee9585e33d878d063e1dda960cde115e64bea772c3e12d214a5e5e18dd8a53740947c056c19166)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59ec5dd93d5290234044498dd1196222cc9848589183e45ccb2b96f917863f0cbf494852efa22e46058fad300230ac6208cd51176326486891bd27162eec59888b326122a9451b8ee1112645ccb2b96f91dda39546f0967b2e1a4f545e18fc32fd25214bbe88b91f5a307c60588bb19aa52046809093160e460c6b988572902224c6e888b30b1248940909427217a5ebc7a58f3f24364032912c3251ae6245411e8329065e10ac21a88572902224c2c492252682509cbd751839b1e304c6138e1f2e923bcc5789654a7173124a5a944f1976471c9c58ccd291a5fac3378e2d284e42f4aeb8f4b1fc21dd2bbec8b311261624a4086e71e6e5df445d8f910f5e5d2abbec5891ae6224c373921b290257a44388869028a0f6c48a88bb2efa19bc86890171f9a1aec8c14dd19176215c44796e70dfa1bec7d49322af8b224ca4091029ae722f445d8857111e5b9c37e86fb1f524c8a752c7871d49360624186bd0d314ec6661902128ba59e4a34834d00ee4ec46c056e5a91a5fac7f051cf86b6473a868c88921a1549e1e795269b0b22ec32088612b7e361496196e4a27f289c99a5233954a28dc7708af115f62cc48b996b6abab22ec43095d5243a48cabc4c78d1b8d489e1119226a3cf307c8f35225847a0f9c6d992251e65479e8f391a91855521660f91b7236630ac7d68c0930013b8e7719716a35346a4a429320a87b358c6b08d5b1162026ca1e56bfa91a5fac46457f5a9c242147d097f4a3373d9cac4573186e657b270fd0851856387aae5cf232b96398ab46cc1f1826479cb465085979e5b5484250e7a1ce5cc2b45cf290d620d74b454e17a9e2385a905c2b3056e5392b91c8590b121e1c7e68fab205e544c84e53ff978a2f5c9ff55e7a10e524ab42c2a106a253ea8d5d6bb179e307c8d595b91f422f0cb4295e6afdb59f4ba44ed3917222cc01d8ed2a307575c8c153bf963a4efc58d52ab9bce37a47fb5185a29a0514459860b0b1215548c24f59901e3d626e5c6f91b95421684396f2ad2f215c2c48fbea29b41fc8a688b1111e215c2c484932d2e154c2a58491210a3d2c7df8f91241e38e2bf8c8b924761b9c9c98da2a29b4534bf888b12556527cbaa88b92e0e506cbf657f1a29a1a8c35386a91fba50bc2a984912efd45368a6907f2fe222ca850c2ed21414536458914d013641fc42b85890926223ca629103117a0d4480e972311720ce4150833107b6482c133854b1c5a1244b5e97af2d3a080c8cc8f3f1cba4d648cd5723911e1b9cbac90171f7e45b4a45867b07b61904a74878721461a74b91514d891e453483f888f220622f442b858907b643442a3854b0aae38b424890bd2d7e4d6cbd78f4b2a2621a4bc490af2afe0f0c7f094d7267644fa8a6d14d1166182c275880f1ae55fc644785890aaa38b4929513fa27e1fdcbf8514da0fe223ca62914d11723eb46058c1f18922f3c513919711625f146e88e551bc24d5c51b9093160e162468093092d3a520c59891552db25be4b3d8cd529c2603c7d097e317ae46cc61590872f09440e43a8f30b01f603c5e2514d911e162437397591f221ebcba54dd19ba256f26c2c3bb2b7e45b4b1f4d819b0236148a6507fa0fe22cc30591032872069c9c285170aaa433a83fd07f217e41fc3cb9439220606ac0d4866f028a5ad42a9849123d542fec0588bca2ab45548b951eb9fba47acbbf507fa87222c4881907f1172069c481938509265a5c1a6835b217e0a9410481292f464d6482183cf07965a5490f92e2a17f22f44478de5217d4b8e03692e2a0ff41fc45e92131162440c24994ff2d2e0d74aa886e92e5d41fe0a29439220608240d481ab092604a4bd196b5208619bc3c3816920fe3d32881d103287222c4bed950f24ee22f49c283ff10ae223cb738ee50df6097c74f90bea20722cc30584eb101e35ca93bd4392fb60514aa792771162543c12f8e9f1f465fb48819385111e511443b87af0f5a483caae90b6a20722e4b9a9103207247fabf6c66f0f0e19043508696a4ef5f6c458943904aa47d46dd88b31f9206bc93b4d57835a071c0ab82031aae5fb2bedd7db09d6182ca88880f1ae560367db980caa235f6c45894390926544404d920b2c1a0d44159866f2ade22e49aa82671d3e3f22a88d7db116250e4a88905728725f6c0a283d120ea5c6282bd057028a50e49fa817102de22e41529082a0af22f445c82a520ad55be275860b270a1e1c320956f2589415e7db866f101e13ac305885707e2415c86f980d205a5e826fdc48f2659420e337880f09d6182c9c2885707e2415cb2690df267e420c816878d285a37ec99655118cde13ac30593850f0e1904a888641028a41d4ab792c4aa2322f47db9511258a44a434e9550aa2347d4a885719917a3edc1ff948b2c9a21d4c0693db091a4b52a88c14520ea22f49098fb707a213ac30593852a22453c72f9241091a5c6478395e127b6096489d8e9f219d5f6ea1c97db11664e1444785550a965afcb6690cea0ff190443081451f4641fc271951e9e9b22cc0a288bd20ea4fd47d1854b1e995f6ea1c97db0cde4e14a2291eb10ee1ebc9079119092247babedcbcf287228dc51388b1232e5f14bed8e551bc23be4afc96d5230e468c8d294e129be421caad88b3154a424c583935719aa124c60f8d67013658349058351056640745dd8bc317ae) (ReplayFast.packedGroup 6 0x2a9477691872342162445996cd2fe23eb4be288bd07b632c442b8c491a02074c216843703a2073c0e48c9902ae307c51b93572ee63b8472a8de11c663cfcbd78cd51cca39a45878daf234a46bc7d091b3292e5d6c7d68cb1117a04941bf8e5d19864fac6d6575b9ea65d6caf88e950a4a429abadd4692b6619bcbc491e12cf2398401d975b2c6d39a67708a27231138ce45e934b2a8e0484af6823b1ea63a26a3496b8a69756cc45e934b1d12011c71997891cc1511ebbe88b10b125f140e9842d086e073c7f1c8bd047a55b475d946901023d7c7f184ff1e7e5f42be2d7c511755306aa68e5e9d070f7c741575badea30aa854c41721515de61ac804d2ef15e2680e978923b94d4e03d8ebaa05f4cec752577d9f925df26c1cf331cc2360c86f53cf841201fc04d835128d203b2bbec88f2ef95e3e20e820900fe026cbc793cf028a0f6c76890a3079e51a2bbed77d117622cc0a2902f26a65d7cbad8129083a0f6c45882090cde5304a408369288e5e0c7688f65285e39a445d9353205e5d6c094841d288e3d94a179481116605147d186410dce5d2c3d795fa9cd322e4a9393c728d25ae473493cb035257b47c4920f02ce4c8c8218fdd008256eaa60c8bb29821bf437d92492e09530645d977d205e22c4acc85890cde01fc10490d126a65d6c20e94c11f22486c3d7953b241e3d9485790730f3650d424997112b4e182483657598b121b9cbac8f910f5e5992bbed02f1ffe22ec45981452eb61624458977d205e22c404d820900fe5e3cbad93cf11764d4c20e85892b2610ac7b29469285e3b4490d876b0dfa4c8abbed5792ea23f04bac88b8a6a722ec9a9902f11625664bad83db2efa1074bc1807f0412223c459814511761e9442b85891dfe4344ba3866f1c2e4d647c5881b241e4614ad3968b21ce537c30486b90d7e1aec17f920306060c14b628f951cc23cc4a938f8907963fe49f690e0aefb5f1445d4dada3825bd46d65353911e16249a9980caeb75d6c45e88bb11663bfc2c4902f117a22ecbbe87a510ae223c70b90e50cde440c45988b100760f443d28145205e566403f94812f2e45349ed968b21ce1a043439203281a53aa77fc88f0b1222e477f8fa929021b9c3d28857205e22c4337926f2bde1e1c3209701303638947ff9210aefb223c45e88bb220622f445d8fef195e32647d68c1f166228dcbea8aa51dc239544599309111e16248b996572bca59ec81788b12b325df460596f518563104a409579189252d4a278cbb199a2f3c5dd95b9230e468c8d293d5210e556c8d991bd238233548c78fb51dd259448c68cc91972328ca4793151b1e48cc5e1577d911e3bfca408fa92af2606a71bce370f9140be7e4902e9c674d647198dbcadeb2eec5e790872de958a679f841127f540be44788b3028a22c481783d1007658a4be1977d1ba232c45528eed261235cc1ed85891662307c51b91f51dc245cc72a96571bc25be4b3d95b11a02376445c8c0b1f5a4fac45d8857291655ec70b91cf26b2335488f906b1b7641dc6248c992dde36c4bfa8069198633149d893831e124dea6ecc8b3028a0f6c2c486e7243641aaad8d02f11665df40a290751ae54ec61a0902128ba4ec475195b0a05f40bc6248b3121262c1c5528eed230e46845dd91b111664c2460f8a3722e63b84b2b8e552bca5be4b3d94e117863764bf4948523ce22e46058fad300230ac62091c71a02335475593152d9e3bcc5789654a38f479c45c8fad183e2cc44599309154a28dc770902f22e6595cb7c8eed1caa5794b3d8bbb181660046158c4121262c1c8c391a1236253845e18dd92fd2521462494b51d165df46e88cb11ae60da466a924f1932513c65d91c723fe363c98a948f1f36476474897491de62bc4b2a51ffa3fe5cd28f3c8bb205e5df445981451ae6162437387870c8219bc9c88fe909a613546d191ef1f4657ec7e6974b0d3650ba817d02f11720a844588fad18162cc48498b07154a3bb48c391a1177646c4bbe8dd1196222cc9848c1f146e5d54770908722e62f3c72a9657235e3784b7c8fa12cf62f0ca4296d51b1e4c548f38c131d9e309c74588bb19aa3264a278cbb238e387c42b977d11620a8419c975506a235ccad4809b11663eb46e88cb126120f6c8498b070b122cc460f95271cfe2bc4b2a8ef32e923a4476e8ca31972333c8c78fb51de259448c68cc9198633147bf967928d220046f3941321364eda70fcd011c3e5d24bfd8ef2a1374ebc84d502f9ae6162481786e7243540be8178d7311665df40a288bb07b60f0c927933b0cf6162480b90d12bd23f34aeb8fa4a05f0d44458809b203a22cc6b9977d028a22ec3208dd107b65c0420882b32ea6362c3c38fab0d2e597c35f96c527d239c4090902f1ea612ccaf894df1d414fa6730823527d15df66b9977d116247d45988aa51dda28dc7708e551bc259ecb8694811a02224c45993090b12307c8b996572df253849c588b918163eb47d091b31176215c66a980f116247d401d83d1112605141ed858904b6428cbfe921b240e1dacad3580f9892603c1e88145047a09541ac8fd3244a5ff2c07d08518563104755931521262c1c598980f1b1d4896abd918380f6566a9c5c8b3112616246b9977d07a252040a283db0dce3cdc90d88bb1f221ebc851974aaefb2cc45528eed146e3b84b868e551bc2)) (q (ReplayFast.packedGroup 6 0x10e4a6255b5ab6a60946b48d8907c20984b1c888f2f0e5a84b1c98251ad256d46c48261111e3f04bc356a1917a21ecb5090530f0e19bc6c25053a0a6418c1bb8f189ad358e444795b51ad25e1e43b97869ad356d444796391ad241fc7db86411b16218436e8787251221eca509739280e1354b2c922b1c39362e0a286551b16206c3cb86aa9f6f58e46b495b51166182c2758fb7219a46626b4d6392b6a35a4932873b09661e1c80d5265917a609493296390af656d44308641028a5d4c8c2977d0c1a5e7c35c86091e4613a48658e2b0c3e3942bcfd4df028a22f4bcf8d8b01364a3c34b8e9523e6429488093f501f2051445e8d8b07b6600c1b483cb079e51a4bf987552da55df6ada88610af65df4ada88610af64cfabbed09d304a56d445e92650c825e7c0a28d8b2ea63c8c3c38696a4cb56d46b492651166203c43096390dba49bcbbe8ea4a4cb5834c124d698cde56d445e8d692c726094320979f028a5d4c19c88610af61b743c38fcd2512597cb8a8f229ad356d4459860b304a203c32088610af6583478f8d68ab6b6094b1c88b92b6a098493294c4ab6b56d4b1c94c5304a22e415583391c0d56d6b1c888f0af656d426a84d3248156d6ada9639298a60941338e270c3a223c2bd90c110ee4a1cb1c87972d3e1534bd655b59166182c27590cd2c72223c2bd95b509a64902adac57b1166182c4479250b02721ecc0995b4aefb22cc430860b0af64cfab85cdef2e156096c129638a20b537c88254078f2e19bca03514590ee450a920c8770de6450a844d0890781466690994a11cbd5a76803933eac7358e4b4e8589111e486c37d91990dfa490445d84eb0c164514b1c969d2efa1624447921b0df61bf48b688bb233213acb66926328b6154495c5145a19a45142a19522a3335df445988b103ce58e4b4e836d06d6527410195b326ae0da42c4916d2332223c79b88b91176215cabd921b29e24d646058c49146e5f548c38aa51dc239548d196cd2206340464c83db02ae421c3379789144e47f4b3c8e6119aa4624b3381212bca2eec76491a7009a011ca6191d3160e2bc48498b0f1dc646aa8ccd77d11665b34b1c969d06da0daca4e820306d2162445d885722da0d44458925b29863ac4733807b23323aec249888f1e4e19bc90d92550df61d8430e92490d66544c3035103ac725a741b488bb10ae45b46e0569d917a5f3445e969d111e440c45d569d916622c4bbe963907fe5204b4e5639917658e44478e2d2efa4ed4be2815720ea45349da83db1176215c2c488b12c7213ac305977d101e593486f933f1d4a176445c84110132223c10195d32ed256cc73095471eca5504ae69250a29b5df40ab97c5117645347d496391bba60329dac8bb117a5f148c29639301a3ea46ee573f8af25cfab1cd7c52efa055cb1c88bd07b641ac9da5697a6760f0a9dac88f0b1258e445e88b32f8a22ecbbe8157040622c40f3969d276a5df445997c52d3a58e445e809903ce080c447866f0b120f6cb6688bb02ae53c4200952f2d2e38e48e783c3064e0f3cbf8934b0242551c8508f52a76b4ed4872975f2bfa3b440d281a325ce08d4b5c80312be23c229dad093160e22ccb1c977d040622c445e80992f8a2a947769187146e3b8472a91a31776055cbb891a72b664d5c0f3888f0cde16241ed8cb12d9a326445d8c1f276a34045139189161e36bc9ea96171f5a5e2494c977d2c7222f44588099040656cc45d8351203a59e44598aa51dda461c51b8ee11caa468c5dd81572f8a5dc48d39093160e4d5c5139189161e36bc9ea9173276a3404843866f0b120f6c6588c99183e3eb4baa8cd507862f3c99d95b92ab62bc48d997172d762f0c6c791a918565a3460593fb2c525c8c73893e8a53359e466a83c31892457c1e78c0b1f4246cca4b9299289e52d46208c2b2dea0d648548fe2ac2f5df4b1c88bd013222cc0f3888f07b65b34be288bb02ae22e47fa86e70f0e4ebcb4b96171f3a0f0a9dac203117a0264b4e81e7111e19bc1ed96cd0822473c9da8d5711794ed68af88b92a4e4ed49a5804702424bb474f5639916658e445d8589111e43943d288572f8a19bcbbe96cd11620264acc91f92b8a366492f92c929e222e4a4c835d1b8e461479494bb24cd5266101807f013256548fc8e83293242b417b82f101f24b9c1818ff91b6e4842b1cc88f0b1222ccbe288bb2efa055c881972510ea22e4b1c96e707a222c40f3969d07e23b4ab73c8bb2e4a22e47d688572dce1bec37e8c0b2efa055cbe2888f220645345528eed146e3b8472a8de10f4a16248c391a3116619bc7f796cd1932307c5dd91a7116202640f3969d2a0a06b40d795f92be6312490b94e1210a2f0c7d08c2b1b1e33548d98c41262a525ca5a948f289e328c8e18cbd199a463c7da97932ca246346648cb9195e3e8cb1f861d275613f47c592612efe11fc94a544780d256428d5cdaf23555f1645d977d087611040e981d1039e1114be288bd288e57f420e82351da25d6445c8eeb2efa5b3422088bb088a10ecbe294472eb222e433788bd083a0f6c0e9842d086e07440e781c902ae22c48e98e329dd722cc275860b0252107442b858900fe06dc4588eeb1b5256cc6c1544791765df421d8445288e38b630585891c5a4942a23d447179e5df422088bb088a10ecbac8c0b0cde421c4589093160e) (ReplayFast.packedGroup 6 0x433403b8f7ea19b104481090cd28b93b9620895bb2b3a3ccc1ac8d750d554dce1b49372a18b431472f5181a3023eb476e53b987a249149cd4faf82be05749f5959f25ce51649e152cdaa6a4b3281dc58120755a0642c85812d0141febcc95331cc53d0e43b858127a53b8677097e6a6e709549b9549d84aa0f641ac93c324e20efca4e8e5d00923d0c13f8fcab04f09541e8814d273a3f4c9f24f15ab3e53ea8c1d4c32af6460a77ec359009a095477e50f1872a43c29cbd0f908164e5aa49cb072126524ab8fc88f2d1d5fb6bf695ceb027186cc09543f90ae47bc793544d829a513299bcd7f266d60866bd959aa96f1e94a5b579b84ca5e6c8595053983e3eb49564f5da0be07e475195c8af37365cbcd55cf983e573a9e9d3d3108135b637988771db635b4a674f29917a0f649e053d392ca211a84bc8b910aa425a955c4fd25564f4c30d94f6a30b462458756ef883a099485981272f3538d61538e34afaf215cbeb50f9917a08f41f390f8ad4f42ec79f96a6ac231dbc3b19236a6870da4a594e039c064d0ab5bd6b72156584455296eea4b712f42ea947ea6531014204917aa627307c7d693129eb33fbc45d56a1a79e52d2897c439118e3fe419b81e9225d42e68ea90b8a79f3eb4b6b4e93917a1fa47494dcba4263a3a866c34d2dd55e3e51b917ead635ac46134edb888a3b6aadacc27210e591aa80cf9f22fa30247d68edca6a7080c05593529d7b02bc75e4dd3a37e468a72bcef320a151e69839478ae835694c0051659d1a4592965c8bd10364b2a9ffd3ff18255a2e40d84fd1ed149c60ae9270a8f34b4c9fb57f985421104bfc4efb994a3bea822cff92ad20f0aaf3cbcf2bcd552eaa58e629e4b22f432788bd1e4a22f440d8f78ae13123cb8457e7a32e5f9ab47c6fb1f21533e3798877299d5a0643b9680a1631e94b0255f79cba567cafb56818dc2211a951ce971bc1581642c858110ea581295ac48f25bd60668c99792a1b316fc988573f946e4d5c9cf521d917a04841d08f529f130dd41bb8f89116d443e141910e9f133ff482d502f895a4c42b77d39f2b49404698c8ea49cf35a0c73c9010a6ff4dfcade509d99324c12954d679020a5172950d37725413f96c1288b708763f9293cd08525593f96c128fe5116649e4b2d9825116e026410192791fca22cc45e885902ae4aa479a8581035e537c84e92d92dde40bc7c45279b04a22dc10180991e4210ec95481af07fe57d493c88bb304a22dc04c843b2552080c0ab93851e6a537c7f288b309d640aca7385d10bae1e9442b88b309d639f4407866f205a48742418dff2e7e436290ed21d30324a5293cc8bb117a0f6cc1288b7013210ec95483ff07ee10040ab8203035e4e1479a81eb1e4222e47f288b32056176493c93592b664ad4bb48e612a8e048411d8e891ebd49e6c1288b7040602640ab8f3529be3f94459843b25524e1482093af2056174c27594e710ae0f6c1f883ff080206bc3cb8f892dde49e499d867b205a50b42418f41125a537c96c926d25454ad61ad92b4afbb302c45c94911e9e30cc61a93071d220c64bee9748af0f223cbc35825b04a22ea6b0cd612d01358e6b08d63287a42c28fed1fd2d1e3982800c287050a40029bfd37f22453b86770937f20893b7e8c98ef0aca3328cb284f7d979e421c8d751c38e161c349624f9fa30230fc7cf4edd987a3b728edd1db1995538ea7191c29df7538c65e544fa89e470ab28d44f197941566168c42a36f30ac8db51a19856310a8c3d18723413b5676a91a0a33b46748d051a3a30e468aa47ced52345472668091c8a32b34048ca51939a02464a721c7751c861ddab01d3af218945ae8b58e971dda2afc8c5960315f65794b3d95b92de630ac62094b5289e32ec58795a517862f5cb348c13184e30f4a478ca31972333c82a96511daa468c8d393d51f4246cca4b91c51f6a3bec7be8d2a9df73bec76f844528f14fa69f488bca5bf4b7cb455235a46a22eab85cde72e1542a61eb90a8aaeb55d445d4ddb9bb65d02b07d60f116d3de67bc88bcadb35b6445b4e599cb2395a6eacdd51ba54e1e6f19386aa4f10a4a9350cfa19e22dabc1c41b2f05505ea0b88b6a73f46249cf57ab9d325eaa906c25124194e369c69084a31356f48c45677a6324b1a822d0452ced58e690e98191cc54d0e9419342a49f3e848da5825b04a493cb1c84390b12110c42b95010f4a22f48b695b52f1e56d4c12924f2c7210e42c4844310ae54043d288bd22da10ac21a88b30c1613ac8668dcb108e3cfc9e78ed0aaeb18fc40090caa49f493cb1c85892aea58e4c1295b52d423d64927858926525e3c45e524fac726094ada96a110c23d64320924f24b60da48c28ffb278e22f48b694ad1e52399c0a287971eba0f84829866f2b7e60827aec65510c23d7483e95bf287e5c7cc104f2986d222f433d82610f2e3ca435e8f15304d493eb1c924f1eb241fc7d781450caa4ee433787971dca1aaa927cfaf1eb2493c45e4fafb04a58e41308faf20fe19543cb881b1eb93ebec1282612b6a19ec7d796a11eb219040a288612c7222f41ed97530dc23ce483c8f651ad2584c8c2925d2d323c8c3aa86b29f5f3d647d798249eb35a8445984eb0c164334bb784eb1eb15a86ada98252af222e26c4d3ed21fd5bbe1ed91f52dde41aa6b4d8252af256d6c1296392b6a))) (q (q (ReplayFast.packedGroup 6 0x36f4a908fb0a33b4a4c86d521da43a1104658955f233a48f445d8c991fca2bc41a097c31892424c5838fad183e2f3caaf8c0b0132080c9ab98251666465c84391bf235e28dcad98de12dba59eca4b91ed00765f3cb3c944f296a414c84295a51dc24a428f6ca3715e231245e78aa32b7a45cc51391dd25225f7cb8b96792daa42147a7cef31e9d48f6c12955f243a11047f28cb118164d5c599923c9dc3289c770523d983e3eb48438bcf1776424c5839197230e46c48d796dd18922bc48df8de12cf656e4c0c930f2b4a4a4451b8a271dc146762208c4921262c1c7f288bd0b023eb460f8bcf1962302cc128b3329be079c0e28aa32ee62bc4776919d237e3784b3d941f2dba37d48fa93eb1cba48f48b788bb1932215c81394e7292e1764bb48f7f289e52d4829938d2b4a5df6ade92909beb31245e78bbb210e56f4adc92911dee606290ec58102ae609497a92dd29be48748b688bb10ae607a90ec1570132609496e92f529be22f42c083db251641ac1e1867b267622ec275885726d2409c8a4933f24da4ebc74a8483265a4a543c686891ce643fc9ca921d1e11607e45d84eb2292203c241981eaabf557c7f297d71175557eaaf8df52efa60940ab92f51fca47b445e83db1166216443b95772bd245b4b64906b267640426fad55f11663f9442c86e70b0237d42c088590dce5d9c7f28859117a1b9c22294e522da10b421b83db01323cfcbe4823d21ee51a4ab657c98f0e3f9442c86e7088a539441884412abe2a8c77693a52f923954459809902ae609475f88bb1f221ebc7a38fe50dce111442c88bd29ca3cfc8b6842d086e289c1019357304a2ccc51b91892cf6507c8bf81a3034a3b44baf8e889e8f3d1ca6f9369204e40fc9a785d12bb24a4ca6c96a5100e20347b94df59bea557c4598fbf02ae609497a858110b220b445d93690e1a52aa7dfc787304a055c97a94df117a3f942c083db2abe22cc42c86e724363efc835867b280d37d6422916d1be95df62228441203537d6c12815725ea22f42c083db10b241ac1e1933b20234b64808540791764c047c8903f268e397a8bfc09904063f9442c86e7088a53943d7844110623e44ad98a37038a2f3c6248fad183e289c6589357304a2ccc583909310e221a48c295a52daa48ac8e8834123ba59e45788c9922fe525c7799407289d47462758ebf0cde474432096a525fe39649a78f2b1be9557e7f288590dce0264c1281e725ba5e042c08445086e10b49f297672abe45b4438977d28521e1c7f286e70cde5a9442c8ebf11764c047c884eb25fe19048e88531269e39646fa577d8f0e5df2a14c8bd07b63cfc8fa803b27d63c0c8f08e5d28d250a487a577d9fca1b9c42c982525ba055c04c81e70b024f94222955f22da5d9c79f978104064e64bbe88bb144e465c21b842d2a7a2c1c8499187154a56f472a92c12b563c54599967b283e2f3c7d68c1f117a0f6c6588c4926ae28dc8c295a52daa48ac64c94971dbe60945999357144e2a9451b91852b4a45cc04c81e72b565e0462492dd088a080c7f2867b0efe0d749fe9679289e52d482995711de62bc4b8b4edfaa8a0f045dd933b210e19bc9878fab300e58bc76f553d917a079c04c8ed12ebe4b9ca34953c9e2b22f49b6950f06b204846cb8f14aefb111480dc7871edd4656a7e9194a4cb3c94a4b96472d42513a7a7cbcf27fe593c9e78f251e9d46663f495329e9f525c7a74e1dadaa3bcc70e5195a37a513eaed944f23293876b2798199f5a307cc039053296a3a2cb239818a4572f3cb6a8f2ca80f55c46f14f59a92e3b7a7a7d1c11e9d3edea5a8fb6aca359447ac4edfa382414c7a7d1c9296a3d3cbc95819984e524478c8edb20c54656990919530313d667ac8ede9e5f189479757398f2a16047f092af0c364eaa831d693238a47248318ee89b1752d46138d8aa513524478c564b9d16592c78c4d8ba9223ede7458f189dbf538c76f4f19ad2647148e48ef120c7464c7188c9926093d3e7a791929dbf47249908edea8f32bc4a3c88b4a2cb32648ed5489a912459472f4f4fabb64c8283ccc2723225244778930520f13a3e37e8e8ea8f35244a3c8f4ea91f4dfca474d859d2e523a7e0ce5b291d4dfe9bf8e5aafab5f5472d4ff39fe65a426b4d7ff2fbd3e4e3cb8f929d7b080475e4f2da10e46caab8cbcf2c9e358ac0bd051302d46d68da95711e593d3e60f8f4f1d22424cb0d53ff979e4ffa83cccc91b7d49368ef8f049ac7421cc035815a10e59a2792cfad2369378e82994b4a09f4f5cb3e8bc5209d377e6ef8de31e494dfe8cb937f2fcd5f56be397d530293ed66678fb49c63333c7185195999a4652990cccd1c6146de6528cb89f872f147e151c999aa47228c8ccd52321556eaad91b69e5b3cb48db4fa19f4246da8d9d55b2365579679691b2a36b3cb48da5189a3125792b2bd6572bc9581eb039320ad6f581c60a5669acd23052892d1251161586eb0d95e6a47f48fcb5b4d5b9ab6358a7c4c9211f1137562198dd4a6e710ec9b956efadde22f26b0cd5b1ac15c5eb8b937ca2e345c451b93572311376e6ef8ddaa47f3b8491f541fa34a3df2772d4211ef937561028dd4a04b409436492aea8b322f49f582a508220da4a2c93c320d60ef483e8f131dca5014a0f8f631eca20344038fe124993ce6427886710995856b0a925aaea7) (ReplayFast.packedGroup 6 0x380e2e992d928214a2e62488b918162adcbea97c725f659ecb7a908717762f3c45990ab15465bdc6b4930f2c8e4f3ca5a8ee52b723c94a4b965121725d24513967cac83307c7d69640a67b2bc46b44e23a10e591a740c5d5097a496c7408e22a56b020495a5813a4b613f440d8655246e604c99e575182be05748d658139f021fccc098f66a9175f1c55b88b3154642acb7b963cabbf3bb48918af1252146fe12e825901324b9c9cc52f5a92e513a7f2cfe525ea22e40ab88bb237e1104aef948b2fae22f4ab3951b1165577e45d8fe52bbe5f5c45e5195a3424652aefc3db25ea22e445d8641237e029c2208fe50b0221640ab98250dce3fd43c3923b24de4ebca3a88b303ce577cba8928b22da0db490d95f51c061dcc3b195bf06460c9c18f94b9276e4afc892930b1af651f435e9157296236348078d5d1cc14a2e1ed844102ae428c9459179063e44928dfc8bb1fca160497a88b910b2055cc1286e72fae22f48df8df520ee1114bb3921b1e7e599c45d92f511723f94beb815710b2160427586e720ee4f943d788bd088a486c1ed93950cf6422445c8859247619d49a8539591764bd445c8fe50b0213ac98b88590dce41dcbb393e50f5e1114b479394accf22ccb3381e700764e3c0c090b50cf6026410193ef1b263c4c03d8d7d1afe4f7ca004e53a96a418a9cac4eb11721b9c42c8ff50c821e1caf79391272a203c73e934f0efe3b0472286bb1ca541dec128157237e22ec7f297d7117a41dc1ed906b06d652f40ab91bf11764bd445c948b2a3552f645981e7007652f4b448f1304f235f28dfc8bb1fca5f5c45e83db19624bd445c86e718922bc42c08859181260945998bbb1fea19043c3923b24de57bc9d79197237e374c8d88c9928ea22cc55281e7261256f497d967b27aa4b742228437085a35b49f297672d1e368c60f87af10e221a433a9393269a1dfc9a79173279a0d7472294d522f21a541018d6927fa201440598011efe23247d08e75292e513ca5a92ad2cba4134b2996830db643c296ed82525ea22ec91d947525ba22caba8c67b1fb256fcba895faa8eb22e437393011fb251d2a1bd6d7286e4152983d4b5260e4a22bbcd5a51eb157fe3798f429eb3307cb6e98011eb13dae7b58f3f2bfd557e3b3876f2431395e94b8e5730315f768438c0b2c925f727adc8b3101e3d6c241932c9bc72f3c6c28e9718923eb460f8bbb210e465c8d891af22465b7497d94972cf6378ab90c6e72e41378ea2796f51bc548762c0885920214bd697a8fe52fae22eaa5bc857296d55e62209578a5eb3f94c1292f511664b742c0921d1ada22ea90ed82525ea22cc96e84450b0222f490e950f2abe0d6411e88bb10ae5de48b69182aef3055c4598099304a080c9cc88bd07b6013496e977919625e04a2b91f519320d6421684371e2a102c7af8aa5181660945998fe506fe330c578977c9ebf05fc7af96950306061c9ae8dc49e2b079c04c95ab1e294bd60ab92f51fca5d046fa88baa5eb3f94ba086f325ea45b4afa88baa5eb4874ba092f5117557d643b903aa5eb203c7f2885709d639f4379804d117a0f6c04c820302ae609443b85811ada3d0ca3292f525ba19bc44594df294640ac7b193af2cfe3a542418481252a50fc739863d1cce1a5cafa878d1b2e43fc0bf91e51ebd5d0690e804d117a0f6c04c820302ae60942c09779047a5d0497a8445274a3bf445d81212a42461c42b976121f14e96c1281572e824bd4222921d117a16049d2916d24363cec7a58e6526a6530a9d2d825243a22f4a2b93f91fca32c4aaf8c0b26ae2ccc8438af1274a487445e982502ae5d0497a842d0132080cb51835921525de402683db2b5655b478a91fd01f203ec2058ff92a0e45644635187917a0f6c09095211ebd4e968498b0715463bb451391bf274a3784b3d8c1f1f5a2eec776918723624f54b6e8c492522569494b981920a25e3c779577d9776424c6248b071f5a307c7769187236246fc6f0967b27aa5df4b6e8f58ae83080c45e921d06b242a411e80992ef201341ed815703d60794ba082551dfa3f2c0909521272d5d0690e88bd28ae079c5518eed15e246fc6f08dd3304a2cccb3d91a529be424c9fc8c49160e026410197791fca16047d68c1f1962557c6058bbb27aa5b7457888bb193213aca7394971efe513c9d294b525225d04829577db0025df4ad2521da43a36f47f288b30b02609496e975f9ada22ea77bcef724c937d62c088770de635b4a45903a9b7b36f47f28581243a055cc128df5243a537c0f392db117537d697a8d6d11754b6e43b858124b619bc3cb8857267e4524823848325b5487645e955f0132080cc12921d11664b749cc8437085a47d46fa975f083a4b9ca4a83b52a7937d690e8aa51dda2c1c8499187304a22ccbc08fad183e2f3c658955f18163f945998bbb210e56f48d891af1caa4b04b6e967b15e237d28fac8b303ce02640ab8da1068247d485a93eb2c3e00ec6c997cf1cba567ca23521da43a36f603f88bd02525d7c7f2858107b602641018157304a36f4337807f117a04a474185810132537c0f381eb1176215c9b49149303e4ebc74a848122da47bc3d78f4b1ebe382ca3490ff2c3a4d126ded2f52d461114973804702fe15b445d84eb101e5a3c6de83b5243643f4a4a86fd1d2a46726dec8bd083a04a41ed81571ebe)) (q (ReplayFast.packedGroup 6 0x2c1c8558bbb1546522c51395a5266a4a5c8288e549c8f2f3c84395b92c924c3cad2963d144e5d32962c8b9247657bc3c386411fb24b1472393171ca141ee45e83d920f547368e68ecaa0ef079c0a6916720e249caa2fcfe5215622ec76d8bbb18922adca2f888f12c2215c59990771bce4d5c937928b2ab23f446058d991962326404c82011c925d3c5788aa31d2e36147768a2723625dec8c592fb1ad259eca709801249e525c51b967d302e4f3ca5a944f1e3258bc85c8d7106b25d226ccc857111e3b6c3d288732886366404c82011c925d3cbca94b722921204a9a528b92c222ec42b907724de222c442888f28be3b6c7f2928b117a32c404c820128ae3924ba78bcf28cd4a2e64c89611176215c83b926f1f5a307c9ab888f1666517c7f290ab1db62eec6248ab72cb6302c51b809904022bc4ba797c72faa392497d928b154659eca2b8a27195e5f7aba7c4eb1db620ec0d3979529cd519e8438bbb16662adc8cb977b1f8246c48d78e5b0cde215c9378fad183e203c27590ab18922a8c8c596572cf656e48d98af11ad24c3cc0c8c0b0f0e19042598fcd1cb21c6c72390150e963caca335077911e517c76d90770132392283bc88f1db622eca2f90770ad2120c40784eb2292436ca6f8e9901323eca82cc3d9213141de45d947520ee215c40784eb1cc618f49d69031219620b43d78e4120b212049a884bf2e9d51d691d9474a0ef41dca2f888f1db64ea404c8e48a75322ec2b48483111e517c40784eb1db6452486d94df1d3202647d95077a0ee4ea46588c99111e22ec42b896128be203c2758edb1776312473193a30c7a4eb48658e4120b212048f7913318164cf455180991c914cf65998fe5156e523c8d8937f2fce3eb4855918b2cae59ec9ea933d1eb141dea2f888f1176203c76d8839034e4eb4731931f090602646fa53a99176215ca2f880f09d64ea424190772fae223c76d8ebcafbf2ccca4791b127aa5b7451b917126ae5f7c57898012cfa4ab4c0b8d8aae5b120cb96545f8b02517ca75887724b553ae4b08fe511765504a75876d29ae3f62a75cbbb156e424c5838ed5111e2ccc8d884eb10ae1604513937f2fce4b04b3d93d50baa409c93793571bce222c40790ab18923264a75882f28fe383cb7854ebafae32c451b974d013258f4ad294eb18161e1c3208fcd096652fc8658e4b1c8e395aa75d2971f5a307c51396dd1eb258bc84395ab30322a8c99a9050a8bf2eec7f28ab721262c1c76a888f166646c445d95410b02215c445888512c2203c8558c491fee449ca2f887729d6326494688bb101e258442b9541224e517ca758569090616044458885111e13ac76d88392956546c7c6942d107221dc44785811176222c442880f09d63b6cc0980991bea513481a542d917a02646fa83f108025134823866f1e46205c348942d0f0a4ebc95796f0a51b5f5cafa8cb10f5a28dcbe397d5258259ec9ea928d18163bdc45d880f251a302c5dd8fe5156e424c5838ed5166646c451b97d52f8e4b04b3d93d52bea45b4beb8cb121565b0c25f8a2728fe5d342ec963d2b4a4a5cc008b3317763124bb48f7f24ca41447798af12ca95b0e04c85690906203c2758edb1fb2397c94996c329b214fc86d875b0c22053499886911d0e3f9c1028e7b079e0f2c0b8970e9def2f3cb7a866f1e3e56e451387b72e9a3314b1e8ef69caf16bc3a58f2aa51b1e1c7d5876d251a3f62a75c8bb101e258442b9541224e517c43b8581111622142758e630c7a40c486590590fea39042409351097e51fc3998793255d449e45c923b2bde1e1c3209126a8bf223c5999093160e22ec4078fe5156e517c65894eb1cae15a42418e6d117a223c4078edb10720da420894ab2a3654547c680990cde37d41f8973d27063c8c24786910ea6565c99290f69caf28dcbe397d5258259ec72b8ea51815395e5dd8fe5156e3b548d893d5146e5f1c9ab8fad183e3fdc8558c492dba289cba6963d15e256949be8e56a9d722eca2f8cb11f5a2eec7f28ab721262c1c76a888f166646c4aa0885712c2203c2758c491cc64e8c31e8c9929d6432c41c90591c8212049a897e726fe4b04b3d93d52266302c7ac95a515e24a42899c78709621c6aa2fc857111e203c2758edb2fae1e94b1c84830ad241dca8d94eb1f1a40d4a2680991be940d6beb9035054a21d427e87a50b0202641ac97511bea06bc0d683f107ee0ffc74f90992166012483e945f2266445ca848fa71ee941de3378f23246e1d4c3484df5901e13ac8b3914921b63a64bf0544d87b20da40d781ad2132513474c90daa6c3398c31e903121964d8471f91631f0151dead2947722ce522aaacc8610f0e1904aac52a3966659ec57892a2a2f35d5c04c8eac9b1b02647244ead8402069c7b697951d323ab2a3ed0872c914c2e98796072e923c94b5b96a1ad424bd29dbd087300d58eea599798a77b160442c93189d7b3af404c82011c9a356479093bd017a57429a4c5d52f3a05340f3916720e24e140d781ad0b9e384485980811e7e4d24b1d4e3d9c7a5b2a7c3c61b1f0d592660f98072ab64bd4a5a905323423024b2452599fca13f404c90712d164964708848f258d52e633792371d4a3c8c3ca880923864abca8158138cde1e5cc094e55a1262c1c76a8eed2246395496091a72cf64f54af292f5296a4ab4b038a272669) (q (ReplayFast.packedGroup 6 0x3024a2f88b3029a3f9455b9093160e3b540f38edb1776312491188bb24d622e4320878710c2517c459814d03ce3b6c33780991dce258441c96312e0206b40d795ef2d323c8c6da96971cba3894ad692812635488ebeb888f12c258c46588b331fee46c4bf3937f258259ec9ea922311765f5c45e858112c2223c45c886128be22cc0a681e71db60f6411e950f06b2431c9ae933b28365b24a6194b1266d488e5e796f50cde3c8c7d096992b5a4cec9f9922315e24ab494894b52b4a592a9aec8b90f0e58c43208861224e1ebcafd4dcb9f16372a940d3e329a64fcc94050019db64e142f99166a4d7517c459814d1fca2adc8498b071daa079c55288bb1db62eec624926b2fae223c4b088570b0222f46588b33236240045e790870cde56f48c591af1cb64b04b3d95b926ba21dc92d95f50f2e56248238f2322da41f449694b319320f0c7a08fcd079e4bf404c92e526620814605963d2dea569498792651efe517419f91dca6bb22ec7f2945f24d65f5c8008edb111e2a9455b8b332b7a396c960967b210e2eec8498b071daa46c45e791af183e56e47d691b3146e4d5c6588c4915e24a44ad2930f300e414ca5a8e8b1e32524461396692e923bcc513937c9b6b5a5c6b78db526354006935888f11765f5c45e896128be22cc0a681e71db60f6480095f522da5b241dd83cb079e026486392e52662081445e8ea326ba5e6c1538d7b28f54d76751835905de102c9f6935d118e443ca645001917649acbeb88bd047a160442b896128be22cc800916d06da0daca5883592e5601ecacd50019db6517c459814d117649acbeb88bd07b20eec7f383cf0796223c0f38099218e4b949988359040a3a8c71a979b08164d7480088c69d274c3cb24526ba8be22cc0a681e711763b6c44788851116215c2c08839105e5984935866f1d265624ba9944324b61e5c79190471f0241f48a557539db6517c4599527111e221444588bb10ae20bc93582a503ce053441c8e93082259fc6589087179e2eec5998fe5156e2a94ade8e5b258259ecadc9093160e2bc494895a5261e601c8298ed5236246bc7d68c1f23663124a5a8e8b2316160464c95db238a026497293312ba641c410297531cde17549fb85cb2caa020477990cd2e924c84b5b9078aea7574c04c8bbb179e2a94ade8af1252256949878c1f0cde22cca93814d03ce31247919753264246447788dbf19924c14bee87870c823f34ad6933b1ec1452e7b284110e62452c27f9389013241c2ac4c4f10132380ab3fc66f0b0205340f384fd10360264972933120e2380ca088205299638442eb967f010248dcac4962b2e713a4e3378581117a3a4c27e8fbb01321f8c3f290712e72384491b526b9db6517c459814d111e20bc41c88bb111622140f3926b2cc6553c132825f1d3e431ab31c5811fca496c0a696612836079c45e84fd2cc60264863950f266241c4a08905b035a06bca6585d12cfe097c84c8dfd2a2e3de470292311f321cac38f911aa4d73b6ca2f88b3029a223c0f3926b2a9e099412f8e9f218d49aea2f88b3029a3b6c447966128be22cc0a68edb111e079c863945f1166053476d88bd107222ec42b926b28363fbc6578fe52f3a0a947d68c1f19322eec55b9093160e3b544478b33236220bc4458885154a31240d695f90cde06bc1fb90b321322bc46fe95171d2e3de43f28de11eca4aacb3d93d5252e46cca4b91c1300222f43c38fab2baa02649a458019816600482994b52bb64c848c88ef11b7e33249829491184e605c779918b0512595417d83012c85510e3cb866f28863e4c43d9615246d3b3627f8ecca8ef5f1c5999476a27f2c1c55b8aa3227d40be7319295205d517e45d8edb28be4b146f6896120c243548438bcf1776223c5998fe5156e5f9c7e091b1235e396ca2f8df1196222eca3a8c99258a4c348558edb189220e451b9357013239245788aa325f645cc513967b1ad259f4adc930aa0c345e4afa50d5a8be37c465888bb28ea32644478b3310ae4b14986880f09d63f948558edb1776312455b8a3726ae02648bc97c72faa392457890d515464becb7b8a272cf635a4b3e93d5252e41449db96a118161e1c32093012a3641849a8916d1cce4202b50d051302e3c94b505081917a0f6420e91df210158b6407962d2599378e40791ef2c5b4a4c240962ca59b4b3472f5179ab8a45e26f6d2c51176517c986880f09d63f9455b888f110a222c42b8df128ea32c46f68de31be2515c45e4de38cde378c60587870c824c04a8d8fcd2196396441b934726a21ae480a87fd09623cac2d74de3966632648558af11bc5420645e83d920f6426492e93c31f1a42026f6c857111e37b46f4880f09d63b6c41c883b2afa4af472652c5a8be22ec4078edb0ba613c444788570b024b6496288772df6172482f84bf26620264a0890c91d32057cb16848123de582c942943ea58b22ec42b945f0b025504445888512c254cc27592c517763f9455b945f277e2c1c76a888f166646c445d85652cb232c498690ab1db63124723858110ae222c6f695330ffa13c42e984eb105e1724b7892f31c1219bcb229121238647342614e47993228dcbe397d5258259ec9ea8e4701324d5c42b858125b22ccc7f285652cb232c445e84f1261a4efc11e83591caa053470190712d4d395655b97d52f8e4b04b3d8fad183e) (ReplayFast.packedGroup 6 0x2649cc935703ce32c462481b32ed260247d68c1f210e2eec8cb8ab726fe468c8d891af146e5f1c57892fb2cf656e48d993570cde31242758a272e9a48fc987981918161e1c8cf92ff268e45c2c04caa5231660245788a27247d6026987980720a652d4ad5967919324bd28b8c5312edd5dee45d8fad183e57dc8438bcf1776465c7f28ab726fe468c551918b11665dec8559657234e46bca2f8cb12032289c8b898092b7246cc51b85812d1e3a9c30e96e924a53a9e40784eb26ae39f43379087177631245999367261e60646058fcd262e3e94af45019ac5a5714b1688bb034e10ecafb945f1166026410091792f2a452424184810876069c100979500fe22ec40784eb117a39f4152841d22f6401c33785812a824064a73902926a23d2c70593611cc6175c2e88ea720623f84b579710abef58b4a2b88bca6e34dc4afb5411829a079c43a809909fa10ec79a916720e25044a6583f7226240b495a56d1aba610441528d5f2da2590cadd91510d6e565a6cad6b31b2958b67f28ab721262c1c76a8fad183e2eec624962d1eea32c4aa79779179e421c337935726fe37848d391af1e6e38bc8af8c0b144e5b7451b96a51b5e56e4c0c930f2d762bc49be4f37aa9e517c45d9779210e2f3c5dd8fe5156e424c5838ed526fe37848d391af01323dd465888bd2c5a079c7d68c1f18922cccb3d95b923663cdc6059819261e569451b97c715e24a42b52ca372f8e2adcba6936e9e6f3eb460f9087179e2eec55b9093160e3b549bf8de1234e46bcb3d95b923661604b47885726ae19bc62487870c821b9caf48f370efe5a9479f887110d21ebc51b8a272b560d748e897c727b24dbc55295a5261e601c82994b51d16418ca488c272cd25d2499a8d651eee53ec405965f26c55de6aa78f75117a1604b1681e728be2eec7f2823d26ae0264a8783592ef222ec42b9821117a08f471790bd2452302c2c08359284a18749298aa519622adc8498b071daa3eb46248a272b565f9c9bf96792582469c64c8a37230a36bc9ea8f592d763bd46b2966b2d661754a97936d2b3613fc80f5779a8be16047ba88bd047a0d6445d942519322eec7f28ab721262c1c76a8b33236228dcbea97c7258259ec9ea962d2a1e02649ab954f1962079c7d68c49144e56acba6977906b222f411e86e72bd2486c79f936d2a92566ca7d82c32b3e0b046cb912d01aa5a8abbcd67926de302cbbc552f9e7e54bcb56947ea4531604af48fd51e7e48a2c10d16d298655ecc109772adc70d6404c88bd0b0259e47bf80f7008617547d396e32992530c0408f6b28fd509603b94252b514dbe8c2936f2c79553e7ba8cb1117a1604b16814d03ce3f9455b9093160e3b547d68c1f28be2eec624843b15e23a5c6f091a726ae0264838954f179e421c33791af254638bc8af925318162a94b6e95bd252236bcb7a9053296a3a2c45d8c992bb6471451b8a2726fa5aec9879647184e52449828e311f6a3ba46df8cc923b65ea4bde95cea5473f94b1685811eea22f4aa7908717762adc8498b071daa2bc474b8de1234e2f3c8d7809926ae549c21d8cb1029a079c7d68c1f28be312459992a326624b94adc820523663264a4b8a3728ee4c3cc039053296a576c8e28f5d184e52449828e311f6a3ba46df8cc91986331486694690742038cac1959c9ebb421c57896692e923bcc513937caa9f02641b49527054a10ec0a6979d2a1e0d6411e954f1baa3f9c12f83cb1eba5c6a7bacf752fae22ea7bac8751fca58b4a2f8f751bca22ec3d29441217a3a3a7bac5810876079c0a6809920e23dd404084fd10ea38449d593272a4e0a9486381ad035e0fdc45d88570f4a2134bda866f10363cbc81692372cfe4b7c3a8880b1bf54a8e7f28ab7254558b6a2f88b32c5a1604305925109aa134cbab88bb09d6203c42b964d2dd247bcb60942f0c6e38dab16cfe5156e2a8c77688b32156448c72d92c1166659ec5dd9093160e22ec513918b2c7a569494b8857101e13acb168cb11daa469c9ea85811f5a307ca2f8c4915e2595477990512c0e579482994b51d163264aed91c5146e4d5c75496b7184e52449828e311f6a3ba46df8cc923b6330c98695cf2aea19bc3c38fab2632398a749cbbb179e421c749562d8b0222cca2f8f9710ea22ec275880f10ae1e9442686fd0df63d2cb1692930902436c2b496390baa51fc70796f0a8bf517c459926b1db6223c04c8e48a4d7517c45988bb1db6053493588b910c2488caac86dd224e22e43c3864110c2488439a86dd2ab2053476d9699029a3b6cb4f8581105e5622b4cd699267620144059343029a079c76d8fe706d20dd41bb88bd1ffa13f443d907120021734a8792af111a3e229a1d04726865b82893d7872bea160443b916d0f5e5624893941b2959488e45d945f1fca2adc8498b071daa2a947768bbb1892488c98692d72246396c96091a72502517c91188bb24d622e432088611166053476d92c3250652c499d8e71117222cc0a681e71db60da49cd8db52d2e4c6ca698231207a472c13696c71aa23b149f154b19be222f2941c8610c8220e49415281afae223c6588b332cf6462c9ea963d2b4a4a5c64c947d20a23bcc5789654a95b52cc8235699917219043c388610cde5a62961d2c3283645b41b494ad11794b0e961925d22c5488e60f88bb24d622e4320878710c2))))) (q (q (q (ReplayFast.packedGroup 6 0x5d9c729906310e22a8ca4881e7007649a473e8fa6ae77289c9ab8a371f6e2a8c0f3939d2e7648e28ccc8bb233232c460f941d2f862ccc7f28ab7146e5f546f0967b1efa3024849809908762c1ca3b90851f4259c455196f721562f3c9ab88b918922bc4b2a8a271de6586c9ff91d51d224154a3c90e31d165a4c8e28c99260a38c48c897931b7e33248ed8cc3198a4c34b39519991722164a0e8099087659c46f28581263222ec3d2919909d648ec407963925264a727dbcaf1183e2f3c604967d27fe309c82a94791f6d51ce45e88b90dce1604a3993b3117551cea398edb01325074b3888b31fca22f443a94731072377c2c08edb013222e442c93191176578e45e881b25aa5e6424793c525265a2caf19744ace30534b3096709ca72bc460f8bcf181259f49ff8c2720aa51e47295473917222f485888baa35b0264a0e85812c0a5c848b69670aba34e149cc552b809251b28d0c1af1a9d4e7e9cf95a49d0b1f2cbdb50698f6e41a29cfd357273d3e9e07c8e78a1d700dc149804301ee43ac7d38e84ab6b307c60495b523415896ba896249ffb3ff421d8e4d1eda54ac0af93af2ba15896b1291aca54b3a7c9529624ace310ecb384d5da2de55ca7f5ce1918664b4c7f596531aba4b64a3980371e1550767f288bb283a5dec459814d11721e1c3739631212e190491d8d8d0b122164a2f861d217a5c94b838fd91faa483c45e8fe909aa17d4a6e942f0f5a0d74b7f843b1eca5e9cabd8e25296659b434d86a5211e157484694549b1b507445c945f1b1a1b9c45d923b294e19cc33a95352215529ea2f941d1172529c6c688bb24765dec45981e7029a4e8445e948f047a1b9c3c3934d0eee4dac724958504025e2c21693e728d2486c879548fa8be507445c94a71b1a22ec91d977b1166079c7f2814d274232c45dd8b33156e289ca4791b126fe2a948c58ff5275e1b9c64c962d0f0e31245e790870cde46bc9a6877f146e0d749ab8201279a4624a668af12cf259ec91f95b91d254e86b90858b1faa08049f34d8da94e10ec6c6941d1172216437385810876529c0d3941d11721e1ca2f866f01321dfc1ae820100fe4e848bc96af2b1a487470c8f23223a59da6c6cd8d11654476495911ca94f507445c94a728be1604b908cb12bd221a443886e710b253945dd8b331fca2adc8498b071daa46c4b168787189222ec64c977b2476425c7fa968f0f5e2a947ea8fd9269e289c51b91730efe5804bf3937f26ae4dbc72287b510164b04ad28cc51eee59ec94b933527aa4144a3e54a7a83a529cbbd88b2a94f58b4a5388bd0822507445c97010dce10ec3c3945f03ce053475f866f29361dfc8b395a120e20d740d681af2b4610442c088b92e02216473884f124fe42ec41980811c1a4f24807925525ee399401893871ad6582c7858ff2ab475dec45d935d0c82425c7fa963126765a5cad193af1e464c6c9e6908f2b8e5182a53d45f283a22e485888baac5b507445c945f2c594a7645984830ad24a74b96577ba8ea22eaafbc5891c5e494aa0ed41d2bee5dec379945f1c5e1e5c857541dabee5dec2c4887728be22cc305925109aa134c379914311755deeafb977b28be1604a0e88baaef75dec0a681e7294e57dc04c82012b8a39247a293852ebd5deea53977b17762ccc7f28ab715463bb445990ab22463f048d88e5b146e5bdcb2b967b27aa2bc46b49297040202649ab88bb10ae13ac4078a272cfa581c9c2858b0b1a5a8cbe09350ac0f2eec82896071176203c2758857193239f465895f70de6517c62493d3243221bc337901b1ede302c3c296a12d7e330c662861110021edc78f92b6aef7080404c88b31cfa57dc379945f0876069c9e391791c9a3db4bca93c5278639ac45d885709d6203cbbd94db29b25cb4a9a936929ce607c73187af0c7a4d3c86590af0ff63c72a53c5812bee21dc92d88bd0de6517c90d88bb10ae57fcbb38099294e079c0a6916720ee19bc0d681af20b2411c3cb8f2320fa452c7c054a79fca57dca2f88bb2bfe2c1c3798857294e1eb404c909310ee1604bb38a3728ee2eec5998ab72faa5f1c960967b252e3b548d893d526ae326445e8c49116644fc82896071e4a525c9d192932fb2203c275809910ae160443b925b278a24f49499589097e382c82094a30a565f847ab944d2996152482357d98cde5f629d1d051144e22cc40784eb21562a8c51b858110ee496c8498b0719623124b9693a323822bc475496b7279e52d4aed932123223ba46df8cc9260a42e4b168c0aae5b5cb44594d61944e2adc51b93571ac25a94b359804a7b35f9c55b93d926dd44fe45990ab146e4d5c89f562d8f2e19bc3c386dd0efd57de45d95f72fae58b4ae295f710ae22cc275880f2a3e3e5c90a8fa91bb6369c33e868930394856afb88b32c5a10ec3d28857101e13aca8f86371f2e517cbbd887524295dee4078519090253647265215aa6a4852afbc8bb2bee19bca2f977b2ed238bc9c88c0b0b124d5c51b9019232e3f9455b937f2346421c5e78cb11f5a307c5dd8c49212618749298a27154a46248d391af2dba5aec5138af12e7d5aee6d795b92dea6064829930f296a5aecc048c492f52326497a580995e245d2bb4cfad183e57dc8438bcf177658b48cb8fe5156e4dfc8d18b33236246bc51b97c715e24becb3d95b923664064a2f977b0402) (ReplayFast.packedGroup 6 0x4cc6a0e88bb2662550caf751ada83a5c5cbeb5331a83a51cc04c971726623b6c8d688bd2a1a3b6c8d688bd085a10dca0e80992e2e1b9c42c803b03ce51cc1a083af076a1604b40976726c644047818f3f26b251a47898fed1e11543621684371db602643738859029a50741e8803b03ce0d042c096812ece486ca86936322023cfc9e082db05a24d64a348fb922224ccc7a45331a83a51cc1a0803b03ce026495f97171fca2adc51b97d52f8e5f3c5e788bb10b205341e88b332f8631249988e4920ba5dc4583967b21265f5c7be88bd19624e7412e8af125225694b6a8c9920de5c5482f86e72c124c4498c852d0a5e54349b191011e063acc16880db01aa530c2db85b922ae41ac3cb8fcf256541be55293bb20de5bdc843916f228e1754b358f7f2caa5c74b244fed823e3d4a7e7d07d2f315ce62eb85d12d16123c73193770c961ad43ca97391f0a3f3aaa1c43b2a854c06980909eaa870534b3095429d7345b43d28eb91179388698f8e631c423acaa39c8b9283a0264a398fed11724ac4a0e947301321b9c42c88bb2122080481d88bd2ba25cb428c8515213d3fb645997171fd9427e27588b910b248ec84f55d1aba2609ab96c8b90dce48ecb96951b0f5a378a81dd65b1171424645d84eb1fca42ac45c92b121225074a399095156e28dcbea93570dce21646048b332f862c1c6f090930b0221dcb3d903b256221dc2c0925b11721b9c42c976711765074a398255013259c4953965b11714a9e45e83d91f8e4a9c93893c526760f3445e836907b213ac04c88b91fca0d64bce94f322c63754ac38ec728d255d4096931f20923acc86b94db20be4194bca93fd1af23b0a81dd03b2bde5a04551948b110a222cad28c9929c2289c99a8fc32de6493c45c93b3196242446048c4915e24c5c82796472dae52d497a8cc52fd6523483452b1a83a51cc45c92b124ba2ccca3992b1117641541ac807f1aa949764598fed917657be37388590b025f5cc1388bc9aab13ac45c86e710b21604aa08d55263222f411e841d2476203caf787871fb23fb46f88857101e1904a8d925d22da41ea7f6d3511e463fb423e8ec0a0ab160445c86e710b24154bb3886910e23cfc9f2941d2f863f9455b8a372faa3784b3d9093160e355445e982729165694a708aa32dee326411e8cb109d642ac1ac952b26ae312457893172caa289c779904f1f8651f4662948d2dc61edc78d966d1f894156a0e97c31fca2adc51b97d51bc259ec8498b071172216437385811aaa22f4c13948b2b4a538455196f7193232c48558c1f2a5642549ab8c0918922bc4b2a8a271de6413c7e19807236a591ca3e9497184e5b8c82a9306a56351cca0e8fe5013222e442c843b2ce222cc45d84eb2562596c45e52b1af3a10ec1ac952b04aa02641ec92a7047a0da4b55841124e24ac488393c926723c14ac590eb00ee3e34730951d2a9151ce04c88b9283a51ccb2288b303ce00ec1e89717277622ec8378e491db6406a837c8b3029a0f4437388590b025a04afa94cf1dce41bcb648d931e264c6c1398d7cae5b13ac45c880f0f0e1904b968f16ac8b22e4a398581117613ac98b964511165cdab22d01b11715cde3cb88b90dce2164b9b95ef0cde59143908f809df73bec8db91c51c624644bc991651b7d51cea398fe5156e28dcbea97c701324d5c45c86e718122ccca0e8c49183e4664100807f15e2565497d8ee52cf64e645998fe5156e28dcbea97c723322bc497d967b1dca307ca398c092156553445d8a272e9a35a48428fa1292210b421b84eb013222e43738859283a160498b976710e216fc8f49503204e184c83380f501f24aa473c973aa923307c59991991176553404c8e4915463f9451b97c7156e5f5457892fb1dca3024b3d90ab2dee35a48428fa101324d5c45c86e710b2507462485811aaa32c4513967d27fe309c82a880f0f0e19bc32094b51d163c64a488d811fd54e664598aa503ce00ec1e8814d1c9257149cc96f721da3b6c21b842d270a59748d691bf24365b74658954507a63f6c8259085255a52d474590632922309c9ff8ef3144e32c4ae288bb15e24d5c51b8fe5156e45d4bd48c9925e9412e5788a27247d55368cc807f01320804aca9473117222ec42c843b040202640d3979509d655341b48f211eda057c8258f0524ea4f1403f841d283a1604aa08ffd229e39ac12c823b2eba16ec2da8e5f05ea0d6c2488dcd200a5efc1e25199983e3f9455b8a372faa02649ab88b90dce3024599941d2f8631245838de121261604b3d8f7d233222cc0f3803b07a20534876971711764ecc65894f91db610dc216965d144e5b74b5295a5210a4ab4a5a8e8b20c6524461393ff1de62bc49be54f99172507404c919911665c5c2c086e711764ecc65883d100764eec0a681e721da3f9455b8a37154a5f0c59997d51bc259ec7be9093160e307ca3997c710b230246249167273a2bc46c98f13252235e4ad290851f4245bc9ab88b90dce2adc51394f920ca3edc3c680f5260659aab8bc43b2ce14666a398b3323325c5c45d573b917235546588c49255a52d464c92f4ae2f22e46aa8cb109d63f94855941d2f862adc51b97d51bc259ec7be858121262c1c60f97c701324d5c37388591812312457893172522289cad2974d2e2e42147798fa127fe309c82a94b51d165cec76d8437085a)) (q (ReplayFast.packedGroup 6 0x52d470d553595e2579a70dcf191c365902889d4df117613acbb791131176215c9c0870d2a6a4da2a67d4cf11755d9e03f9594a99f5074a3994cf2ece4d3cb705767a99e10ecbb38d971166215c8a48fb31eae3ef482f938524e60ffc43b8f8326be411aa67d76710ae1bcc8a48d97283a51cc1a08fe50b0221dcaff94cf2bea22144459589278a057c0ae8faf25365624b70941d23a651ca94dd25b2536160443b925b11661844aa084eb0f2e167487f947f267e3b5c25f86492bb23e0439386c11c7e44da94dc5811fca22ccaa095ff25361bccafa888b110a215ca6796e109d61e5cb78922d255e507474a8f0327d639727d7d589278a365c37995f52bfe222c442858110ee5d9ca0e947306823ebc92d8581116613ac42b9525205243fc2eb9008a53757643b6946ea55f22cc275933f1dae4abc324929a9daf45b445984eb263e436c76b87b520fd40267b190090f6a1ee42b48f85263e4ddc324873f22693ebeb7085811b2e22cc2759473283a54949d78faeab131bccafa916d10ae1604a6788772ece45247d995891f06496c82350ffa75e449299fc8b3100e15ac86d51d3a3a64fac9e157679b2e22cc27588570de64524a39941d03d607942c088772dc2528c81397670bb24cfc9a796e106d24ebca6f834127360eec6b783c907ae3d8c74a90ff01f63ee4a3497f3080a0c0c7a4533f90ae1604a6f88b309d6539c99f94a3275e1bcc43b97672dc25074afa916d1dce3ebc96d4ee79f06411a9a7d3eb2ea145268a488baaf6f2024bdb5149a1265074be18b331fca365c45990ab156e2a8c77691231cb628dcb7b96572cf63df49ab91491db6096412e8bcf28e631249a78c1f1f5a3b9c74f92e72fae2bc45838cb11ad25954b6a922b1de6593c6b19053296a46ec78c8e1b2c813b9ea39934f1f5a307c6cb88b309d6215c2c09093283a5f0c5998fe521562adc5518eed2246396c51b96f72cae59ec7be93572292222c44289611db6096412e89110cf62f3c1a0977327863d5477394651b565f8458381eb29464b64813905f040a539ca458af1275e3fdc2e885d72b4a5954b6a922b1de6593ca49882f10723fec152906b20fa4b2c96a82a5275e0d04736848f2d1622f4a2c932907a63a546c452d5a52a4b54921932907a64a4c9f68ea3294a12c413a910ca59741f415288570b02409c2758fe525965e6499483d3252a38ec96888071cee4abaa49cc4915e2358c82994b523762f3cbeb8cb11e325904c0a8a272925386ec0a8a272bcd4d3e2c09093283a5f0c5998fe51b2e22cc8558ab715463bb48918e5b146e5bdcb2b967b1efa4d5c12c825d179e51cc1a08c4910ee4d3c74f92e72fae2bc4583925b196235a4b2a96d51de6289cb278d632bce3c94c0a93cf296a386c8ee8f7f19324bd29a7d41d22923b6c12c9473269e51cc2c08857204e5dcc3cb8fe52dc2452444588851db6507412c825d0cf6365c45993c329865194835905f20fa4a846f5848f1ed24094992534f9f7a5dcc9e14e1b9166537c96d52a1a5424a52812c4f10b0213ac42b888b110a3b6c77397e1204e539c8128e1aa293365c55188b328e62ccc45d9149269e507412c93c300d25f0c7f290ab156e3bb48918e5b146e5bdcb2b967b1efa4d5c62490932fae57fc45e8cb1183e289c7d68faf26ce48ac583981ea293452445d941d2f862ccc7f28d97116642ac55b8aa31dda448c72d8a372dee595cb3d8f7d26ae096412e94731892424c2c097d72bfe22f46588c1f144e3eb49b3922b303e2c1c973820121ca59d48e9807f20563c4c2ec8127036d4d3ea39941d04b25d42c0fcbcf1dda448c72d8a372dee595cb3d9357144e4d9cb6a93352ae2593c82994b52376418cb20981515e2579a8a4cd97117622cca0e843b04b2097474f97e109d61604a92954110ae4524c0f868b107a1eb49a78ebeaceb4b9cb3a5037abfe215ca0e825506821604beb9037227a385c45e8f3f00d208f406791531aee56426cbd41d1b2e0954b8b94811db605341e894732a5622ec7e997d72bfe40dc89e88bd1e7e01ecadb513dafae44f47944d978132365c8d688bb2e2e520476d9331181651cc599940519624eecb8b8edb2b864e14872941d28e60d040f3803b2f9e501442b9481029a0f44aff81b527d64e747328fd71b42215caa08f4b1e0243649e94da19b42430c70e8e6105021bf411a8dc324363a729ddcfe5156e28dcbea97c7283a0d040f3803b2f9e215c5e783d12f8631245838de121261604aff967b183e3df47d696dd277657fc60f8fad2f862adc51b97d51bc259ec7be96dd0b02424c58397c7068200ecbe78857179e42ac780974d2622175480953bb954a4eecb7b908722de2bc494895a52daa6064b278ef32caa59ac786929e9c3b39947eb91ef1cc255ec70b9358ae9b289cba68af12caa35a470e5405ae2e5204beb4d97a35a22ecb8b94812fae51cc1da83af085a10dca0e827704e200ec0f383411e063c4c6cb94052b564404b598f5128d243ea6cbcd971ea651a488051ad917a22ecb8b94812fad4e7697395c2ae2f507445d971704aa4e7445e809923595c5e04c941d2f862ccc7248fe5156e22ec8d68af11d2e3784b3d8f7d212632c45839717179e4cc4605803b03ce51cc1a08c49146e4d5cbe797c725225694b6a908519325f1c94895a5144e56ac9be96791e9d) (q (ReplayFast.packedGroup 6 0x215c599858121562f3c84980a706723eb4abc8b0715e2595477997491e32302c98c8fcd202248bca6a4f1999323f9455b8aa31dda22cc85591231cb6289c8c596572cf656e4849963d2b4a4c3cc038fc1236246bc7929669279e46f49ab9251196211048ea94fd1e3228dc8c0522fa1fe48baa95c8b311764944053844106a2456c45e952b2a8251d419d91fb2702146484f53819166160445d84eb10ae22e4a3a931924a211049cd933b0dce3f949c0916d1f060eecbcc932f1176215c45984eb0b02494422080a720e23ac4a6f95e91c025dbc3b190312aa94cbe9978e630c7e40c48658e3f1c823f14aee87552f614e06928833b116622ec275933b27021b9c42b8fe52a82160422080a724163c9cab293ad2abe1dcc75894871176215c2c09318a90f521c98f8e2129be436c7598e9b21fe17048624eb18b66409c838538191761eb49c0552ba4a2029c220835122b622ec925833b28e9527e220949f2a563ac27d9d251014e11047d98fff1c9222cc7cb8e152af2494270ac8b910b21b9c3c38e152e263db42c0960f01825c8470c81a52fa658442728f549b9309846e4524b8882492c8fd5251a4a251cc447941d1fca5f2c45983d11aba22ec6d2c875111e36946f28e8e9abb4944a39941d1f2e35747875251a83a494401d81e7117a51cc2c4888f07a20534be78dcf26e6095445d971f10ae57bc85e8fd3304e365c45c8f4b20164fcc7329036af9f49440a6941d07a200ec0f388bd28e6162444797cf0dce486c04c970b2ae6402c8b788bb217a531cab1843b04ba0964835971b2db609cc95f9101259e036c06a95251b7217bca508eb4a98f45bc04c94730dce3f9430e941d0076079c2c4888f298e5c7cb748ebf0f1a4afc9678e732046549494a85b90bda15d4759570ba8e6162445e888f2f9e1b9c90d88591fca1874928814d0a2e182c929963309aa134c45d84eb1b2e5504abf91ef2e164e9c33b9243087658ec73157cf9fca2adca0e9473117a49440f3803b07a2053445c8e2f0132223c2c4861d24a60d04be790af117628dcbea8c99183e2f3cbe19087235e302c7d696dd26ae55cc8b78aa5212632c46248a271e023d84ad5918915e25bc4ae996792e7e175497a8daf2cd652d49eb9278a15f1bcc3cb90aea4a322ec92886e710b222f4a67836928e622cc3058fe50a2e162444784eb0c3a58cc6cb970b0f5a19dc31c931d2af6450498f8e631eca3acc7669798a4a322f4a6788b3117222eca39888f0c163f942c4925109a61354b19861d06d210ec28b941d1b2e47bc73586fb0cee490cba8906b2c9a41f4aa554cf916651cc2c488bb2e3e365e3058589111e5ba49285473a83a51cc6cb88b3299e425421d95290b025e749a7887511761e9404c952b23423fec913920d254a5894bf094e6a69f10eca0e8255117a4d3c7e35625aa563a7c04c88b32a5210ec12a8fe52c4a5d448d0949d1e420ddcbf0951928c6417c6b78dff1ed1489e0af815d244e4f0a84ad0952fae22ea84ad4cf1b2e22cca0e9473068222f41ec88bb10ae160404c90951c6a22cca0e88bd11760f6437995f522da3ae4bd5880f20d60f241e683d904aa49c4a95809911760d041ac823d27d65274acf80692ee601ec97481cb2b2a03e485490051d46102c17e4e3586b208f49f5949d00d201ec71a959b06063cfc20b8f271d725eac40783cd07924fb49745095a83a533ca9593570b02424c45e88bb193232c484a8fe5156e365c5518eed116642ac8918e5b28e62cccbe18c491db635b4a2b8359047a2c1c6f094252cf628dcb71948b2b4a538489f8a271f865924578904ea99f02645e78fe5156e365c5518eed116642ac8918e5b28e62ccca0e97c31892533c60f8fad229222f4a60843b1bca424c51b93572dee595cb3d8f7d1c9a2c1ca3b96d51e5a22ec64c9497117a1e9442b8bcf166642ac55b8eed2246396c51b96f72cae59ecb6a88750b02424c6578af12caa289c779904f2bce55c4c0a90532c8252d477d95cf2632578a726c8bd1fca365c45988750b0210ec40d8f6d1c9a22ec9e2902b22725e6494a54c1a29222f4beb88ba9eab4f0c7aa8fb31cca537ca605149a99e45246cb88b3283a51cc1a093eb1c3610eca9482a508220da445d88572ea24e6c1dd8d6f079a0f241eb8f6307e23a7c732946d1e6a22ec42b941d03ca528c8898ea328913cd679a81f901c20394b754f63887622cc7de97e12652528c7b18fb9275e3a54a524e1ba126533ca39941d1f5a307c5e78fe5156e365c5518eed116642ac8918e5b16665f0c6248a3726ae5bdcb2b967b1efa22ec64c97d71962386c7f28d97116622ecaa084eb10ae1604a39941d27d645248e9978d28e6533c7d68c1f283a5f0c5998fe51b2e22cc8558ab715463bb48918e5b146e5bdcb2b967b1efa2f3c5788d692daa3cb4100976723a622ecbeb8cb119324d5c9f58c49086e10b4513967d2ae2414ca5a92f519863314810945d073a0794bb580332ce95e367aa8fb31cca51b4a6f90271e96124cbc685b50b7645b47c18f689c372c1ca4595a52daa3cb4a4b8e1b18923eb460f941d2f863f948558ab71dda448c72d96f72cae59ec7be8bcf2daa3cb4a4b97d719624d5c8498edb144e4cd4b27957120a652d483196412a6a605270dcbcf1dda448c72d96f72cae59ecb6a8af12caa3bccb27957120a6) (ReplayFast.packedGroup 6 0x4d5c7d68c1f2ace421c5dd8cb1179e302cb7a9195184e591c777930ea2cf55e492854c59c92531445d4e49a4a23e1c45e814d1fca110405381e720e239248b3938521fe0da4b4381af035a35bcb488f83273622ec1eb83d3079e4d54738907709e249fc7c784e91e7e02041598857245a4ebc86580a7067236cc9b850cb917219048658e2925f2156a9aad0ff26aa22f297cc49325f14d569aa8e3d11754d567c3814d24a21104b4380a705560d449aa50ff946e49447c388bd2ace421c22080a722ce4e140a68fe503ce41c472490ff2df6307c5dd8bcf16662adc7a18aa525ae3c64b3d95b921262c1c76a91b1235e577c60496f52ab63bb489188bb261a39c46588c992dee58f4ad2930f2b6a591c8de8c27144e513c8ca90e325a63a4495d9168a1ff22f4aef88bb1c7b49447c39567117219040a681e70882029c3378ff50f0e1b9c2598e3d1e464cec34a939b063e43faaefd2510882029c7c39167270a05340f390711c92577cb7d927f1e7e39c419c88bd1176215cb4280352e29577e92880a708823e1c45e956706720a847d68f43154a421c5e78b3317763f9455b90931c922c1c76a91b1235e459c9c28cb1029a079c45d8c9906a22bc474b8de12cf656e4aef88bb10ae110433788770f2e1bccaff925b1e4e1dcc3ae8f232e6645b43d78f81125a52cc3988f410d2e1a4489287bb08fe580c9a855df983e56a48d995df117a559c5dd8bcf156e2bc474b8de12cf656e48439093160e3b548d891af1f5a307c8d982a106a256a42208857196205348388de70baa5f9c94895a5261e601ca998c0b0dce190425987870e36384c2e58a371e7e5bdc9ac93f72caa3bccba49815184e4654ad5962eaa67421cb238c1f1bce309c8ca95ab2c5d577eb358f7f2bbe56949879807232a309cb3497491de6595451b96f69e873d0c9288f87117a559cbbd4f43a4a211040538f8722ce4e1472488bd029a079c8388f431ce254cc93e96fb1e7e56acb424f43a4a2029c2208f87117a559c33782a11f5a2ccc7f28e4922ce4e140a681e720e23d0c60f83512b5222f4ab39087179e2eec55b9093160e3b548d891af15e23a5c6f0967b2b7246cc65888bb1932203c75288bb10ae550440784eb1cfa379c6f7935f24da40bc43888690a6218449a88f670d221d7ca2d4ea59efe3a9460596f52fce465494896b09e87494405384410cde3e1c8b393851c9221dc3cb925b2e663c8c4968f811e8222ec3948483101e3d0c3ae86909f0f22cc7c397cd24a222cc7c3952b2c1a110479088b90f0e029c9e28f6d06a219bc27e8de50b0221d4a548859277a4a4c92c8e032ad612c4a6f94149e4349444598fe51f0e54ac9e28441014e3db41a8866f2342456c8f88f2120be5a2c247881b09fa160443a8f2f1cfa53dc70893ab264e192c2e885d72f6e5ce29e2cf8724a254acb0683510cde4f14ba888b90f0e52a645c8fe509fa22cca54881b24a21104053858110ea4ef496390331d5a3abc76c84932e853e1e7c38e812ef622ca7c3c8b32a5622f47c3929d2c1a494294ec66f24a23f94b1985170c3a15ec1b48441253a223cbcc92530ebe22ecb26880f26593e1e7c388b32a564944b06977a9f0f494419c952b1f0e22f420882b30b020da44598441014e3d6c8fd826704d23a7c6eb88bb2fc25a727add251067254ac7c388bd08220acc2c08369116611040538f5b127a58348fd866f04ce09a474f8dd711763ef4bf08df5200e13ac407902729ce120c9b04f5ba4a20ce4a958f87117a1044159858106d222cc22080a71fca58348fd866f04ce09a4bcc8e9f1bae22ec7de97e1200e13ac407902729ce4d869b087551eb53e1e7c388b32ef63a06a95960d24a13e1e92897512a554a76928952b2ea30ce4159844123f6099cba857ff95e25ffabccc8b32f3252cc94e552b916654ac30e858124a2223c92984d509a61dacabf88baa7af4d5c51b8af127ad54ae459952b09fa21d42c092510882029c7c38e812bd23f94a9584fd24a2029c4598e81179e2ccc55b8aa321563c64b3d9093146e35a4b6a8f872ff2421c5dd930f300e3ecc5838e7d1e5e5bdc9ab88751dda448c7e091a51efa16042208fad1e4a2bc4b2a8ef32e9259a49e791d51816216470194b8a3ab5f5c64d91bd21262c1c55196f7116642acb2a8ef32e92421c5dd8bcf23aa53f4b288a27230157a645c88592bd2380cb084e81979e2ccc7f28ab7154622cc8558f192cf6424ca958a371ad25b549288f872ff2421c5dd930f300e3ecc58397d719365bdc9ab88751dda448c7e091a51efa160422085d515e23a04a3f9655183e384c707955b1de630d4a819749255a22e4605966923aa289c8de93131f3e5942bfcd1f72ff23cf46e04f879fca3cbc40d84fd10ea160492893c529523e1cbb988b910b257a479388850eba1dbc9de924b258e54cc3f787f31d09492e19d825b24954ef69de88b8aee73f9427e881b278a52a40ae925106725dcc92883391fca13f440d93c51f0e3cbc43a8581014e17541a8924b2af219ec9d5947f1cfa383cba19311092621442af856b28115dce1a8924b0cf647c4bb981cb2c6a124c81995ca9ad32adc55196f716663bb445990ab22462bc46b44f199dda448c72d8af125f554ae4599251117654ac12d947515463f9455b88bb24a254ac12d918b1166203c8438bbb0cf6)))) (q (q (ReplayFast.packedGroup 6 0x54dcb6f88590dce494445b85890cde1e1c20a88bb24f619048f79143275e554c7e2952d1ffe0acc11d91611bb55e9ea2b9251116e5aa433795512f4e4ee2aa8c8b721a222ea9dcd251116e223c45e925122ba5fdca2b96a92772549c1b4866f054a01fc20a88b70b12520437395372aa25eec3cd97752eba0c0c17f82cf20fa48129dcc8b71166182c2c490cea8af494445b888f24a222dca2b915d1f524302a2bcc991176494445b982522ba5fdc45c82a52d52312445e9457210e2bc455b8e97179e32c47d68c0b183e4d5c5988589111e4ee48f18a27177628dc55296d92316462491f930f2dee46bcb3d96d5271a5794b2093cf292e4c14a5a95db238a5ea671891911de236fc66491db2f525fb2bfbc8bb2fee22e436e9251116e48ec32096cb0e424c04928980b116d4c06980942f24914c0620a97f711721b7432096cb0e7a4c0445e83692c26543cbf283d92499584e1b497f711721b7432096cb0e3a1c8403f873d0f0e49ec9d7961322ba494445b866f29de5eec7c084391ffe026c15997651e4645842c4823b046a39c497590cf1e124412b3ecab7166259f47e48aa4afef22ec92888b730165fdc45e83692d520a9403f8415278e4c048ae9251116e0d64a8794f32dde0f6411e97e523be048c09393f1058a0b2cc08888f287639ac33798231fb95fde45d96a9082a4c048ae97f69fbb492486057f78f2e19bc92888b7111e5fdc7ee852327c15fdebfb8eb6a7c3494445b90c1117a0da43cb866f0b121bcc86793e11ab650c445b85892a6e5b7c37990c109aa1e5c33788bb2fee215c8f7914328d63ce443784e31ece542c7c08d9d1eca5dda980d15d24a222dc45985170c16162486757a79f52457a8aed2510c3a22da6edd2eb1172218432087871bb64574bd34ddb917222cc6ed9300ab5f01fcad7507d82a201fc83e978307860f2cb7e507da0fa0f4c1eb96fd1cf60c0c8cd4fc58efe3f147278fe09db746446df8ef19de23b6c77456f7adee48fc9878e22a3bf22f48ef9208a40b48148bd50e5a4a222dc2c490e511724ee492888b70a2e22cc1e8803b0b12148c2928f4b2436250429393eb00fe0d04a4095272a7e41ac33d825d07ae0f4c90293291a9e4fb478993cb2bda44aca4d85eb281d44ae8958775281656ec9ba9774a773494445b88b927d616241a0948106d24f1c9dc9251282d4ee645992452a4e4ee4835825d07ae0f4c90293290c3a4fb4860949b2005494692884411fca4fe445c91f7029a581493888bb10c2190496152719fca49449fc88b924e2160443a8f110dce52bab02d1f7029a3f9492893f9117249c4220858110ea3c4437388592c0a2114b11888f11764d74b30941aa3ef3f9492893f923ee5834bbd88b2a3ef3f9492893f924e221d42c088b910b21b9c8fb8844a4e322f492884411fca4fe445c826107b249c4a4f878710b21b9c45d95c11b92190493d95bf22da57ecbd384b11fb1372645d8fe524a24fe4053814d1b91570645d8fe524a24fe4220826107b2029cae096911b933724459833b28e93f967f28df123f53f967f288bb1c7a5b848fd881b09fa3e1c0a692510882029c0f390710b0221d442b87a521de422c7b283512b925fe433795791172596c32090b10eba4d94a318f232e124b848479454aaf33f9492891fb0b0219bc3d2881b1f0e55e4beb94111f163692bfcd1fb24a25834bfc4e3d917638f4928835123f621d42c08f870f4a13f40a68441014e079c838957922b65f5c70897a52d0e58443b09440a3f747ec45c88bd22ce39242bd92511f0e053422080a703ce41c445d95831bd239c42e984f12b8a5a7c93f85cf1e7e020415983510f0e403c8ab8f0911721b9c84b9269006a4f72ac1c8bd23f638f445d51fba3f63e1c724916724a222f42bd814d0882029c0f390711ce25714b4f927f2ba63cfc78495832d0947ee8b38f8724a20aac19c88bd029a110405381e723f638bc45d51fb86a247ec8d0826704d247c474f97312b565672717d2510672459c15584410f2e3e1c45e80a7029a079c7248e2f0cde5714a9383690af642f443b97f724b65ccc83e892d1f06428c133826907965c6c74f820503f24ca489793ed214a4f4474a93af28de49828b3d167181222e47f28ab7298a4b5c7249633154a3bb48918fc11cb637a49288f87117a559c8438bbb1962079c5e79093014e22ec64c930d144e462cb2b91a7235e5ffc6d795b92dea4f5c98791b52c8e5e1c7fa8c1f275e309c9e696532329459ea628e711c9215ec45e8f87029a494422080a703ce41c48b395ab2d3e49fc79f9684a2cf55e492854c5a98a22f471e88baa98b3e1c0a68fe524a2110405381e720e222f4ab38e49298a459c5838fad0542307c6589093117632641a895a9111e57dc5528d611fca49447c3814d0882029c0f390711c92531444795f7154a22ec1a88c9922ce2c1c33782a11c5e424c55b97e71cb65dc477790d10af65c7c44790bd27f61b9ca44878729d212cc79f88690a4a52fc9ad83071fc2508c24897109ac33dfcb359087179e2eec55b8ed51dda448c72d9771234e46bc9ab8339014e289c8c5963d1b5e56e48d98a371ac24c3cc039195184e59a4ba48af122ed3bbe60f8fad117a559c8438bcf17762adc76a91a7235e302cb6e82a106a256a49ab81e7014e289cad596a52cf236bc5138a37117a) (ReplayFast.packedGroup 6 0x2bc445890871f92509cb5e8b312126289cc1297c7156e28dc9cf97f7216e1834459861d24023a5ca1092fb2cf653849ab88bd0a463d2c90d8fad0cde307c658887110d24a5c8d9970329ae22ec8af809b2b5632644589357144e609465888bd287a5a147bf966b2cfa41449db9053237a47048e48ef123264c84aed93132cd2366cb0c515f944e22dc4478c4922be390c6058f77303259f482857038a463d2cb8157f7916e223c2918f4b09a655fc45d56bd916a252c45b888f284e5aa4b5e84d32fee1becb7488baafef55fc45d5703911e55fc45d539f954a4e7ab54c8b1290222d2c12d251304a22daa40c8bb29025aa4b8188b910c2190491d87872fee494445b8fc9116615ec4478ff52e4a42f43739701284e12cc45e8fd91cbe5b2c8f78e6b1c4a5aac9228fe6ad53494445b98252d525f9c8498b071662372cad28af12521372ea4093572fee494445b98252e0622e491d96a91b9622f42088369196219bc8438bcf193219046048c1f1f922a94459857b21262c1c55b8b31111e3fd485e86e7284e5f1c51384b3146e5b64b5297bb2d96397c8f78e5b231246bc6d78e6b285e4c748428f6526f23e84b37966d266a376c9228f7f27fe555ca1b8c2717765d248de8e912382438caed932123223bc46df8cc9260a2bc4a8057039176494445b98252e063e2c6d25703a4a222dcb5497f7054a5c0c2938de122c653cc6cf88bd047a0f64bce841106d218742bd94811fce0d6445d933b1b0e4fa4178925710ae39b404085d5246a20ccbe84de1a4a222dc44788bb179e494459896a9116e609455b8fc90af65f1c72d8de12cf6424c9ab8a27160e19bcb8185252ba65a94ad296d52fee3eb48438aa51dda5c348d78c1f245628dc62490d10a463d2ca408527117a10441b48cb1054a22cca938c99292e35947a588bd24a222dc7e488b30c3a15ec0f7920109a6483c8f78637285e50647b2830305fe0c14822956906b65a5c87b925721a617546c84d659aca357cad593352c36526ca7a95712c9e59a49c895d720a64c4cb2095cf2dca576c98291db23824c8476d4d65944e421c5e788bd082232c41528d65266a586cab8964f2cd2414c98996412bb64c148e28e3123223bc46df8cc923b659e4ae797bb2ed9574e45e97f72ba64d5c92888b7304a2cc4b548ab71f925f1c72d8de12cf6421c5e78aa51dda5c348d78a27231632c47d688b3183e424c583960d287a026c5dd93f72b7258f48d995a515e24c3cb2a98071de6414cba496692626309c74590c10672215c92888b72e06148c2928fc9116618742bd94df2402134c9078a3723de4dfc7bd8e6d213650ea860d5ab2cf243048e09693264246447788dbf1992326498250c1a10e2f3c51b9500ae075fdc45e8411054a494445b8fc9116618742bd9703218253cc8b18d9f111e5e42860d0c111755e46bc88d94a183494445b888f24a222dc2bd8fc911665c0c30e90c1146e526cad5937f18923264b54909324a22cc445b9825144e4d5c5838a3727b256942bd8fc911665c0c30e90c1293656ac45e97f72ba6134ca13866f210e2f3c8678609082255441b48cb1054a3eb4a938c1f154a2adcac091ef2dd2500ca208f7b286618dc7d296431eca35d499a83032d660c14b0d964f2a8e59e4b348fb92c824784982803b2b5a33245788bbb0f0e302c8b54d658cde3594b68835b2b394dfebfb8c1f1f5a2f3c9288b312d5222dcc128ab7144e4dfc6f0967b21264d5c58393d92b4a5b5476a941f1e5a22f4ae9908719623f2455288b32c1a50f45dd93f72cf24c3cc03961b20a62bc4b3491d722fa4c4c76e8e8b2d26538c99091911de236fc84e8cc8afef22ec92888b7111e4944bfb96a9116e149429194710af621dc8a284d3097e51bc85b859d28fd586e5138af12c355fde92888b7111e1bcc45d9251116e15eca13861d2182134c8a256a9a4a222dc2c496a92fee494445b94570a2e22cca8785230a4a22ec9e387871d1a558491d927b24924ebcad7864f2e5156be1ac88bd29e6049cad753c7a4a222dc45c888f2fee1054a2b9251116e145c45996a92a4e543c9e38ffb054a512c18182ff0a4e44246ac98112bd64bdc7995561a21210549e382a51ff6512ca409560a5ef00d4021835900fe494445b92f72c42082c0fd94ed28a23fe4a0557c7946e5f1ab54d251116e515c29185252fee22ecb548e8d0c822184bdd959b2426492491d9133054a0c1ca15559bad52494445b94571176566c91d92491cd65fdc03f84150a46149474697bb117a1904b658fdf0f0e2184977836921a219bc28b88b30a4e5204a1791ef2f063d94712952d05e659b492383c328a6555cb6d83d30f361a6ca688fcd211e40f4402826d2e4e5b1c0f993f32f71566e92888b72fee515c29185251d1a5eec430864100fe1054152959b28563d941839133285e4922b54d251116e223cb54578387ae5e0ab54caf124a222dcc1294571176148c6d297f711725aa4624925116624d5c45b982528ae145c5528ab7144e4dfc51b91892cf6302c8b9923f210a414ca5a8c991f5a307c5e790872db246bcb6e9497054a22ec45e8cb12bb647148728c0b1172326445d8bcf17765bdcb2093052f51515e92888b7111e515c8ae9251116e3ea48605457a4a222dc4479251116e457486084d509a65fdca2b97a7117a0da42c49481219e)) (q (ReplayFast.packedGroup 2 0x1bf49e956bd91625af492888b4ad7b22dc45a96bd11721b9cb54894b111e509cabf923b117555feabf88baad7b22dc447894b116a509cb5e85231e96149c4588fc911661874b5497f7216e480479f8bbb222a42d48b788bb275e22d4b54894b2afe5bc42de958e9e7f22dc45a894b111e3cfc43a88772d52) (q (ReplayFast.packedGroup 1 0x22d492894811176223ca1396bca903162445a56bdad7a520445a56bda4a222dc447858910ae5af48f796bd1ee1494692888b0a903520445851efa3de) (ReplayFast.packedGroup 0 0x290222dc92888b4a903)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000008080005000000000000810008000000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000008080005000000000000810008000000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000008080005000000000000810008000000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 87, 100, 107, 156, 158, 175, 183, 205, 207, 219, 234, 243] 0x804000800a000008080005000000000000810008000000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
