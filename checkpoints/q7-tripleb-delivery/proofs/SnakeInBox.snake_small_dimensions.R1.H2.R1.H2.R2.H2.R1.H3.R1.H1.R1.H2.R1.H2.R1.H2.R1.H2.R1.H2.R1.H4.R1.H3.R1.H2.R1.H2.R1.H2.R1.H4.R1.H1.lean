import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x20220430841) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xce595242)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61d439833) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1111f7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe6dc638a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d452825) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e27c4788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdc5b1360)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbf57723a)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x132834))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xbe15c27847)) (.fork (leaf 0x14e29451883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3945686d)) (.fork (leaf 0x15623c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd5da4246)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb6565234)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xeddd4254)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a228448889) (leaf 0x148689510))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12789e)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xfc5f13e0)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21e434865) (leaf 0x131832))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd1d9c336)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb255d2b8)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x110a1f)) (.fork (leaf 0x1722644a889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622a452889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdf5b736c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc357f23c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x18620c21803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c868))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf95eb25a)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac6786f)) (.fork (leaf 0x15a2744888d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd95ab248)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239462865)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xba56d236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x17627c4d893) (leaf 0x14a864))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf15db256)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c6789f)) (.fork (leaf 0x108a0f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1a233c668cb)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x10e1f5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe45c124e)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xca58d240)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xff5f725e)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be35c69857)) (.fork (leaf 0xe21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f891) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x122894)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce394718a3)) (.fork (leaf 0xe618c29833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422644b889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe7dc838e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1b435865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2d44e895)) (.fork (leaf 0x15229c52889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdd5b3364)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021e43a839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc157b2f4)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2844e88d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf75e725a)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1c62ac51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15a2444688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x124898)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ea1d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x85)) (.fork (leaf 0x1762744d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12b826)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde1ac2782f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16626c49883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe35bf24e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239c64869)) (.fork (leaf 0x1021f43a83d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xc8589310)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13a2540e815)) (.fork (leaf 0x17e27c4781f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12f8ae)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x107169) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1c22844e821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1922a444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0x123896)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb4561234)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b22e44c889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12a824)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1b43282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d22c454889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224446889) (leaf 0x144858))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe05b9370)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfb5ef25c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xd618c2582b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19a2744680d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xdb5af24a)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21dc39837) (leaf 0x13b846))) (.fork (.fork (leaf 0x109147) (leaf 0xbd5732e4)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x116a2b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe5dc4250)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d632c5586b)) (.fork (leaf 0x2022043f879) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x121812)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14227c4e899) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1005f93f0)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235c69857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844f899) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xcf597242)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728e3)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe75c738c)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43584d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3345688d)) (.fork (leaf 0x10f1a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdcdb2362)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x106a0b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc05792f0)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2744d895) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12d82a)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xda1ac3184b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb215c2a853)) (.fork (leaf 0x15629c51883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd65a5348)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea394718c5)) (.fork (leaf 0xea1cc32855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11b806)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023f460881)) (.fork (leaf 0x1762744d893) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xee5d53a8)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ba354668c5)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12e25449883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe2dbe24e)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x102a03) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc758730c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde13c1780f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda19431845) (leaf 0xfcdf23e2)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21a432829) (leaf 0x105603262))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227448821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd2d9e33a)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb355f2bc)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1722844c889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b43282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d22a452889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdfdb836e)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc3d802fe)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12e8ac)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de39c6786f)) (.fork (leaf 0x19a2b44888d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12581a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10c175) (leaf 0x126645274))) (.fork (.fork (leaf 0x104147) (leaf 0xbc5712e0)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5a034)) (.fork (leaf 0x17627c4d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf25dd256)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1da3ac668cb)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x128820)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xcb58f240)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda19422825) (leaf 0xffdf825e)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844e899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd159b244)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x138840))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb155b2b4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b22644b889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1298a2)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a453889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11318f) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdedb624c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e88c)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf85e925a)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde1ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2a4528a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19a2744688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd85a9248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb956b236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x87)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf05d9256)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de39c678c7)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe3dc024e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x10114b) (leaf 0x120890)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xfedf625e)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61bc3686b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba15426845)) (.fork (leaf 0x10e1a1) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13623445883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd4da2246)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb5563234)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023fc7e881)) (.fork (leaf 0x13e2744d88b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xecdd2254)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b42682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ea3945a8a5)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1a224446889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe0dba372)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d239c72869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f88e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2844f897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfbdf025c)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19e2444788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdbdb035e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc39857) (leaf 0x128649276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11d80a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x79072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf45e1258)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023846e8d1)) (.fork (leaf 0xea1cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x16a2744a815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe65c5388)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2022043c871) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xcd593242)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xf616c1d81b)) (.fork (leaf 0x1822844f89d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1308b0)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xda19416825)) (.fork (leaf 0x1822844f899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xced96242)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c728e3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x112a23)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe75c7250)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e638c69873)) (.fork (leaf 0x19e27c4780f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdcdb224a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbfd782ee)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744d895) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf61b435863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1a233c2884f)) (.fork (leaf 0x15629451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15626c45883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd5da4346)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee5d5254)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21bc2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1a2334648c5)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe25bd24e)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc758723e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x103163) (leaf 0xfcdf225c)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d21a432849) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd259d338)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb2d5e2ba)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22644a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xea5cd252)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722a452889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdfdb824c)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc357f2fc)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12222408809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12e82c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 9 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2744888d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd9dac248)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da39452865)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x125e44274))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xbbd702de)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5702e)) (.fork (leaf 0x1b627c4d893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf1ddc256)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021c437869) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba36c668cb)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe45c1380)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021fc3785f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xcad8e240)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xff5f73ec)) (leaf 0x1e636c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21c434865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844e899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x140850))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd0d9a244)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb0d5a2b2)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722644b889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x129822)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622a453889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11218f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12681c)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e80c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x13a2544681d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf7de825a)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1d61b43582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xee1cc2b853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2744688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd7da8248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21d432855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7)) (.fork (leaf 0x1b62744d88b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12b8a6)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be35c678c7)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3945a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe35bf37c)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c54869)) (.fork (leaf 0x1021f42e83d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x120810)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xfe5f525e)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1b435863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x20230440841)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x11e23445883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd45a1246)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d639c71863)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4d62234)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2744d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0xda1942682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da394568a5)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe0dba24c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11f80e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfb5ef3dc)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2b44680d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdbdb024a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10c147) (leaf 0xbdd742e6)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x72064)) (.fork (leaf 0x17627c4d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61d439833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ba36c6a8d3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe65c5250)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043e879) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x121892)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4e891) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x130830)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c63857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f891) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x122814)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac738e3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x114197) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe7dc8250)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43582d) (leaf 0x134838))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10d18f) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdd5b324a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e43a869) (leaf 0x13c848))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2844e895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12d8aa)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be36c6989b)) (.fork (leaf 0x1d61b435863) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1662ac51883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13a2444688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x124818)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea39471865)) (.fork (leaf 0x1ea1d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb7d68236)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x5)) (.fork (leaf 0x1b62744d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xeedd63aa)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394668c5)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a625449883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe2dbe37a)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23a473869)) (.fork (leaf 0x104a07) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc7d8830e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xea19431825) (leaf 0x12f82e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822844e821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19226444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x123816)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11a804)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b22844c889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xeb5cf252)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43284d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722c454889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe05b924c)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4581300)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x15222414809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfadee25c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61ec35863) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf61cc35863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x114a27)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12589a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21dc39857) (leaf 0x126e46274))) (.fork (.fork (leaf 0x105147) (leaf 0xbcd722e2)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x5b036)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12c828)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0xee1d439833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1be36c678cb)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1288a0)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d638c5586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xcbd9031e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xffdf83ee)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be35c63857)) (.fork (leaf 0xf21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1422744c821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd1d9c244)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x10ea1b)) (.fork (leaf 0x1422644a889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe95cb252)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11518f) (leaf 0x145683504))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x14620c11803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf8dea25a)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61bc35863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1b23542c855)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2b44688b) (leaf 0x142854))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd8daa248)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x4f01e)) (.fork (leaf 0x1b62744d81b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf0dda256)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c6b8c7)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x16a2744a893) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe3dc037e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10614b) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xfedf63ea)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235464859)) (.fork (leaf 0xde1b43584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xea1942a845)) (.fork (leaf 0x1141a1) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da394668ad)) (.fork (leaf 0x15623445883) (leaf 0x141852))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd55a3246)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb5d64234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc78881)) (.fork (leaf 0x17627c4e89b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xed5d3254)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x10613d) (leaf 0x1da3ac568ab)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16228448889) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12781e)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc658523e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xda1341680d)) (.fork (leaf 0x17e2844f88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfbdf03de)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2b452825) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19e27c4888f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdc5b124a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xee1cc2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11d88a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61d439863) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c6b8d3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10d1f7)) (.fork (leaf 0x13e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe6dc6250)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2022043c841) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xcdd94242)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f89d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x101dfc260)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aba810c979203f1cdc465501d935e026c80dc3c9021d40663f3901790ca20ba80ac5b90db1404e1968fa4a023181c30489c8a01f26ec38f88d91175403638f88d90e91402e7d785730fba15aa804c113135d401e65c87391975401664d8fb31939400e5cc863f173540060df89b29fff26ac7ec81649ffb26bc0878e8102293fee7d787db0fe626e47fcc07b00ed3fde45088a31f4d3fd649688d29fe70c641b682ab06cd3fc65838b091e2315f44da4fcf813a26da7e4cb8b1f622e327e5cba917563f664d98163136d3f565cc8a0517353f465e28bc71f9b06644d94fdb976e3ee45dc4fed96ee2dd44ff8b4a9fcf2d7c0838b609fdf3fbc5b88b5f16c23f847f78fe51fae2dc47f38b2116622d0c7f78fd71fc62dc47f38b7316ae2d645a58b3f165e3fb458f4fe1966a27ec59b4fe796c22d7c58b89ef16313fbe7f78fe71fae2ccc7f28b251fc22c547ee8b051fb63f347e88fd51fb23f2c7e48e571caa2a527e4cfc915453f2e7e58ab09fb33f6455d4fd59faa2b227e8cfd115b13f367e68ae89fb73f6c57b4fe79fae3f947f18fdd1fbe2d1c5a48b35166e2cc45908b23162e2c645888aff15e23f9c7e98fcf15a22b4c5668ac11e222afa7f3cae115b62b740858fe69fdf3f5c7f28fe316b62d745a58feb16862cc45918fed961e2c1c4f48b089fd72d2c59a89f7166d3fa67f48abd1f5a2afa7f4cfcf15813f9e2f189ae9faf2c9c7db8b289fcb3f8c7f08b129fc73f8c7f28fd71fa63f3c5718ae515ba2b445698acd15823c3c55f4fe59fbe2bca7f1cfdd16013f867f08fdf1fb62bd27f0cfdd16053f7e5758fb515d93f7657c8faf15f53f6e7e68fd715cd3f367e88fcd15ad3f467ea8fd1158d3f567ec8fd515713f667ec8fdb1caa394c5494fdb9f922a827eccfcb155d3f5e7e68fd315a93f367e88fcd15893f467ea8fd1156d3f567ea8fd71ca639445484fd79f922a7a7eacfcb15593f4e7e68fcf15853f367e88fcd15693f467e88fd31ca2393c5474fd39f922a727e8cfcb15553f3e7e68ab31f9e3f447268e4b15153f467e48a989f9f3f2c5534fcd9f9a3f3c7278e4d15193f3e7e48a9a9f9b2aa47e5c9ab15493f264d38a969f8f002451f800a9f8b002451e800a9f87002451d800a9f83002451c800a9f7f0024518800a9f7b002450d800a9f7700144ec80069f7300144eb80069f6f00144ea80069f6b00144e980069f6700044e880029f6300044e780029f5f00044e680029f5b00044e580029f5726b44d489c49f5326ac4d389c29f4f26a44d689c09f4b269c4d589be9f47002c4d280089f43002c4d180089f3f002c4d080089f3b002c4cf80089f37002c4ce80089f3326640054f97932e002a7cac99500153e4e4c6800a9f23262c0054f8f9312002a7c6c98700153e2e4c2800a9f1321fc0054f8790fa002a7c2c87b00153e0e3a380069f031d140034f7f8e86001a7bec741000d3dee39f80069ef31cf40034f778e76001a7bac71100053dce38780029ee31c340014f6f8e16000a7b6c70900053dae383800a9ed31c140054f678e06002a7b2c70100153d8e37f800a9ec3196c0034f5f8cb2001a7aec657000d3d6e32a80069eb3194c0034f578ca2001a7aac64f000d3d4e32680069ea3192c0034f4f8c92001a7a6c62900053d2e31380029e9318940014f478c46000a7a2c62100053d0e2cc80069e83165c0034f3f8b2a001a79ec593000d3cee2c880069e73163c0034f378b1a001a79ac58b000d3cce2c480069e6315a40014f2f8ace000a796c56500053cae2b180069e5315840034f278abe001a792c55d000d3c8e2ad80069e4315640034f1f8aae001a78ec555000d3c6e2a980069e3315440034f178a46000a78ac52100053c4e28f80029e2314740014f0f8a36000a786c0070a320012785c0070a2e0012784c0070a2a0012783c0070a260012782c0070a220012781c0070a1e0012780c0030a1a000277fc0030a16000277ec0030a12000277dc0030a0e000277cc0030a0a000277bc0030a06000277ac0090a02002a779c00909fe002a778c00909fa002a777c00909f6002a776c00909f2002a775c4f500113ba627980089dcf13c40044ee589de0022771c4eb00113b8627480089dbf13240044edd898e002276dc47300113b6616380049daf0b140024ed585860012769c2c100093b4615f80049d9f0af40024ecd85220002765c28f00013b2614680009d8f0a2c0004ec585120002761c28700013b0614280009d7f0a040044ebd84fe002275dc17b00093ae60bc80049d6f05dc0024eb582ea0012759c17300093ac60b880049d5f05bc0024ead82da0012755c16b00093aa60a380009d4f05140004ea582860002751c14100013a8609f80009d3f04f40004e9d8276000274dc0b300093a6605880049d2f02bc0024e95815a0012749c0ab00093a4605480049d1f029c0024e8d814a0012745c0a300093a2603980049d0f01c40024e8580de0012741c06d00093a0603580049cff01a40024e7d8062000273dc02f000139e601680009cef00ac0004e7580520002739c027000139c60028025000d39be0028023000d39b60028021000d39ae002801f000d39a6002801d000d399e002801b000d399600080170005398e00080150005398600080130005397e000801100053976000800f0005396e000800d0005) (ReplayFast.packedGroup 6 0x44444358f4ca233245c44a9118a26b26cc13a90ff212a21244d886e721b63ce42f085df217e1ccc3978fab226a212486d85e10b3e197c7d38f2f224544d648b8f569e9b00dc4d88f4d122e39cc73b8e8713661d3c89a9130a1cb26cc13590d3040209027a6c0351f6a39d47398e7700763a1c7428039006e44248888f4d21ca26dc13589b2a1cb3f3c8728849136626c486b90d3212644b47ec846b136e080412090db1e72245c87d51338e9a4342890c317137143ee87c90fb2242447c8878faa9e9b026c4db5111936626bc1398112a1db16b43a68832a1ef43dc716502ba1ee38aa881d10313714426884902b21da44444de510791ae23544e450ed93664424815803713623a1c73b8e7321d643b489ac26b136d44be2d085d0a25725dc4b989c8a22b129424c50db8dce167c2e8502ba21221bc01c8849006e26c401d891720563ed47398e7700763a1c01b90db222a0d6c895912f1362245c4d9874f226209ac4db512f937a26c448b8355136644bc89a8fab2252441c13589b6a20f44240868fcf1d0e39dc7398e751cd2399c72e8e5b220e434a815c7570f2544a64d886e7225144d62ba89b4a24b0a9c8925131a12624c444a8902a2573ed401c90db06aa0d6c89589bd007639cc4d988491cee00dc4d8891721f244bc88a91311f5644240868fcf1d0e39a47338fad1cba396c89a90cd04d609d4879910f1eae40ac87280a121f600640b48fff038a11ac4678f4d226544d67da803921b60d541ad912b137a00ec7398e75109239dc01b89b1122e43e4897911522623eac884810d1f9e3a1c7348e671f5a397472d90d3212a44d4883d0d9220d44d67ec90f913621b9c8878f570cbe44cc46787331f4e15bc4da51339ede3e9c2b789b4a26315d44da512f8e3e1c8438e89bb137212941a5512ba25626cc13589b6a25b17142e385f2a25739cc4d98e87006e39dc01a8e750076442408691151f9e00e47348e671cba396c869909308d644ac42489b10dce167c2e88f39122e26c43738fd910923ed487c912122523eaa895c2410402441e883902aa25319947ab512792ee1be44cd51258e5226ea7abc9b10cf63d5c33c51238e9a20ea887d10f136144863978f7d223f233454488cea23b26c4330862d0cf1446e7ae8f590ced44663328900a1e743cc4d851178b3615aa88ad109006e26c401a803b109243348625113894a124a888c4e121e1443e7af8f5b0ced443631c8faaa217212486690c4a21327b44d751079ffe02842388168a20b16b441a5103869a287c1a751019f5642043a587150f2d43fe4d98469212543f670b84af1c3143ee3ce87ab0f2943e63c98a710f2143de7138fc31c5143d64d9826b136d439687289aea1e73d3c7a88676a1e321242d0886f21cd43be42490d0a1db424c49890dea1d7138c424874d21a1437e48b874f21bd43a634c86971f4d436e86d89af006a3c4401b89b10076212486690c4a1cf1d5c41950d58fda4352872c5ed14a217ba863c6651201438e2d385cea1b700dc86d8e851d0e39dc7398e7513da438c4f68037136200d47888e85007639dc7398e751092431c13989b2a1c726c44d9827321c31d3c48b9009212624c442490df137a138486850df912a240a86dd0db1d0a39d473989ed21be402427188490e9a434286fc273136543763a690b6a1b700d4788803713623a1401d8e771ce639d442489ed218e09cc4d950d983d6090286bc849218f431c37390a8a1ab1fac7d350d3839226ca868c5a1219f21ac41950cd8dd626d2865cf3f1eb23eaa864c7c70f922722863c24520121bd4862c5cf14a21732861c403143e10127c1cf831f5543066238215189142fe3dc8a710f6d42f637390a8a17726c433b87951eba420285cc72512ae22da83fd07f137140868419020a16f1f9c4328838a16b1fbc7d350b38eae23fa858cfc3099542be139824aa14f26c43738665214d42b624989bca1571c5c3c950a9909216b42e750a7936214dc48b8678a14b0b3c1648fa4a0f70b6483d50a39f621a4c318862aa14326f4349909f92b6251a84ec151212d426e7d886310cc218aa84cc24b142e091284bc37106da3ea284ac9352127070c4d9509192aa248c4c9508f9f8e24cc4bb899aa11b26f44a989732109422e3589080a1131eec53687bea10f256c4af8348a10b25344de5083913a227c7d350818f961f147d5507d902e41f283fcf7b0ffa41f640d8faaa0f70b4c7d25079823a047c7d45077936e12fc04c8204a0eb25b44ad8496a0e712fc24750718fa61f5c7d3506f891e41b619983311f493dee4dc87f91ef61ff2835c4a90d4941a619383251f49405e3e89016a0cf0c341878fa8a0cb392472c5005a00a329a831d005194941868028ca2a0bf4014650505da00a327a7edcfdb1785416e7ed8bc0a0b33f6c5df50579fb62ef282acfdb17753f2e7e58bb4a0a73f2c5d950519f962ec2827cfcb175d41367e58bac9f933f245cb504b9f922e52824cfc91725411e7e48b90a08b3f245c750439fde2e1a820cfd7166140fe7eb8b2ea07b3f5c596503b9fae2caa81ccfe3161d3f767ee8afea06f3f7457e4fdf9fbe2bc27e9cfdf15dd3fa65708fe91fa62b4a81acfe9159d40ce4d48642a06326b42a2502f93560aca816c9a702a940ae4d5809ea053269c040502793560192812c83114ee20d2811c95b0af6)) (q (ReplayFast.packedGroup 6 0x26ea918c3d71f4948be7e384d909ed48b608a89aea457240453a88faa3e747cc56f4fdd9fba2da287ed0fd1c3948a687e8e1aa44f3f745b54ff19fe22c2a8efd1df163548964db809b04f2479a911cdf7125e37e2910cd0b0622343290fcd59103a356a90ed1fb079a17ac088521b9092456441887591f4d48667fe8fa8a42f1dac16f8830a42b3eec7d45213990247ec63f521198ae30d461e520f9a161f34686520d9f660c648e4520b854a26e28c3d1870a8626ba904c9112381471e84091c71f55481e06a84e1049948160e389b2a40725544a989c8a40326ec15284a507fd47fe2348183088147f633086671f4d47ee13889b6a3f3094c1214fe983ea07cc7d250439e423ca43c84fe78cd219ac7d34feb93760f4c22583fe9faf3eb42924fe58e9e243c3cd4fe3936a1ab452e86a89fdf26d44ac903f8c6a1a92820cea91d963e927e4c7dd0fb23e9a7e5c9af201227b408c4fdb86de0dac4e34fd5906629ec41751f5a3ea3f547ed8fcb20962e9c7e49041207e3fbc7f18fe51fae2e1c5ba8b89166a3fac7f38b3716ee170c5844fe7961e2c8c7f38b37166a2ddc5ba8b171632040c2ed89ae9fcf2cc458f8b2f168a2d5c7f38b6ca07f40fc59f90431fda2d4a820d0431fda41045ab8b6f1fde2e227eacfd117a147d65f28be323ea2f4c7ea8bd4a3eb412c5d1905320b63f7e7e88bcea097412c7ef8fdd16de47d48208b589fbf2e147ee8b6916be2d845c18b7714022dd27eed1f516aa2d4c7f591f7a07a2cea8fad03d207e2d0281ed03d23ea47dc7ee8fdf23e63fa28fbcff1161947d68ef8b1ca3e747cc4d78adb0a862b728f9cadb230e2b728f8cc8d1f7a323a8f7ccc71f7633228f6ccd50ed6335a8f5d1eb135e363c1e68d8ca3d7363443b8d8ea33b37b448c8deea1fb43f470c918f1c2d43f64dd90fd1c32467470b50fda1fa26f281cce391f8a38ea8f4ce411f8e390a820d03f168a41048ef8fe5164140fe81f91e91fe240e28f4d1df163d479e10289b6a3cb26d44ac91e38c7a1a928f0c9b303a2015484951df962e3f3c58c51dd96ea2ddc30a860f1f55476e6828d171a32342c6868cff144633da8ecc7a70f3e234a8ebc539134e01328eac9b906320a6c1a851d38a56173a8e8c759109214b43c951cf936606fc75681c2a39b26e417b82f506a1472e7db8fa8a3930abc16e8292a38f1c743cd51c590a6213c4e451c39f660b448e14f778f821eec7bb853f1f55470e14e8292a383240453c88fca37f15d435751bd8d5626d28ddc63d0d5546e647488d2a36f37442058dd29f0326ec7c08f79117146d62ce852b0a4946ce3f185710ad546c62cd859d1f4d46be4dd88bb14d222f28d6d1a70d6643228d5c7f7137146a635189b4a34f1adc35d9080a34b024c7d451a3988e312435f89b4a34326f44a28a7d1299404e1949012a33f083c4db519d894e463c4dd519b892a26f28ccc9bd12f222544a2519786be3b4c1b251959362063422981aea32722344478fa6a32319ec4d8518f92d626d2799c9af0be23ccc8c6c5fb1f55462e222844f138d46263af87651f4d461e03189b2a30b26ec22683d507fd460e06080c51f4946061ef83dd1f4945fe2238451138d45f64dc87fd14d21ffa799c9af0be23ccc2f6517b8486093450c86d8a2f31fe44dc5177894a0f4c24d5175916e26ea8b9c6110c2627228b8c8db11ae235446c8fab0c1618344e4516f9ba223746e9516d903e20847d5516b913623ea8b4c27302fe4262889c31b2225459e42f8869139145963f885bf105d458e623821d1891458630b86191391457e3428689139142d63f890b4a2bb1d4c7d351598fde45628adce1f098638827b6cf6d22b31d4c41851578b4220ea8aac5a70fe220c287ece171c3243f44ae89b8a2a71d5445088fca2a326cc84a846b229f281c0e250df925a437a8a6c72f223e237c47189c8a297226444b8fa6a23b1d543c951479802305a866c5fd0bfe44aa87cc86b1075442e52385f6a28b045c4d751099cea00d401b803922123a1401d8fb51ce63eb48a289b1136644fc88589b1122e212487c90cd221e43cc8a389b50ade44747d35149900226e28a3c92d1edd45164d890cd1092245c8a285a10ba21d5c2fc87950f26298c7d55145a27e26ca7b6cf6d1ee61e4a8a1cf3f1e761732876c84921d9450620889c6a237446c4d8513f935e09cc08c513d8cbe44ee319862aa27338047e08e02a267212489951379426090a7c1c9af04da046279bcf371f0543ee13590d8a25b1d3441b51319ab20dcc6ad51239ba2374c47488eb1f55446608c89aea26b0c6c24a50e18b4226ba872c9af13d6044a73bcd2d1a813d366cc8fbf1b3540ae711902aa21344247428e731cea26cc7a689bd1cee138486b88490eae434286bc9af04e6044a73bcfb51cea00d401d8039006e44247398e771d0a26cc86b90e51362245c424874f0f2a1f1437391291f563ce42d685d0a1cb39d47398e771d0e43944db5111944e125a87ac3d309213dbe3998f6f119d435e4d8910b21ae09cc4d74f4d9e9a39d47398e771d0e3a1401b9109136243d47a68e851cea39cc88490eb222143d687a90e09e5f443c87988ce9e9b3eb47da8e751ce639dc01a803b1d0e3a1401b9109136644444d88f4d04ea435c4d9827513624254797913522313cbe87289b69e9b39d47398e852212) (ReplayFast.packedGroup 6 0xca9b2cfaf018201ec0f48076a22f1fb42b78faf0d2a160c88b513d9f62224c34b913ca6c721e42a75361926e15329afc98313014d764c88548a6b7263c4b85359931e1b0a9abc98f0c394d5613e815aa6a709f4043535184fa019a9a7c3cf05714d362388418a697131415b50fd898a020a81cc4e7056946762738166a07b1394027504ba09640f28efd04b16ca477c8ce8b7ca0ab412c82a903916cd44e689c90fca6334c6487e531da2724c729a4d31926394d1e6e68ddea68b373c6ee53439b9a37729a0cdaf1b814cfe6d78dbea67b35f47e9533b9aae35b299ccd551ad94cde6ab8d6aa66b35546b553339a5a350a998cd071a354cbe6848d1aa65b342468e532ba08e33ca802cc6b20094ca66369004a64f311462c5325983e30c28fad1f5181d4c8e8fa8c0ca07b2d9482a504ba09640f459e504b96722d42832ce3120c941267179064a0a738c471a505b9c5e38d2990d32117ed3f7e9908bf4a3eb4c848fa8bf8a0af415c5ee5321a6423f7c82d90532092412c5d25321a0ae2f8298fd05717bd41967199064a1ef389487b50fd9c2a43f298ece1321f948a67089228a637383c91451399bd644e298ccde9227147ce6f391f2a3d737948f950359bc640d27e9cd8b1fa540de6c490369e9b361c7a691eb1b253d367a68d9ea62f357498acd47262734cc988cd23261f343c909ccf9200f47b46725047996e411a827ccb5209d41466599050a3df32bc82c51eda0ba47b48f78cad200e32f28f7d1ef199547b68f68cd8a00b31f4802506398f6418a830cc7920c147c663a905ea0bb4c3482e91f118e6484c64151f1a3e23242986cc5d2617312c984cc37260f308c982cc1526072ffc822cbeb209b3f445eb505596f6477a7e8d19d1fa241548268b9d16f241127e8cfd1179146765b1903996722d3281dcacd207547a6565903aa0cb41948f490391c7d47a68f48e46a0cb41948ce90391c7946768f48e44a27344e46ff919d1be944e689c8e08a3e747cc6fe919d1be547ce89c8e06a06b40d46fd919d1be140d689c8e049fa73f4c8f58d969fa73d346d15037a06e47ac6ca50379e9a36827f8cff123d636427f8cf4d1b39411e8238ff1200e33127f8d1ef19a5411e8f68ce0a09f413c82390071985411e8f78cd0a09f47b466f5051a0a2413c8038cc0a09f47bc6675051a3da337282cd05920a2401c65f5051a3de333282cd1ed19b5401680290592426322a82cd1f11931418e83190592426322282cd1f1192d418683090592426321a82cd1f11929417e82f90592426321282cd1f11925415e82b905920922e8482850579fa22f328efd1df20ae413c8238b9ea3bf3f445e5503ba076477c7f890371fa640d48f953018c8226d297fc8930c6a1a4c94352fd90ee0f344d74ec99d9226ec4dc8ec31d960d4484e83fea36b47f48c48fa70a8246d2837c9bd097e41ba97dcfb1032605840a451b98e5e46e297ccfb30eba1ccc38951f9831a47e297bcfc51325482e4ac89bb12be256c9058406a3933ecc8e452f59f5e02dc04a8076a3673ebc8d95113937a0c6c2529113142e1262979d11313794bc67d691b4a2773ec489d51719f5e026403b517391aa235c8b99170a5df3ebc03d831d00ed4bb67d79116a24f3f1c8934ff585623fd2975d1fb0df54ba64de833520e540367dd900ca5cf16fc346900aa5cb0da44f68362a5c7174452585d6a5c320c452b8838a5bf26d43568a4d0d554b764de8497145a124a96dc9bd0932285c24950e5a1ca4512861d0c313754b667db80b4a5af125c4de52d5891e26f2969c49913794b4635489b4a59f1a9c4da52cd8d5a26d2965c67f13614b261a489b8a58f3ecc38952c5917226ea961cfc509d94b063fd89b8a11f21a484752bf9f660a4a95ecfcf135a161295dc7fd13714ae67df8880a56f0ffc4dd52b59f620522959c34713714ac61a589b8a55f0d344dc52ad86a226e2955cfbf07a14aa61a789b8a54f3ee432e52a59f5e01da951cfad00654a860e289b2a53f101c4dd529d87fa26ea94dc40313754a6620089baa52f3f0423a5295838226ca949c1b513614a460d789b0a51f3ed403a528d835626c2945c1b113614a260d989b0a50f3ec43155285841226da941c20b136d4a0610389b69f7b3ef4141527f841a26da93ec8bb137549ee45e89baa4f319dc4d852778cfa26c293ac679136149ce45f89baa4e33f144c9526f929226f2936c94d137949ae7e3899aa4d325144de52678d4a26d2932c8b51375498e4a789bca4c3252c4de525f928e26f292ec111135d496e08789aea4b312444de52578be626ba92acfaf0ad5494e2fb89aea4a317b44d7524f8bea26ba926c5ef135d492e2f889ae9fc33f1c27b51f79376247c8c79174a44f012429d89b0a09341249138b7f1fda2dd45bb8b810c0226bc5b08b65169e47dc59a80d7166d3f7659a85bd166d489e9138fdd16c22d7c7f08fdd16be489c92591f716a22ce481d91df1fe240dc7e991f3206a2b2c4ee8acc9fc32d2c5a78fe123ed492e59a80bf166d4926136824ca48f0d9484b836f06d607740ef89c6a48b26d42bd895b0c7e1a92921c1ad1361490642285ad204948fe16e82e31f4948f606980cf1f4948ee370857b0ba548e64d9819302c2400286dc53721b548de4178a73106948d64d9815f039a434a919c9af04f2016c08750b9a172))) (q (q (ReplayFast.packedGroup 6 0x2e648f48b991736517c80189b4a8bf054c4d851e993764c045cd503ba07614e48f4545ba8b6517c4dc54e99b0621746c054e79c6e4192a72d0572641538e05d827328c553864a189411195537e0c594c6a9bb014c88492a2a9b7065c0cc88fc9d3f073474f54d9876e0e6aa6bc84b074a4b82a16c0bb28595356a3f93dd1f51534e97e886706d1534602d886b135d533e1d2839aa99b1c648ba54cb8196032441854c98b6616dc7d354c7807a4a8aa62c63124e9530e92b8f1b24a15306788857b255152fe2fd8533282a52f652485d0a97717f42ff89c8a9731f3c484879aa96f26e439394b58af645e2a59ca4b229152c6788857b220552be884805125454f064dd89b51e0a3c2431d93c11ec246f2a56c6eb0a6e4312a55c6e90dde432297bc91325ed3de63ca8f790f2552a629c85372546062c4d854a78de21bac122817f13613d669338f5925a1529602092a2a94712dca50c49d0935527e30286031391527613989aea87b4204a1e8faaa93742047d5871f0f3549be442926ea8ab51543cd54998886271aa23c26b288d525e6ed8dc31b8d52565fd81e117f9524e5f49316a923115ca46548f895642c2a46c4ad2585522e69c91df9a9a358a7f6c9b5259e2964968504ba0963fb48ef548980fa4e2aa43cfb5212d514e1299453136952165fd868317f9520e4d8817f28f1520647b925ea8ff26e403e8371220551f65fd81d517f951ee6ac837d1ab551e64d88fa92716010c9ef54779b6e371aa3ac9af28e7026c92d5471a0b64122a37c8a128d945b66ac916d1ab53cee7a18f3b25753cf68a48f3d22f151b638b92c6a8d70b8416d8fa4a8d3079c0f48fa4a8cf22a493354658f7629ac3de546384a605fc12254619ea63d8488f545f99524494655545d9f663e92a2dcca90e4e32aaa2cc25704a2271aa2bcfcf06bd51565228798a8a718f44d854518e66233aa27cf5b237951364d7827324b5512e6a88d66a89309cca23c1970481511602f939aa88709b486c54419db6271aa1fc72d0f8150f638f8796a87718d47d34f23a4ea3c8c93b5439921624544e45437a3fa23f2a1acdbb286737246ec54318e6e24b43e0542fa69247ac87b931b20b640ac824542d84a645a2a15c26d135d50a66148c3ca84f1e545328796a84b245c4d85423a1023eac38f8fe4a7fb14cc3ca93fd1e5229242ea54218ade4952a0fd1751eb649caa0ec2411416091aa0dc5350f2a3cac8c85419921e1c94a0bc7931e4a1e6aa0ac5330bf61752a09c9bb121e220c9fb5411889a47faa07c9b90e4a25a48bc540d8a6e247c3c9540b8b064952a04c45f0881501e42a8537280550162fd90caa80715ec37585cea80348947ec88caa7ff26bc06a826d24b54df64b6937d13714ff67948f250ba14fee9338f3b23794fe62fc85750ba54fde4dd93ab27814fd69ea835ea7e74b5425f89b6a7e3030c0638fa4a7df1b7c9e886d8a7db20fc4269106a7d724d423487b6a7d326ec93d93ab1e423c9c93c5285a50a281c94153e783e207bc9b853e583d64eca9f1c92727c3242448153a5894a4e929efc9b12522280c94953dd93720a8c1b692aca7b714b47eb53d983123e929ebd173275614c497153d59f9e026c92853d3878602f41cd53d18cc6197c7d353cf8a5e3f5a9e6cfb9212d4f2e4dc857312d242429e4c5b90dc217e42ba88490ba54e1e91e9386a78f26ec4b48725258944ee32f913aa12326e43929090a78b15dc2fc85d2a7873eac840872f0f814f064dd927324f61c7c9dfc63b1f553df693d8f7d22e94ef641e8847220d4eee44388891f4d4ee638c92c6a76f26e42bc92d11e864aea9dac71725f14e8644393a0a76703249bf53b1897e130c93453af83ae077484b53ad83ce4bea9d5c8d911b63eaa9d4c95924bd4e9e4db927f13e2467a8a7c9b3229e424a9d2d37d24bd4e8e332891112094e8638d92f8a4630f54918539f897e26da9cec29b257d4e6e01e80c703024a8a9ccc9b1271e425c74fc15125113a867508e9f25a94e5e0f589b6a72b26f425f92d5272707c40f78fa4a7230a7c95f538f839a074484b538d82c24ad2946d28d1412490a9c5c1cd03a23ea29c4c0d5270f0f0c1cd53858cca245c8e0538387b64e06252849aa6ff09ac129817f04994df68c784af13754dee4d8804503a24a2a904c66524114de64de89571116497a9bbc03f03364a8a9bac5b124a94dce1da885713714dc617282e71f494dbe44888931f4d4db639892c69ee31da44174f759eea3dc4465536b9ace35a48988d4d1a5e34e2848c9b9108245e27e2c8471f8a1bb484853699b6a37127f8cda91b0a3fc29b3cd5f1ae13fe669a8d4ea60b34d46a453099a2234928f6d1ed19f54c366738cfaa3df339c68051f1a3e247ba82ecc4d18bd41666268c64a6074c0c61c505f984a30e2988cc25187d41168228c169fa33f445f9531397b22fca98acfd117d94c5e5ec8beca61f4c3c98b8d72a61f4c3c98a8d60a61f4c3c9898d4aa61f4c3c9888d36a61f484c9878d26a427401c9098d12a00f47b48038cfca3db47b482f905920ba32c28f6d1ed19d1417e985905f261a31da985d30726163182983d3072612313a983d303260e30ea981d303260a309a981d04526063062822d04d208a300a826cfd1209a2fba834cfaf1cc241a47fc4fd1a0aa3f445ed50a59cba396c7d6805d214a) (ReplayFast.packedGroup 6 0x591602f92a2ac873c642ea56418a6e1e4ab1fc0db1f4958f67bc8faaac774eac31d92c4aa8f26c42959546ac7318d4943519f936e09ac0b0919eac6f26f4270919aa5db15c4976563592ce49c2b19c3d907b63e92b18d38127060f647d255e7abce26eab17c3c5073558b606c92a4ac5703340688fa4ac5326bc91689e12289589ea74933eac4b02e40c094c6ac47211441a5621935e48b44f19118ac3f220c49693a2ac3b358cb0dd5371aea3d3290bc841242d58665fd915f17f9585e0958601135d435e4d7806121ad4a1694289b6ac2b174c52085d49ebf3d7c7d5561396ee2dd40959511135d58463b0886b105d5806b03902510825802b07c7612bbd583668587cd1a19582e8c9871b258d58266858a231a194d9e9b3945eac0f1f7c18d89b8ac0b271c23181d32125580e3b38fe6ac030c6c4dc515d8eb24572affd16f1b8e36cc6db55fd80c24972afdc061136557e64de925914564b5aad9c9b3032e56caafbc5c10b7e452aa1fc865287d57d6334889911f557ce4358845107557c63a78919120557be4d8929313be4a229bed37d136957b62d78b3720962d845af951101762d2c82a55eb935e09b4916501f925a407aaf4c18703163e92af3c63d122245d2af2c31b13721f7c9205507936214dca8355e381b24dc2a1ad5352869578643589aeaafb16bcabe5019a032294c85b55df9072294c41754b592b652d2aeed4b51371458e8b190c1138d576e3f287e91f4d52662249498abb30c6c25f9176abaf09244fa8240abab4eac46855d3855e0c649c855d18dd65722ae7c0d1254553f63ed94fcab9b14ac7eb55cba5fa21ac7fe55c9909214dc2e855c78fb657164228830ab870334add51419ba2374c8db9140ab83311ca8e8c48ab7f26c41299290aadf420cab755bd83c607944e35301a60218fc4d855bb812e4a92adcc0b701723e92ac3c4131f5223a4ac355b7aa6a36eaadac09b2b4556ce2349000ab631b8c48e9270ab5f4564418875921d156b650e92aeab5715dc7d555a98b8216fc7d355a793720a8cad055a5a4b627cc92e52e58e724b92ad1c36514420d8aad0c9b9255a279c958559f82c2479aac8d591137556764d7959b81360d92accc9bb12ae2214ac85597813626baacac6e10af6173aac5c9b108a6562aac9c68f12b62542ac8d2c514b649caac7c821275656367da837b1f51562e0239242ab13256c93355879f6a3eaaac2c735258d560e2308fdaab0325644a85579912255e2950c9b325422784902557f8b5a55f64248830aaf755a49fd55798ea64ee2abbc917120955d673f8fcaa99b26ec7d3936f299955ce74e92fb136d42f629b90bcaae32214ab7c97912a155b64429562aad726c4980928aaad31b7c3729290aacf026c92e5565a0123a3492d530182a64c044dd555daaba3ff48cb8fa8aac725e486a8950aac3483c68a4f7f8f36505c7bf8faaa81716cca05555f83da26daaaec9af023a0244916540988865022aadc9bd03d641caaacc31701920efca6755578792026c1af518d8bf24632aaac959210e554e15289baaaa3490c7599290aa9f1d34aa6c8491065552e0908123138d55264d8844b137618f44909274aa8f26c431e891124e954fe3b0953ea5df026497750f5937a129487a55458b46174aaa1c18b248555062da86630a824f3a8fbc9bb0e3247da959c9b925662894964553f90d616e4417553d90964bf41c088389fe33ee47d5533da6de4ee2a17c9b912b652da960d12529de4b1aa59c9b929664b0282bd1e917d226cc4d88bd528fa415c5f88c04a447488ca175319a4464c62a74d4e92679517ea2f94e91fe140d691190349e9b53a47a6531fa3d24c7a8f8d45b23e14146a2d9050a60f47a481d930718c9413ea2d904ea657516c9954fdfa3d23f7aa9dd1e920ad3f4681d91e91fa14c868f49320a00f47a4a2d903b200d47b681d91e928b647b2981d1e920764c0a909d03b23d2516c9098d24a62b40ec8f49314a61747a481d930aaa7340ec8f4930718bd41168f4903b208941368f4903b209941568f4903b20a9412e8f4903b20954c969919324a693488c9a45139a44644e298ed223263947ce91191f2a3d7488c8f55341a8be4d0299fd45f267d40dea7490369fa753a46bf8fd2aa6f517c6d55535a8be36b2a99c5a50b523e9aa98c85b24e144963939125137154be2d987f1105d3a1e9218e87251154b60c881951f4954ae06c80db246154a612489fd0495549e4dc8fa72a2e1c5c8bc5525833e06847d255238d1e26dc13594fb13fa0922a90d211184230a2a8fc907121a2722a8ec6bd0d723eaaa8dcfab27561cbc46755199362094c0c69242a8db1ccca3652bba582299495d55178fc21f8c7d3526f92ae49baa8ad295141a434aa89c9b9062e425c88154b5908a52d2a88cb770c022dd2a45c9b91a6244c4a45550f910a4eac93d550d832e542e1358248aa131c8c7d555078dd649d2a82d03b23d22fa48225503908a16ac418550190ca20eaa7fc75929fb210441854fb8d1e26dc0f694f984d6092aa7bd22119fe338c67554e7a1ee4c6c81594e6a9eb24b4465873329e753bca78cfe711f553be3a587511f4d50de48b9436a9db0efc18b835ea3eb11a4237875729cb243c48154eb8dbe26d2991d1e9264653ac5f3900329ca47d2a75cfdf23e9400ea3e8bd2a8bf369444d8da6a3d3)) (q (ReplayFast.packedGroup 6 0x3f7659a8b371fba035c4d74f5f985630f47af5135897e44d2b70c09b2dc15daea9b8d02aed312941e990f5142a4b4abb3c7550eb63e9abb2cfa501320d7abb1c9bb121e49cabb0ca3523355d7e345868d1f4d5d768c191f8a0ab4154825951116c15d6e296875910921e62bacc76727455d5e3b6876f0b9d5d563349286aea7233c53788d0aea304bc18a92aaacbf540cb2f5543936200f4aa14ff186f6207c7f8574f8b564f6aba6d68b109255f441d80d52bc15d2eb658c5118c55d2618c8fa4ae8f3adc7d457459d4a479aba1d61b1b6d5d06a649610ae7f0d7c5128360ae6b5cd4934573da916586ab9dd301248552d6a5a89b8ae73053c95b5061a5923a549565737937215ecb9b56cbad964182a2fd6cb28bd47c6b6591f0a0c75b2c8315329ad964ca2802d6cb2009401eb659006a3db5b2c8f65213ad96484ab9bc9b912b645e2b9aca6124c557ce2d095f2ae67427c4da573193723ea484b82a125515cbe2d0884910753fc67f88fa8ae5b26bc05d812524595caea8e93a6ae530c64b93c2ab257d5c9644a9723925a240ab90d23108961102b8fc36506c64bf439c87c0ae3b461c02f94d10f755c6e7568eab25115c664da857b2c9d5c5e1358240ae2b034c02d92a2a9134ab495782a129115c4e24f84a32d595b6642491552db220c2b88c4a325855c3e26f96eeae1b26bcb85c09b2bd55c2618f87df13715c1eb598f7d1ec23eaab82c3a1062e0e6ab81d0b51f62574ab80d55f0d1e511c4db56ff90aa14dc2e756fd8c6255aab7dc317063e409284fc9bd0fb6427ab7cc9af00c25132b7bc9bd0fce49a2b7ac9b1008e5462b79c59f0dc21b62b78d51d13695bbea8689f5288d49de5fd868717f93d7e6298c2120bd3c8e7918f5f24ed5bb64658a8311995bae420874d10715ba66ea8dd722de36cc9b456c79ba2374c47596c6adcf255cab855afab5e1a5cad452cba596291493b56e5a56e4c0698089b4ab5756ac4dc56e3936e09b49418eaf23cd56aead5907ea96726e440b94b2adc309b48f3512d90ca44b2b6fc19921f558860479620adbb1d5c42092e0adb71a4c34a8fa6adb316ac7fb56d78eae53f2b6ad42b2839405e3b09016ada726f4b4b9268ada34df4252926cad9f026c1e1835ead9b182c3089122ad9731c4b448c6ea6434c845f48bf0ad93348468f831f0fbe26e2b63cdd12b0e374ab62c9b512b2499ab61c5a927b55b064da868f12b615ec98086e124cd402e2d3900aad7f26ec31e87252d7b499454191749e4f3c9c7d556bb85464a72798cf311e963e9ab5cd37d08f249b2b5bc88b13755ad61cd83a9073e271a767cecf1da64aa2b59c9bb258a299c93d56b19366060c80056af8b6216d47d356ad83a6073c4e356ab8ae24952b54c90314be23eab53c9af07863ff2b27c9b512b61bac349964ead4b3fa4b1992b4ad472f5498989b1180a301ca3e8be7262d5a860648253226f44dc12255c59f925712b4fc31b2c0e57144dc569d9f6651a44db569bad1642d4417521f9ac6359490f8d4526095a66b4b92fd1452577ab4bc31f0fb626e2a59c72329654bc677d92f0aa131c64a06563da79a58f2accc9bb12ae4eaca8795990c725422b4ac1d903be425ab49c7e710ce20ba978d1fd25e15a4612189f904914c9e9938c351881411e26f918125a94b6eb1984a525b54c3eabe8240a3d326ec4ac9174a0770c7c18b9236a68321043ed883aa0a31da447e5535936a25649fd53cd8ba23ce42e7500f9cbe399480982af077e0d7aa7cc19729f1463e9fb89bb2756463c52e896924fa403c3948fab279a4ab2ac1c4672b055316a6389b11f5a4a8c7d39227298948664d790130786465c90c53f5897e4fd2a74d4e92a693f4e7e99534a67f3f4c99f5061a0c241427efcfdf18114c869908c0aaa6b54d49a0545baa6a36f27a6cf4d1abe35daa2fd45f28b640ec8f4930ea09f413ca2d904719e95a3e8278cf0aa6f413c6774f4d9e9a54da81bcd7b206d58fe06c963ead1b035c2d189aead17035c2de89aead131bc44da568781ae16ec4d7563b9e0a58eab05ceff2c154cf677f933caba748fc7d292312ba5543ea8789baa76f4edc4da5685877e4bf41e4966f135d5a0e3ed9592acab2154b2a557381b655f2af2c32b2bc9552622995489d473a8cab94e9f9d3e26c2a36c74b28d9529e37094a6a8df1d54a3756818b3e1bdc2fe924aa7cb13849f253f38d1e26f434893f2a6eb1a342b99374a76b1f649da567f8d1e26d29bbc2d926ed445644a89bd1106226c88a89baa0d3396c834567da6fa25bab3dd37d096159e69be84b2ac4b016cb12540b8fd2502aabcc7ef2af1561e20a9586acef0f5418c829f23914aee95d89b8aa2b54544d954df818a537ab3ac1e901b20cb48b85491875e5242b39c68b0c62197c94353a18fb24e82b38cf11134e01fa814cf1120514c4e98f9312acdf21142d08834acdb26bc047922cacd7441c8b986e90ba559a613689b6accf1da43b38fa6accb25e49315145935e45144fc925cabfb26bc13995fcacc7245c7bc56618e4a243c3c9565fa2aa3fdab2ec95b24c1596e347925eacb326f48c09258acaf26f426f9258acab15ecb2856538a661e62b28c72512d2200ab27c63124cd49be4de87d512f249bab26c5311f55592e6bc9036a14326f445190a0ac93226c44a9258ac7758ec4dd5647832a) (q (ReplayFast.packedGroup 6 0x5052929ca4f24a551c66a898071ace34e4a385415afe203544d780c92d1a26ec441890f0e4a50548ba93f70d364fe2bf8c4312fe23cd495e980f301621143ed965f1e6a602c3ed980f257a5a34ae398130ece1da4b6d89b4acbf4284c09965f24bd42863ed955f283a26d485086952cce26dc970942aa8e70f0ca39580ba57a3cd4c07980b0fb66042c09c8f524bd6046aaf889524bd603e4ad89b4b01b1d84af9580bb0165fc44d98431288e26dac05cf350fb6602ab27d64f2369602e79a92bd136a256c44a80d5135e497c8508695231257ca8d9c8950af62154a3691b2b01358542ea92238a72490a95ed7f1257a10d421889b721f626ca95ecf35257a5a3442287db20494af6bf892bd136e10c421a90fb13655fe6bfc8faaa8bf1a4c34a9526a57b03544d78f350fb61d84af951b3adb614b486289b32d12548aa50c4b929415ea6127826104915e268f693089e6b26f4bf88435086226dc79a89b7085e5e243ab97a9137a21548d9814f275a26ca79ad0fb136546ce3ef968d106e21ac198962b135d3e5647088e713914e7e9809288af535ea44db4f8f8b5614b42e757a9885e10c4aad5789af1226f40f589b6ae5b07ac4db57fb8f7a291c3e0578988625e944db54278a7255aaa5cc54127b54386a68805b21c220daaeec71b2bb93e4e127979384c609127c2c7d110ca20da909d1311a5d5ba66e18dc72dd151c66a6964b1ac656dcb0d8dc91b6e37646e3931d1baa43dc8f9947126374c6c81557b1893a12844e34fdd8fa2219cb3757f18b5a5fc44da895b10aa1b8497b96d70af61a3c2178421086610c43ed875710764b7c93392fd1fba520436c822904a63e647b297b52f62484c7c2871d2f263e4c4e4970529713f76bf887db10aa1d5c41d96c1136a1b84347857b12b6108421a8fdd284e5fc4b6089b512b61a3c370857b0eae3f7442a8421086a24b4bc48917112a2412a13d4270db247ec97e88550a725fec2ec85e1135e5cb404d89b6a84f490c48b85371ef2509cbd485d8aac715eca0397fb248552063ed88550eae20ec97e895b0dc24bdcb6b857b0d1e24b447b866b2902558cb4189b31f1e4e7c7ca8469065657cca3691ad136e26bc7f3826b2d9e026c8d987391e6a4af43de8587230e4d84ad2925d20621854bda57a99e525eb27eec855084210d4478866524865e2429c8f79284e17643e597acaac723dc33586692ac55e26921958b2f115b26b648fdd2f52517aa82d7a91fba54128add15b24454c26b649308a60f3f74bd49306a6675b249994e77ad9239da7e8cfdd1fa147b67ee97a923d94c0e7ee97a926054c567ee9314a6173f74bd4930aaa733f74bd49538a08b3f74bd49044a09b3f74826504b9fba412a8a3d7a9228d4c96bd49324a6475ea49918c1f186543de8ad90f6a057456c8155807ad9234a2c02d7a91839600ebd48c1ab0035b2469557ffabe626babfecfe712095fee42a85390b9d503e42a940eafbf1d84bef57f1936e5fc43ef842f0862556abfcc72f2786291c3de510ba216495abfbc8712feb15043db57f1afe226da96fcfe325bd5fce4de849d096e4b4abf8c9bd085e10842198435086212fc4da86e10af65fc4920832b2ed24fcc92c937d1eb2499c980885525764edc7bd8fab1f6a14ccbf789af0786026c8cb836521520df49e98fa901fe03f44d981cd036d5fc63b097dea1171cdc46951ada35a422c8645259937a4b4c50a9258afdf167c8c685d8afdb3decbd657b19ef65ec2bf5c8450b5a20c2852c04121495b96047925ca56b053c95a52dfa5a24b7c9be96e4afd30104b8a57e79dba46a47ad8f4f2ea55f969809266afc7099c093966cafc3057495a57df908a16b4a8057dd8b5a1b62909c6e1108a16b4bd84edd9ea63d844675441a536510495b8edd2535401ebd496c91fba401c98496092425539e8ad931d29cd5f6e48c9290afb3425c4dc57d78c6a47a2beac86b2fa71d8441957d1af523f7498a91472006411282cd0592d955f3e43596eaaf9b4f449e757cb923223f2be4c9bd12b2596abe3d7090fb64aa2be2c90f111623f2be1d07b2e415f061e38fe0af7f0fcc1fb92c8acbb26f43ed965cac13582467b515ba2b626da908cc4324215ef64da87c50f964204bddc5752f735eb4bda5695937a225493653afa75e5a547ed57b7894a26f49be93a515124982bdac5d31486175aa27cf61289d5ece10d89b6a087410c7948a750f315ec634f923b0b9e3c8486557af830a26cabd6d26721964b42bd5c14f27195ea6608955f1825548661a8c412a415e9e4de84a506424962bd2c9bd065612fcbb057a3937a137419090f4af43492c2e48fd6aec326f4bb092d4af3f04c492e57439ac65d0abced5b71b915e6e3ae87631f4d5e664de83d325e726f425f92f2af2f425c9585795937623649394feb93760a947f553d9831e4f62bc9c84510055e4682e91f0af1b26ec152978ca6cb026418e9364a9230954a48578f84da58aca0e578d894a4a7abc5c5ab10921d6441957898096173abc3c2551fb55e169829366ab2326ec46c9590af071cbc3de578186ce27c41b4576f89c65dbabbfcc4704323122bbec0c902fe094ca7d577b84da0354a0e577984da063412980bb09be0932bbbd38b2eeb054494557739f4e576c9635771897e4892bb7c0d5288d5db67ee89af16be54448265055a0aa) (ReplayFast.packedGroup 6 0x26dc4d998a103d61384bbd980d135d628692f92632abe130cc0689af0786026cb7081bd27fd4af646c872f11a546b60be91ac9d4323ecbd791ad13653a9e9f88ea71d424af29dfd3bf235d627e1e1959ab13b09e492d5041937a0cacbd2939503e24102c4dc9bd03d61384bb055a5813609e4ad258999e1a3c1c785951aa0bb47c482e9897988e3124ae0821b04324852c4ac76130fd60d60e79834b127516c6e45031a30e40c2c48c24f04995e9eb1997a6a53b211447d88312a06169c8a5529ba53628d494e4f139e26173aa0ad4150b9d601e39c973ea8833ea40a89440ab0f23acac3587597aa26c44d98be928fa61d2ab0d561300d623e67f987cb11b5ab49ef588ba326240ac44c8410eae20c2c43c3171fb60da2c42c2650495620e6339062b1033014c01587f91fe2a1447d56b79232116cb5b8900aecb404cbb2587d9a2a601ac3dc9bd12b61a5492f587984f24072c3bd68b2dad404680893aab0eb4c5c8a35873a44e011c3c958718b4e5712c37c74f307561b60b09224b0d760fc6e95869a28e30aac33d73f1d8e61968cb835f205f1ce48175863a28e417ac30c3171fe3425c8d2547b9ab2356ca3d8ff0b0bf40d4914902ab0bb33b467f4ff190423fc2c2dcd15300e34e2c2cd00f2c7d3cd64ab8f34b0af1c94bb15855a756233aa73d5b71c1a539a8d2c36906ca0ab48d2585398c65b2ac28c09b2dc54c0e5a589af16be5444981584fac964d0cadb94e79b9237648f594e6b09b26f4b6d909eb09704d44e35849813648cac23c08d2549611615792beaac71b84ab1584391065392985d30b23e16106067809724b5456e6b3933f206e50ce9a195b72866456ac1fc413082a3ea2c1ec5330f2960ee441892d29c9484ead49016a747222c9d1521f9a76353490f92131ac560e64d7809b04f212fcb14955d01e603bcaa858378b7221acc16583584b24a427e1cfc32d5960ce0489628a6ef016c05c9376ad5f5abc7d385411fad3bae44a8eeab063225ca364eeb8cca55da774cee91375552e31786472ea946b60f797aaa34f469c8d64ee992d2504a872c9af013643947e58ee92a9543964d790e51dd65692c17c09b2b493bae775954ab05b21043ab883aa6eb3e9c2c19374a61326ec392890f12d245d28f6d1ed200e4c249108ce2b05722544bc9592a61b4c3498458298e2e56127f6c0c901765a2cb0889ae9e7726d42bc8f3b1fd9609ead289aeacb726f44ad965aac9f1d5c48257f7a3125fdab96d72d0b5a593ac12c9bd06425da28f1c9b512d2478ac11cc472f663122b27d72d2d1a10c421a964f137a26cc87d89b6ac9f5cb42d6964eacd3557cb348240ac9f26d4b96968d086a10c4b279821912a26dca21826d213e557c120564fae5a16844d753b7a76e3eaaa40c76112095cb6422972d1362520437589b4b03f04a41bb92d8a48b5b844db581d8a6217ec9715481a9025cb44d8842f084222544da857b303a557c8f29245256e12043ed895b24bd6076a4089b3303a10c444a972d136224b4c0f89b50af65cb44d894812e32593cc06581f935e42843329576ac9f1f8c3f095171f5a593a76ec7331db960763ed9024b03746d47d355778e9e55da8dacfad23695c069a18e772e014de64d88537122e3d5abf2d29f25364df4bf250a181aa5122839c32b20e5605e35a89c8afe31c948d5575992ea2722b4fc32b2d3d5ffe06a9442a90310c421789b7137a52040f592e90ec2211441889b32ede5ffaa40c9b7137a10bc21881eb25d25204b9689b10dce199449689b50af625a431e954724ce5d7c4469758a90326ec3b097a52fd55cb6b9694810fb62114bf889bb086a10c44db98172d1a16b4c0c90a126f1605eb9694810fb621148125701a66a589aa40c42f086226dca4087df2ab5520621884352e5a26f4a4089b7303221149209701302d60662d685a1302f510c4d75481885e10c44db94810fbe556aa40c9b7137a10bc218948101a207ac25f96e120de05844d95481ae5a2114b4689af2e031d84c09c86b106d505679085d2ae5b5cb43ed97f1282a26dcc099701086210d44dd980d135e510c9bc570188625054b9689b52e0226ca96fc1bd24b5604e2d69813085e10844da857b0dc24b7c4da972d2fe226ec445892d2902602ac09d72d0d1e26d2b96c9bd06565cb2c0ac57b207f25a481f572d885e10c4aad89b6a6db1c6c9b65811a3e6539aa07c57b281d5056bf889bb282a6044b96969706564de2b96d811065626f2c08d8112e5a26cac08c0d5135d50aebd98fa8ae5b26dc21897f1282a5cb4217843328566044b4489b50dd21bbcc0a80db08d207aca3492bf0e7226ec44591a11376222c4b4892d12ee25cc86497fb11f223bc3b298132a2e18d497f88c7235d6056a8689b6b0230324bf889bb136a25a42bd968d2f6a17ec2fc9412a857108421a80c92e5a5fc44dd89b50af65054b4682290dc25b149809562ae5b26f4b96942aa57b039c95e542b885e10c44de92d5097e26dab2fcd5906f6356ac05c90f0e9e2412b73c7d52dcd603e439926aafbf1f44bef52bd81c6490aa38ccf719da476c67f98012ac234f4a38516d9f6e4e2aac6cd591ab651ecac6916c9e6b1c948bc550f93763c14784863b2a1d5e564dd87232f295056a0a87db01aa60344d754b3a96656aaa0ad55f085e10c4a0a937d2bf150564da857b108a))))) (q (q (q (ReplayFast.packedGroup 6 0x612c5bb591d986a4c1ac8dc6e11fc5646639c87372d9d645e84097f8b22b1ce44038368b2270f0cacd51499e7a3dfc8a450f98b7243e2c88d081278614fc84450379ac640dac87d63f21f5643697e959ab2174634bda5909923623549395907a43e40dac82c6dd0ba558be05e962eb2070634b505901a5fa4d02c7fd68f1a0563f66b29036ab5f2104ad752f583e24bd2c7dc25b2e2156ee83695baa8674cfca1958f98aee206c401559b897e566ac7bcfa7277663d631a9174b0271684c0958f3a6fa255cafc55e1ad1658acaf08836a09326dcc36c4bf03de61b2845c9792115416e82d9048b1e355ac9335463a0aa57b4a318b4aa86740dca195249ac564922c77c52d1f4d63b642a852d2b2963ae165962eb02b26d434586e1302963a68259316b1cf340cc72cd1730094cf604a92a4aa1705fca8555afadce56bc3a98735267947be67191eeb1c70c6c7ed8364add72194b7558e19aa6359ac6fc3c326656376ad498d2a667026cb14504fa47a48ca8f7d1ef241e61f281acdd5206956ae7848f032b554a9e31d92a6a91326e41d89488b0e33bdcc38554b91321a2caa554b98ea21674a5c5329a652413a802d005209d4cae994932aa0a7401499550f7a1ee414a82dd0f720b56006c009332b1b7600469f5805b00234f27efcfdf30094c869909804a0c731a48315803980e600ac6cc4c3136d5a96b529442af4f5e9c4de545f94c2517a79dcf3b13715d363a6974cae3f568cb8f55739f5a42d4ab952dba5b626f2823d04713793cd679a89b8b08361044d758d78fb66032b34c68f2cd13bae4968eeaa6db1f4c9b65819ad166062bb8d771136d5de60f59778aed35da44de5135a26a26f2978cef725e158ee784963aac173becb0552c19dfe3c04960533d9df64cf2a91d55f2a4563563b582eaa3e31dac1744f31ad120972821c89b07c146b61ed91aca81f503c4dc574f8eb25d3a790cf2120855ca614b9728aa831d44aa04ea39d4a3a8aa37c7e128dd5a06b4089aea04f461c8135033a60240ca816d3012059487e90f948a9e2f3c5c79850a583164292c57d8af23e162ce8a598b2a5374a6c4dd58d390825402c68cfe72ece23fac5ec63531793e567ca8dd2b19f2154aca852d2ebd4afe15492beb19b41e480457e985ae5fa2c65c9b7135e0f0c04d98cb24664e4a81fd03f1369632e4d783c325bf26dc4d7827901364b7cbb85539aa7247c2c64c9b7097e4a0abf4c1812fd1631e207840d1f5161aec358dd0b18b23846e9584fac4e359cc2756e5935e585cb7258c38ec223ea93fd1e71d1e49fac60cc5120b15f8ebf189aeb17f30d47af56cba1d25b9a983d3072d9562f64dd890f0e4a45d2c5dc79914ea1e42c5cc86528615fde39b97f6b16f169c2d58fa6b16b3c547d35817894a57e2b07c8652c1d3cce433982ca4a726bc8c692531e65468e6238c492346605aa19cdc3137636c48b79432b1675d9cc148fa6b15b215448998aca28f451c98858b184da07aca0e58af984254e2c56c6ef2c69455e3ab886722ad46ce27091b2b15747ac81a58a9910626ea8d9c1eb2ef53a86408880f2dd9477e8ef9036b0733c448b8588bb11661fac18d28913b64a2aa71d68927bd415e82b9802ad475a8cc01588b921e19a4335976731154ede4da8f7b28be3d649db5353a6a612d2c50c9130dde54c2c1bd18d2362175294ecb7702622dd2815c7572453222ca725035a27240d487b922920a640ac8325593876e271ac38cefd30e1429606890a4ab7b56f47d45821936a6084ac9929d065626dc25f9837135e628405e83c329c624b4c108757136a60c419584bf135e5b3c05e830330f226cac18d8313072226c44a911524b24df475089af01360d944968821236609e44d94ea1a57615e48d98279136560e619587572bea12fc4d796cf013602f41e19843137626c491595f129e65ebc4d98faf307248cc9e996331d8a3a847d25593937a2254b2d51b3935e026cc1791872ca960dec1b9820acab0d7caae87391f7242043de57ab82fa5eaaa71d29d29c6225427089bca9c74a744da982109c2596ac10d821253a62844d98895137a13844d894e3301a26bac10c9b1136a4a74c509821136e094c064913702fe26cac10c4e1304226f4bbe89b2b0972dd4099984ab143628449696550b521b5c2d292f6acab4a74b2a889b112a26f419584e12ab626dab2ac9b53142215491d86e10af6173c2999655253a26c4496965b065646cc27089af07861d5c4818785136e07ac25f809b2f4a564c1b252f7a29648aaac9c95b2e6e28bc40151b3936a596c42a923b0dc215ec2e78533236626dc0f589b52caa1b8442a97a512b6564c97b90cd12121d5c481582189c2497c4ad89bca367138491589bd2f5e256c92f955f2365628694e98a1113622544de84e10656556c4db58a1936226cc0bf89b5253a60344d780d504e66284c10941d137a07ac4db58a189c262844de58a7a9765ed2c3cd879135d5a960f5978f02c25a92b2ac9bb1dd23d04b2a58a580f656ea8e5cdd11ba6448c20a841323955b869ef9293260245d2b52c0cd01a258ac0a796a4a53b1d5c49689b7253a60c4c448f171e6221043ab88392d164b844d7809b25fa09b492d89b50b4e452c4d9984d276206f40f596e0b14756944d7582fb05e26baaa2d41d2d125512a15cc4718920864a1558a192b6) (ReplayFast.packedGroup 6 0x26f43ed925eac5f0e94b1756f9935e0f1406a96f8ae873c4403d92baab1b5634ba151c78efa17427add17524e63d6c8e356538f96594ac19c9af023a60caa9ccc352a713e567ca8dd0b33721c42c08814b13b26bc04a989cb06360c44d8599981e203d492157159f4a4dc4b8a59979f9e4972986cce326194f2e4dc87dd279566561b18739125a233a9dcc7332771613e4de90b524bd52565fd8bfd13665254c2759939f9e179492d4ebb9d763ac49405991936e057c912598f9d563acc95054a1b1b226dcbf9c09b232d4a66b84831725c13b664de87e72331659618b9386a2af21243f39156adef26f44bc96f6af631ef43bb92f8add75a5c1b695a09d73425cad056b5a3fa2412a62d55f2e2e26dac66c36525fa1edab49d693135d65ae1f4938f2515435e0e88059229d6636b1f94692e2d5dd64d89097271e5dd2a46c459291965ee3a78919089a5c92cc4c26d28d250727abd7672c163e9aa04c9b52812226ccba83d332f150264da94091eae0b3416f876b10826624418997b331a1c5c3d29454a81326f43ed9944b2f365e44dd59899eae0b7417187df0fb626dc26f9394b31b16e4cc685b9135e0184b4395a9289a3ec4cc4598d879226bacc4c097247d3d5e7ab89bd136a1f6cca254a390aa14dc2e6517ba1d24ec2b7fc5712dfd3d5e7ab917b136a1a2ca518f57136a26dc347955f33121374bd254a3908a16b4a01852b2ebe1d9cae2517ba2f665844db517b9eae45ec3ef832b136a1a2c346884122ba4b828bdcf5733120f4c4da84df27e562ce83898b29eaf66247ab917b135e02ec33294a3331a26d436f940922f626bc030891721ae45ec1e489aea1af513486b810932d663327abc6e70b5a065c332884507a611a426f94110882246422587571ead65ae7e792e710820184234960106ba0c2c186996b0e2e56a4a628fb120d9528ecc6819b032641b2cc6d17b135e02eca04917b135e0184cc69989294611a4b5a8197289a435c75c812102460424b7598cd055a0c2c76b831306d212f4bd84eb9935e01841e98469289a435c090812302123ae483c9965055a0c2c76b8ed906d24a7c25b84bd293163364d7806108d26332b75c7d12dd53ae675c92991d663aac0e556b5a2f60f244d759658fa25baa75cceb91d62072aa04d17b135e01841e280bd21ae065ca268109065666241e984dd08d250244d78121017a0f14cb296b51dd65fca8bdc4df22f54e5e44f9286a2f745ec2dc998907a64e5c4db9985311145ee2dc998907a611a426e8665065626d436f819701924e5c36c9409136e45ec8fd94a104a265941df96b4b31b199426f89b50c7a66241e989112822541acb7d1fb32dd662e4928904b313587c4dd592b865264aacbfc9bb1222220ccbf59879cee4cd2cc2c7db25d1660e0af8fa8b2d701841e4996ab303521493b8faab2ff26ec31c88db235d65f613c9238b2f71dac42088389eaf5bfc29b95c90aee3d5c8c88f279ef23c9acbcc9692d7d595e2bd91e2a21b26ec9d5927b2f2a4432791cf2324f565d64de868f213d5afe4dd891f2d7d65c6aaf925eaf831304be054a3a94626f43ed89b5328b26f4347895b32a55b964d796e5328949369278a55249942e64dd891f0c66224c85c5973832e138c220584f83b63ea299dcceb23b63414c02932d1aa2600499d984ea947528ccb989b532e226dccb082df0b720f4c420876b25c253f43ef99332ab565ce4da89bb12d2247cb5f54a389be528acbbc86b2f363f52a51c9b5224a528c44d83d3137625a431e891122e9528e4da94a308d265dc4da912532e616e4cba83ef31125b5c9cb87df2cad528ecb89961136d65de4da912532ee226c1e989bb12d218f44889174b2ef26d4332997708d226d436f832b27e616e4cba83bf224a65cc2219971272e03240cb917b04a2087ca5199652d6965decb89961136d65d60cb8440b2e726ec48889690c7a5af2cb8c57b21794dd68389374b2bb066ccae596f9fb24002cb6d49320066202cb0c9af00c209e4cb053d7a7ae45cc2bb9614b2d70c2c3a687cd0f3565a64dd863911b649f2a06d15d2819587e3b0961eb2cf12f44e3501191aa235c8085965897a5f02928d18700c24942cb1c96931ed47fe22991fea9274c4ca499802b19b26bc8e798ccac4326bc08e9620b2c326bc1e4982eb18b63146e8595f935e018425f98790136403c91e595d83263e92cadc3bf073565663a797fd921e220cbfe59578b725f52caac89d28d9654e9308a8924bd65464b486350af61b84352566d935e0474b36594f935e02f44d7827901360f0caae58cb935e48f4c65594d9fce4bdac63cb7716ea04c4c63594b9232116cc548902b293226c47d58c7ac26631cc2558e7aa6e639aca3c7d90fba3f9c8b558ed8b5263b2ca2c1311f51650e3ec87dd32833f9cc4a593fa7564b12832c85520c964f60228ce2b27714cc2e859399cd2399c7359478b26f345cc0052298e9e48a2c9ac78f1205518e825946304e62d7a789ca7b1e263f22c99c4df0fb626f2c98c23701b6411ac97c8ad119d64b6b4482530af63e3ac95c2db308941967c78fc8a61b33dc907930cae6f2154b9b50f7a1ee4192beec6e12fb964a62dc8f32b24f12fc836849a9f0b2114c0c8f84b24b26bc1de959ab2474df44ad9258b1f363e49d559138656644ac90ce9f28f1647e01e95beb097)) (q (ReplayFast.packedGroup 6 0x130c4b983692112697c1b293a7244a1f143e487cb01265d1c4d7972b1d9e1bdc7889a4f0dc63f8ad2fd1d7136226d44ac868f34ba3ec44d982df34be56a43b58397071e0e2cd3189b9032605847fd92fb113610b41ef8e83339248e49369097230e130c9ea83649ec726cc44289590d1e3ec497d97ab2602052cb5988d511b2235c7b18829216a3fec9de86f90a821bdc8449a4f0f961b8ccdd53bd935e692404d90972b360d94c6c926c9ec726cc44297ab12b24bec98096b311b61a3cac08f6313660584bb897c89ec725dc46089af10d6644487c8ffb27f63d8c9de4ffb92b23ec4d2f95a92602052c0a788852d6623647fd888512b21a3c39c88c52f0256048429097216a4fd42a09a489ff724b498089590d1e1f043e586e13375475e13589b2b2b324b4cac503da07a475a8bdd0b522f5698e3ed884121f226bc04d8279136a05843479a6323cd697e3999578b4bb0b9c17282df13660e2c1c1838f072e1dac9b88faf01324a947889a5d135e58a4c4e82791d22461cd2f92ef1ff626e44da868f12b65d0cd3198d30b8220acab7976524320d9439c8fb910426992c69c9b3135e09e49a098d333d620844969654b4bf02649528f1134ba21242d69a5f136602649528f11217a16b44249629313a3a048c389af1f5e59fc4da86e11f1e42a429c9a5710ca21a44149a5934ce26c40c18fef13761134bba99eb113e4ec2d33cfa70e6624b43de5a57af6a186442494151f1e26c40c1883b0fce42d47f789bb089a5dd41b387390f7e42fc3e287c91266695ad2fc9b90fb6697c4da5a65a1021efad31d8d9097e5972d30c4c109765ab2d2fc9b91e221b844ad98ed282a4edad2ecfaf10d616e49a089b925de59fc4da88492e5e67cc37087ef2f6a3e3c7d385ff0bfa697437c85df21121f143e492032f5969764da86692de5696e84b9780b4b31f2c3e487c50f8e026c4da868f34ae3c442ba857b210226e47dc909706ca566c95798d926fa4982d2bc9b52f6a5ee430b9202b4ab4ee49d087e51372694e19e8364b4a31ccc8bd9918b49f43248b39088b49b42d4b975a4ba7f2504ad24c9af01365a9aa19cd5130fa50cad23c88b2f916916a0a97eca51b4a344d85a43937622144ac93f6b44f689c4dc54339b6250caba2cea92e8969064da975f33f6499ad1fc9b50c7a5b6c37596c4a86735149b5948b28655d1e9028e832e8d567e4db826b2b3d4436488910cb2a7654c4de52718de649c2d1ec2952e4d64c606c9930b02337547059810b207138cc815a3ba4625042894c9b1122e14dc8945a398d3a1a6cbda5a21936247f448b9a20b16b3d24c5a5a3787460e74b565a359d263a2c9405a338efa42043bd93ccb463449496456bbb07e5aec7d45a2f935e46347d58581249d68b6347895924d968ae4d886e70a6e49d2d14d38b1365689e14d92c8b44b3e9cbb391b10a5a3de48c685d0b44726cc13991e0abc7578c06c80db2c7e48c49c85a218c62541aa11d0810e9e60f4a115a1f94861e5ad0ec75b1fce5b0ad0dc26d28d20902bfbc92d2fed68664d9819708d209accc159298fa264a2d0bc269024e3ef2cc1d14f240a0164cc15a15925a220cb545a01912a6802741d2051d064002d09c5b910d63f52afbc92d2bee630acdbd9b711fd4a565049294b4231b842e885d30a6615d49d55a0f86e24abad06cfd9200143f64dd863d12b23df2798cf3121fa097accec9573339682e4da868f136a18f436f9534a5eb01ec97a5a098c7a256493d589b937a0cacc4d5a078ed6604ad02c7e92c1d680e4dc831905364aa2d00c92d33ff1d84b5459fd9cca397c83684bf06bd67ee9be895924b167e697185d70ba23c4442e92c8b3ef4bf41e18832aa4f26d44dc895b280e15ecb8c85ab0b4e549a769c9af01aa0f0c19589b704da5b3cc89809b1ffa3b4ccfad6e31f51561638c9584b3e72124a5f59f18e721cdc1b159ef935e048c1de922ca72f197c9cb59edb33e614acf5d2fd10ca0d92c86d90d136d67a66b2961ab3cf057c9028eb7274d67964db809b250953ae78894eb24cd56063479580b3c73c449644e7f9d0a39fc92e4eb39d563acca8a5589ab1226d2ce3d9c71369678643089c8add71f6c4dc82a32dd556e64d795b91f4a016c7e559df8eae55fa757c9b31f524e2c75792a0b3bb017c8a754d386da0ab4a6959dba30e1edacecc5c10b7e6742cebc63d23d16756a9f86690cd642d2ce9d71b212d67468418fa7216a4be2ce7c7db248166c674999b0b347060ccd159c9839a6722ce6d1d123d218d485a54b593721f6ca5a59cb81fa03fc94859c982be4812b9cd7391375671e34786df23c96296adc9625314a3e92ce2d3010c7a4a22ce1c95933831f9cab859bf9366060c23490d6aabb26bc4db809b04f26644aae58ab9b8636e46e396e91bb662aacdec74d268166ee9fd944f1f5565f64d9846900c265f2cdcc4bf2aad52361d9948ca16742cccdbca8711f966d6b4482530b9d3a5674a8e8b06c93a6674c8e8d06c966cea969644ab5b26e4ad692b0b36326e474d95ad335165b698f89b317d22fc4cb6554d8eae5532cd7ce6d1cce024484b8364b35b15ec42285d2b35721943b087370f6d66a674d8e932561669e7d394c9279d66961b88091023a4b62cd1c44d1d3d66868c496aeb0af615c4dd599fa0aa4c7c5f89881317d60d6c1a89b0b33b) (q (ReplayFast.packedGroup 6 0x1f6c3a694529e7b255c79e895120d24a944bb89731e2226d47f78f350db64712c80c8c5118242fab8ad7151f5a46041ef83dd27e212342459171136d5c567d691810fb60f4c4dd89571e2201ec8485453a8a60f7c1ee93f107a626ec246848b09be5c544d891f932024dcc1d28f351e224a9479ec099136d5c56cbc89b4a8a70f7c1ee93f107a626ec3928957091a122c44d84df0fb6514c1d3937307a626ec3929715074a4dcc1e989bb0e4a255c79e959907a626ec9b983a50e4a255c79e83df07ba226c4d8922713655c564878792a8a764048fc95251362090c48b945322e964061cd99010b720f0c4d755999376247c29a9598a44f4f647d293f1298e461c91383a726e626ec3929715288a26bc4358f5b0efa4222c80d4fd32020e6a8bbc4df22ed68861e197049fbf3f7c5fd93212a762f545e98a1117f9667ec6c897cb2a31a2cca84f5ba82e3d6ace6d9cd13755aeeb5d89bab307660c4d959a7a2ba669ab72c6012dc956be3ed95aeb1ef63dc4dd5307a08a4c1acd0cfe733414116822999eb367397ccd95715b2ba5c52cf6d04533d9506ea0d89b0b25b2104c964f338fa23cca780cf0134415fde77b97f6b43b3bdcd0e5a09b41226ea9cac7e72d2e1f6ccd789b8a94325e4a5053978d2e4e5a86bd0d713656726ce489b2a773221c9dc5585910e56128ffc2cd23fd652e229994ab1f70eccc7d5909b21226eab9bd737137156ae78595aaad6f114cb5b58298fa660a2c15c7d5305544464de911125a9621e4de926d1502497a97ac32725e9669603e99a4a91b096ca4659a3b34626c2cc9d1fb3325493692689aea88b0b84a2259558fc26552c50c95531415ea60f597a8ab27564cc435665acca26f2a12c66b136a3f9cbaf856f20d55cce7358e67292969768fd91e6b4a70264d2992a49d873b0cd2e89b307160e541c783970ed65ccc4d7809b04f2496c8c38061284a4e54c1d89af125a2254b9295f511f619ac85a917b34a25ec2c1dd83b136669747619733072e0e2ca12945724323b2cd2e94252e6626bc4d98397071609e404d925b00c2461cc24838f0ed624b4c8c972533561ef43bf835f232e4d2c8f85219935e4ccc13c809b24b60184d0089b12f56461cc248e97125a66accc89218b07760ec4dd534ba05e4d2c1775457935e026c9425395aef668044d854259d8669741ca876b2f4a60ec4dd57339d8669741ca876b2e663b0c4d98395072e1dac44a94250ed6697444a886b125a23ecafa866b216a5cbaa12d71729b605fca125733af4a60ec4dd56cf936a522e2dc93c933e6504aa31c86d1256449ac82c5fd32094f8649293e09cfb03ec92158098ba65a24c044ec3b4ba26cc1c58395072e1dac7618fad1cfa0b8416b8ce33092483c67b955f1bc226cc4969463125a57d443581eb137a42d4b975463a1f626f44da8895340240ac47d909f1b66370ca314ec3872a0e3ca348ecb2ab626ccd2e94691d8a0b6c49682d119c633dc761955f07160e0c1ca838f072e1dac815948b112a5aa4af889b12d9e370c4d9892d2d5240ac6d9920f2abe3784b998fb32abe4e54334866b1fce16e478890b522f64954a059456ae675b7cb999462ad9f26bcd31809b04f2496c8c399ab2d9e67f4c6c91a12d723b22a45da5d125a1dac44a88faa3b7226caaf937d08fa613ac24d849135d518e4dc91311a622fa44d989b128fa3f7c9918bd52a762fc4c408c2f264e5ebc62d96df28c65a8489b90531c163b64c3a89b52d124cc46a298bf2a4221242d08e77266a418cc2993f933e654dc675912323b633fcc02987d1aa2522c8ad5395936a3eccaaf93951f66557c04d88952082120449699fd259223ec3f3866931b94106cba89b9210e497c93687e709865b3a9cac9af0b7221accde89b92592421c240889527294cce99989aea72b497c3f88fe7125a23ead2ec9b3072a0e5c17282e729d60b7c17382e513660e2c1ca838f072e1dacd2e89bd272a410425f93e7113610e4212842d230226ec8cd8099254a4df4d2a8f112a82399c7349a63136a509c97789b921222104b5f87250fa226c48d5836503a2010cac791d6aa8326f425f919b136a02649528f111f5e26ec25f95411e224df44dd89b310825afc3928345136246ac84888051d2a465cc328fa927160aec0af92a1229e4d44813554193724bbc42486e11f1e3e9cbaf9540a9d751a4a2351d7aad65acaa13cfb5137642f49e488490dc226c49d590c503a2509cb5955418c6a41aad31c9af04f26922d2ec2e705ca51a4d2e580b925a602ad2ec9b307060e3c1cb876b34ba3ec4d31954123ae26d434799c2aa8326ec1eb92fb2f5626d4980814d13621a3c13595413492544ca758f11217955064359541349953aea8994d526fa53aa8ebda5d1f6226cc16f82d50ed6698c4dc8395136a1a3c4ac91d734161b7c31e891f237a4f044d99a5d05be26d434791d704d6256431e876b072e0e3c1c582e734c626e4a75891f032605847308383110a3d8c21683df24623a0cce497c922ea425cd2f53c1a782209485a852f21754f0644286df0d1e256431e91bd1366247cd0581610ed65f24aec977127825c1c4d790810a7e21ac8445a5fa24a5f1a8ebc9b512b21a3c3b58397071e0e2c4d982df34ba698c4dc819302c20e0c4d891d7110a3d8c21683df1d06672491c97c924da425c8c3882912ee) (ReplayFast.packedGroup 6 0x5a1caa6957d10da2184b4b87f10fde3f9c4db96f3112a1bdc89592032da249b4793c4bf09353a067408f27122e26c2793c9b5112a3c9cd2b89b9046e5a1c4d991052bda58fc14f868f2da66112af6d7ab136d4416347954d1092178488296f2ada70cc4b694f27b4ae26e4793829f06326112793da57137208dc4d98f272cde57b4cb6823f282237845f48e810bf617e489185ff0bfa34c411e8229230658ac5a58b5f1fbe30bca8897d11856484499193271ade636448c8dc312f225dc4b98d45136e30d4a1c951f22623d7c5ea8e9f1b66418c99489b529261a3cb4793812d2e0c6cca9890924054e069c096c11c16074499d993d25215b068788ff0acdf5954b1f4f27af5626da740c9b31d023c9cd2b89b9046e5954b1f97ab136d595614f992aa40f26e418b93dc9d033c9c11f96871d0144163358669216a441497085dd2842580a740c8490eae45648aa8fe713665044cdb4f27936226dc373866534ae26e411e82372d0e429c9808f270d1e26d2793c6d9136617849c6954d2c7e0a7cc9551018e663cbc8805191a1065ec2a05c56f281543a642489b10a6e1b7cae490bd279a15bc7b68849136214dc36f90e927a218dc318919122ba3c9a867c74d219d695e11e8237045e5a1c1149a571d0226bc90398892d0e08fcd2b8237047a08bc1148e81135e481cb6b87df2caa5d828fcc44b2e5a110293ac53724e93a06740823d2d0e08a48fc966f136a5b04cbd9562acdf08fc4db966f046e5e92973cf1925c559be4db8e81047e211411b9687330a59bc97087690ece4b9c11b823f330a59bc42296870bc248ec4da52e7936a1b84cd6975f0db217749739602a3f33a048fc5493aa0a308482f9055292662fc4da9059260e608cae08fbb2929699e9c689b6a3f326c48fc89b4acc314b4b305a5985325c9ab32c9bd112a5992d2bc9bd34ae26bc06a99ceb4af26f43ed88450ec243e2b3fc6f720293a0606480bb135e684e3b09a12acab12fc4db57e1829a5f827a9cf4f1ea569964dc84a529a9683e4dc807d341d5d967d4938b008656faab7ca670f293d4e7a991bcaf8b1d5cbe258d384ae0932cc7d98f23c2425abb8c9b702c25dc2aa9c9b926fa2564aa992b2ae87449415289bb2756221496250a3a106428ad2fd82334bd4fd6b5882031fe14ef68ae8832a7ab26cc9c79a4c9ff70a74c2255a9831e0b64a525a4fb1b225e4bb050bb81920374a0354a3a80e1bac2bd8a5129455f264de88852f91697eae089b71f6a5dfc7d44f639dee45749e753c1a8125bbac14c8973051409e3ab9026a5af26f4c6c92d703d626dad26c9b3240a279486950278cca66da9a8d86523fa3a5c3b499b6b0cb225c3b389029d2f47f48a589009d1b3a3474b9280a0a31fbc3f890b523fa414274ac7e72f61475e3b387693099563e3328fcd2e2e26ca8d5cfcd0cca26cc135824aa587095c96157739f4e1cc4bb953e791164f9ab5fc92d25793c8e4d889bb0c7a24447be91fd1e45509e435874d2e5d51c64dc83a52a255c0667b8d03265a5c04a385467914a519a734d5db2b09550618d925eb4ab26d47f191a712ca2474a9853e792b2621ac6ec07901124a92820c0551f95456eb569288b3af247cceb522f879648ba764ca670f3142762308467138d4a5e3e590889da33b4494b59f5b1b25284cd799f4a56b3e9491892b4a73f26ec4dc8319053e4e7c84e95a0a3e326bcadc8fa523e241e29cfc9bb053e4612943d28721464e7a8d0cb772dca2dd28f8c9b3030209e402d9234a6970c8426e99fa9efb26ec31e89111ef93b2e2948fd78a7a3f5a90cc89528af24b447d54f19df63bdc44a892d29e1675eceb89baaf6325e4b328a6124d169467ec95b2a2f7586c8988d62a79f198c9e7583bad161b541254f5b93625ebc9ef938f13655116ae190469d3326bc25f809b04f2465c92e8e991f51489eb668f94ab33585c96c51c5b02a3f22834d8d92dd93cf62d688692a9d43a64d893d124e947e62cf9406a17322847fb85413439514ea0489b0b48b26e42d688450dc215ecd22923aa24f24cc893571590d666f2a68c4d730e5655e2b797b4a24f21d48935a1fb43e1e6ac19c7390e6e5e029d2c4bf276242d44de587387823f82848c9b92122557c4da868f2f3226da848c8f91372424418f83172afd424633289b313625ebc22695af1372424484b88f711e223e4335866930e619944d989b12f5e1134ad789b9212223dc47c866b0cd24e9485a89bd094a03fca6a53a59372425c9d294d52b4e535c072953d306561cea6394d52b4e568442583a5076251e4892879330e64a349809957136a6694bd986e10b964b32cabd957135d659e25b9966a98f4df4252984eb06760cc7d450918cca26c4bd789b304a664e2ad7c9b102a20734c185909937a545cb2d52558ada15fc92a57d99cda399cb4b87db2fb2568abaec59f0aee21542fc85370dce1762cbcc3d332f20f7c24683dd09be5d74c84987707a626ec4ab87db136e123424595af25de42448b855afab5e64243ed884107be0f747d293d90e9a531c41c94d1136565e64d89979136942467889090ab5f642442083d313761f6cad7848d090a122c3b594fd25c220e4b4592fd2aba26cac84c3d313761c9444d895732120f7c24683dd0916137c9f887db2e2a514c3b593711f5e4ee47d390b9136247e48748f3ca8a7)))) (q (q (ReplayFast.packedGroup 6 0x49be4db80c901aa52cc783903d137252844dd968725ce49bc11f823720e552ce4dc94a11376422c3e88845296625a44da553f8dc254fa896c849225949d693a89b0abf757ecd2853079e3e1f027afcf0b1e0e504a96bc9b10a6e49e2845d03d294226ec11f88db11061cdc496908b119e234c7a792d726fa5acac3ac9b50d1e46f295fc297257d3d9ecbe962aa30b075434189b09cd33e9c8ae8e68a393461c7ec95b2a9734e2c4d857cb9136109cbe552e7935e17ec78286cf0d8e4b9c929598f8d9248aaa05cfe71d0140f64da903d1136502c3698e80ae7349cc52e927caf4320cc53f8830a07b502c34789bd0d1a1a2c36986cf2d0e0f7c1ee963f2c5626bc433903d2cce20bcaed85412f414ade31e8680a07b599c41953bd90924ef2b7bc757121e66daa05d40b2dee19a43358e86adef5bdc4d7889b294226ec9f380d1019a46047404e87abb6583ac6acc2132395bdea05968710ce5532a05c89b01aa26bc433940b2dee6354334866b2c06576cb9758d581b2036c8c0889b1d014a7e8c3924ab01f25ec37c892b301d5f3691a8fa8ae9b5d344dd5a0db41a58e2ba6c5f90bf652ec4b09412a7cf4f9c4de574fa3124862740c92d31855286a5080db1d020364b1989bd2e9e19ac33490b52e9961861df9860aeb72154c5090cd24755ae6c6c96b8ae9f528406d8e8101b258cc4de923134515d1eba393a6a94352844d780d11d020334b1989bd2e9e19a433590b520315d3ea5089af01a23a040669633137a48c4d14c76124315286b4388492fa957064da89b90fb6256cd2250e99362116c87459858ec26612bbfd77f242a5702874d0e9136139ee4dc90972b596616cea9218a1d33a7c9c79097008a4f7a740ce81072e43a2855c85521554b1e8418fa70e664b1c3bb97faa583227439992c0a1d33a043b5957d047e5c2487493f3136943a64da884921d23a0411b823f330a26e4c0b87f10fde39eca5050e9ad0e08dc11f8e81330a26e4c0b90cf135e02ec874876b10661fbc3f89a29224a0a9414f962b2e9e3ec486190b5029e5d6cbe689b0b45368a4b438237047e3a04cc289b9302e433c4d780bb21d25d3c94f57cd8f465f32a9fc5752f6939ee3b58fe708664862a50d687046e08fc74094a1330a26e4c0b90cf135e02ec8748e7b047a08a4775953f054a0a7c1f698d51d0e490c81e82ecaa7f08dc11f953f330a26e4c0b96871d02433c4d780bb21d208f477589b10ed61fbc3f89959345220cc97e9709045e4adcb9c962b1d8a26dccc79780ad4715d47d5574f846e08fccc289b9302e1fbc3f89958a7a326c49e89507923e18f4a8350e9b2f643a2d14c6e1330a26e49be84a5136e68a4c6c9694af3f26bc02a979eb45354fcb4390cf135e026c05d8e810ed620cc97e8237047e66144dc98172e1208f4117919733d65cfc762962b1f625f8485a90970a5a26cc02a85d12dca4972cc2ce810ed608fc11b9687108220c4cc289b6a9433a043b59687294268a4a508e810ed608fc11b9687302e21248aa91591fcd68a64dc884110621f643ee8fe6a72b506c7d554a1a9423a0473d876b047e08dc9ca89af019a55fcd14876b2afe605c90c97030f6a5d3ad14c9b9330a26da9cac86b29433a043b59687109220cac0bd8171379409e48b9026aa7f3a043b588492d0e406453f8832a1d30bc448c90e91369695e85a957e9d035a1c74089af01aa5534d2b89b92a7e12944de89b50d1e406453f969725fa4df411e8237045e08a4b4a89b731b2528404d939533ea39fc77589b134524f7a80cc7572af954fe74089af01aa54fc4de80bb2e9a1fbc3f88fe72d2e5a1caa6885f10923cf4d2b89b90ec240648988d451c162d84825931f26424c8c6b78b4b1a6208fc11e8237125a3bacb249959243226c45ea96a3120a36cc2268441185e2424489932729720a7c8e491851b8626d461093010dc21a3cbee9521211a27247b28f691ece2fa4c3a8c49259a2ddc2e88bfd186a3d7c2ba8533260e4c2c83191232d1e4ca4b8054b99362113406680d1047a08dc114962b256a053c94481bb136554fed2b89b9047e08dc79389b69d03695c4dc823f046e3a044de84a52bf13a06740953f29721d3c8999a57137208dcb4383172172488c3648665136626c4cd0963f27221ce449691272ff61f143e489b5112a62842b797b52976463486688e51fe9488e44a8e812a7e52e485c913334ae26e418b874f047a08dcb4392233316699c4d95223ac7e4e4439c892d120a5fec3be877b136a1b842b785ceb31766844d954b98cd652e285cc9b3226608dc85c86651fce26c47d9963f2f5626da85cce812a7e44ccd2b89b9047a08dcb4390b92c7e699cbd589b6a17342e489983170e9e3ecc9c88fa70e7224b4bfd8905136a1b84aa59a32acdf4df42529886b3435eac4db553f9d025a1c06497d52a7e67543b096970fe21fbc44a892d120a1d84d2b89b90f161deccd097fb1f621ce49c891829d033a044da53afa75e660a793c4a506363c9ab79c44b08d21102740ce8134ae26e411f82372d0e6284b799a572cde26cc11b823d34ce5eac4db56f390921d5c8ac91552de63f9c44a998ab4cf429c9809a669d031b847409a57137208fc11b8919122e24244898a7524465bcab37d66f1371488e06489b134ae26e411e968704525954424963f0ba2053c91156f38d1e) (ReplayFast.packedGroup 6 0x26cca5089bb047a08dc114822f2d0e3c0cd05857527f626c4bdc9301136e038c8c1938d25195ac64de831b2d6157e69be89592bf1505e9c8823f0eae08dca5098f310921b844dd968723a25af4a0b86352bf61a3cd218f5f0aea42d4a6597b8abf74e4411b823f2bf563ce4dd89b9281e63cc39287d923a263da9c8d391136539d6bf58e74a7234e444de9763135e21acb734f0786da26e273ac4bf1ce93a964db80931d1e4a0abb1c9b7207a67f4bb14e7586363fc27fad7eb13653b361578ecd2f014e469c894a1137624b4217902aa5134a244d85391adce4e44066886b135d679e4d999e7136d4e469c88ec70e723fd473a9391055a528411e8237045e3a9444d8f07137539d644d94a1137608f4114822f2c7e3e9473a8e792af21d5c424900122aa55cc7ec8fe7227a5d54be5973ab3174f349d54ff58d1e26d2922d8d924893c1e7839746a7234e44c6c889b090a52844dd9a2d13694e4681e8237272226dc92295571d4a3b34b155391adce21ac4d7532f8f5a5c92bebd7d7137556064429580ae230954267845d2e214cb6996932f2c12340acd0c31b2c0e503acfec3c901360abccfe5317a0aa4c5a911c9b900fa0dfc1d692a8b39716b4432954eb07b4204c1e949a9d7356844dc89b11d724e3cce592229d7339c47358eb9137155be4dd871f11b25ce2b29d6530f9614ccab7522393624184964938b01f64a428b9d173342142e65f89880ae0307ac4db5739ae7226ea985c9b91fb65682c28d851136d41ce26e9072a7a73b0c9e95a5192b22214973525383d6542ab21c9790faa2542b34c18d01aa59a44da512fa31a44ba845c89b110a556ab5ed6bd13755b2e8998b60a90324b4a4050f98e9a43e2937cfc521915c2e4d783c32e153cb64de84dd272641cab31c5372cc55d5e3ab89b1122e506acc7cc35315d63464dd863b1ec21adc358951f24f53d16b5681ca9e9f310462a4e9bad1a406453f954cac7b1d5cbd0588f99ee483cc475355a6aa12d2a0dc8490a6e4de4a0d963c9d1f3a3c74d8364b1ef26ec9e598f6a53f3bdc4da86e12ebe15bc31d9266abf7543c4db516587760dacbc058598c76546ad2dc31734b55b9eb7380d52d0e553a8cac9b103a201148ca574f9fce5d3ab73c9af2dce1ccc53694a130b226ec3a694270fe25ff2c98c845249715ec2ec5859ad0e553cc2c924b137a64c425f89b6ad63556c4db5859937a5a1c195831b13725c244228834a49752844dd892d0eae610ac8dc9b50d1e646aa19cd311a8a338c9078ceb1a2e33fcc029432a74f3adcb8d93a6ad9f4634a9f507781265f62ba8c3bd2ea1588e3ed9622adcf5a1cb7389af01aa55328f3cfd5108a1da47e48834a74726dc25f9244adcf5b9c9d191e7125a52844dd89bd202208f411b822f085e400473c90772301479e8f394a113763f6449696ecac6f024c4db51e7a74608dc4de91e706566364b1b937d01925284b675943925a650cc0651e7ad0e55327c3c92d0ec2240a808c7573085431e48890c6a7471d849d14fa39f46180c8085a459e0e4e2a9d1d3a3348a2304c6c94a11376236446d96e7047a08bcb438f872d0e479c06a954ca3cf52844dd88d911b6226c11b822f2d0e26bc8c691e71d4a492c81e96870da219a4c2c524b921e24128f3d1e724963f3c8c392572b665ac27c3c7b70f82461c78f93ab1f0e03544d7918d22ca3a94ba290011f9e10bcb589256a2cb03544d7889b294226ecb43963f1f665ff4c05857f0da2495ac2cc66b24ae5a6c7e79858ad631b44c3f53a3a94226ecb739a45125a5bb47ec8761274626c446c88db045e5a1cb5887612dce24b4117968701aa20bc8b287ef1fce3e1cafd916aad6326bc8c6889b121e610c482842f2d621b4494f5a5d8eae5ff2d22da45125a447ad22d6e7294226ec11e8237045e5a1cd22892d34ba553406a8f4f12b226d27a7c9af1376243c7ec889b24f649cc7a78f450e3e1c648c6924b230e400421798d12456240ccc786d12eae3cb492b5a5dad0e0324aa6564f921e593a925d24b249e3f3cd2e5a45adce52844dd889b31b21214d1689b4a38b26e44da91c534895d8e11b97712c555b9eb7396872a9959fe36d967eaa1f26f4aad8a2b22215b9ea5089bb047e08dc48789b729665b9c4da950f294203544d780c92d0e26d47af918d2ec62124a5f89b4aec754fcbb156e7846e08fca5994a1137625644da57639376220c9d58fab0e3e5d8a9cec2af27394b9ec6c84bf24d95fae0af81cd34993c1e4db809323ce26d4c6c84bf34593e1e3b091652d0e20bc3f78fe7294226ec4198237136a1d8449687c11f0e1a3c4458761125a2414483890d0f821edc78f8f0711166364d1684bf136d3c1e78389590d1e236446b88ad33761b1436d908f2a3d3c1e88f88d31fb244ac92286db2cfe26ba9c6c161271a069490254b3a0e626f280bda430bf254fa94bc53f252d4a2602281d125213ade75a8eb7251140f611b823f207a405c4db94b3137a12fc88854b3846e08fca50903d296626ec44189792b0226d2a59c9b70fce4ba2bd8d7b11379405e4dc88450fa2405ca598f07137252844dd96872fd6032406a92e72dce49babf5c9b9136e15c4a5089bb207a08fc11b8fdd2fd626bc3b387692cce0344b658fb120dd405ea5989b92d0e405c783908b2d0e032406a9415135e1b142fd964324a5)) (q (ReplayFast.packedGroup 6 0x3fae980863d137612947f552759362247c93a5041935e047c820552d93723f248be4ed7855a0c2c76b9780b507096494958a9b152557cd418329065a54b41c89a80b50b61ac0949140b5070cac18b89b9137a2254197965b136962a619589bd112a0c5c4dc909f136943d644a90f53151415682a980317d24c5ad40c0d504e6090294ad295136569fe6109853186a618aab4d56931e1466e9be8959233556464dd871f2b2169f627190dea75f4ebc4d95a7b9366018413991ceb4f326bc5af9511262939ae1df8e6b055a696a9d7c37106da4eba95cc3a510ba52b28d5d4692355480e901912b24d94ff6c31900320bd559e4d782792acd3e860e881cd30c13e6e4dc831729a93e769c5837506f25ab28e9cf11336956ce4d982732b655fd677b979b2fe954cea9986e723a542c6c6a9520a6174c5cc31501b80c2406a779c8650fd220ba777c53710921e52776c9b9062e544c9ee8e911f513bc64dc8ef11dda3bbc779836f26160a7c7d294af29aa103c10b90b09f3f3e7c7ce8f9b1f4244acac0504ba096600c5f498e8aaeb4c4cc34957517a54c9699293fca00b4c44c6a93272a42401273ace75136568364449a0ca3e347c44d959f592f267d2a0dd41b13613d0e3598f3f1e861aec4e4916725713f4693b8fd0b00b3464c0258db9a32636ac00cd1930014cb668b98daad1f5a3c9965a77ad1e3412a9bd53726594a7ea9b8d04a0c7314c831585398a6614a7efcfdf185d4c8e7ef9322a6434c8461658d5a64230ba988d32126455416a829310a0bf541482f5313aa0a30aa82ad05526254c7e82a931ea097412c98952878d264a1aab9c3172ae55d960bf9764a08b4114c6a4f5b8cca3d6a99ece5b267946468c889bcade70b34b795773af365dcac8ed04532395786b1f95e0acaf595c4da5695897e5a52bf8d7f11371493e92789aeaab30b7caac55fbabf626cab84c7e72e113bfe77f929eacd3138cb345073a0e626f292ac5b324a94f4e18b93d2b33b66744de50778fce41dad16da2d1379554e4ad95529ff70b247fd5a758b5a5532917c277245d56c64b295b0b3af675c4dd580b9106602ac1dd55f30753d8e77c8f629d2b3a544de57d98fce5f62cf2d8d933c9691ed2389bca217442c4d75735ae6a26f2856c9bd097e07c419990ac9e0342b44de5711875e5c42938c915109a49c2c14c75530515fde77c97f6b43b3becd0e4efd9dfa3c02b78cf052de169ce43395db10756786aa792fd266556163a987e52b0954063a69500b4e316e4347908d34e2518ccf05a719392439e41e90e6b4df42d4a135a6d97e2608cc405a578eae695aad2c3c32b494ff699393fca00b620c80253fda7fa4012bbfc9170eae23f2978c76525e149de825931ea5e315049785823b0465ccc93b977eb4d741b4823539d86324e72d34cdb1116636ca82cc88525cd5a56c6c9694b17f24b4c21556390aa14b4cda5589936a15ecac4593da13a65ca99dc8490b5a5e82965d2cb136162764d783c531395b06c6e8fa8a70343244e489290f81514ea089452b13b26bc030989ca873552c7d352b59376243c8f45215ac264a7490a91dcab4f569c4dc5079ab5e41e2764d0811d9260f2ad3c36d2b4d3f862338fe0a7b34f6495a53d3874a4f4ac3cc9af00c261e2be8cea51f5165b6a0489b8b08b226c44a94b2ada71f6c974562d80f2022c19181e92c5957b64238832b4cf1dac16a88369f473e8c88357f192d25fc2abdc9b52ad655ea7b9c9bb12b22214d218fab14ce58ea9b6c88726da3dcca365307a60e1eda790c5331e421732b9dc9bd1fee427abe5c537279955d6a3e89b2abb3137caec5149a83e4522969c9bd0656137496953b98e9a1fbc9dc52a193665ab40c192a09d0b3a14aba5607ac0e5a5c4de4f2dad1616b41204e659cca397473089bd23023cb289ed125296940a68309029259155ce172937127e201ec8b8543d923e50f273cc7191f4d63de16a84dd08813d7ec79995aabf7018487f4fd78a4e3f5a9c6c5ad2b2959764de997515125972aacc4e32ab152f6a5e85d4a78f26ec31a93c6a5eb4bd48c05a0bb1b225e488854cb924a242448256f19e1a5bc2ad9c9b300c256ca8ddc9b50dd646eaad6c48908fa56b299ed46926793c1e42e83a12fa94a5694a9000ae471d84b9159b9817626dc13681eb3372026c25f83c9055a5b8c7528f071f5145e64dc91792e593c1e08f8057023566ce8c18fa5247e00f4cd951b591423fdc45191b4a2f344948bc50af82fe42bab84d7090fb63c1cbc055bf81e256fa9fed52131054836271993324815fae4d9817f2fd5447648787192239505ec6c848324d1493e2ff8863249d5ac6a969716b337206cccd53fba7f64eaa856d19b146e42b2a05cefb1dee502ac48c2653121681e16a9a06aa5f21aca97576390924552afcd2fd10d6609a92ac7f124a94e46a5f9016b1e726d4c7989b3294226ec441823f046e4e44afc96e70f661eb44358e812bea26bc369866b2ec6613ac79c23f046e52844dd93912bf226ccc7991ff2c3e26c2c79d391047e52844dd890f046e63ccb589391047e08dca5089bb121e63cca0b9125241a1c7c4d98757109211a4b4393fd272208fc11b94a1047a26ec48798f3282e449438c89b30eae2124234822f0192038407494cb22aa5f1c9e88371271e0db4cc189b6a7fb4ff4d21868f0dc2) (q (ReplayFast.packedGroup 6 0x524e5b0904b184230a461e89b5135e524cc60929d312d5b8e0f596e2a23326bc047811d2231686e424890f284543e642490b521f155663f39500aa6716a4373852b0bb13bee77c8efb2a654b2e3ed8950b0ab0f4cc2a89bab1d70c841d098eab00b1374c124f95824a64c2b66d6cd2246184c7ca54f7b1ca53dcc02515f987a69fac17c9af078660bab81c2a505f13d8e3999306a40b4ab4ad092b11e22217437085ceafe726c422695aeb35724b4cd55597a5fa21ac4329597232d484ed0992131faa26bc97e97f2a92b584ca4a5a898cd223f2cabc6e132ad69c63b592fd071620ba85dc1d100b24a3a925c6e1249539762529258ade70f4cb795177863645da935c92b12f649aac69c4cf31a55e662709a80a42f183c2ba85cca8e751cc4d75641a2062174b204ed3936e07ac4d78ed304da0f0c7525579aaf226eccaa89b9351626daa80c8492a01514ebc89823315d55e63999578b0db61b4cb24eab936a2564a9a91bd28c23eaaba4c31d2e913ab67568eab25154ea69d489bcb2eb092c5078246a45f13049175405a5a2499ca0297b4a8c706744d9521f9a8a487ac00d9372c12600280ad87913654416c749862a7836394c029609ac1233fa7fec9af01363ff2a92d8f32a4a61e44d9548f8976523aa92d0eb31e6549450981e903ce4f044da955f03d659744dc95d3203a48fca6e89bd046626cc234805f2c8a22548e790010dc23b6484b82030402568cb03995312aa441484890150dee518a882c5b9220a14e442494bca03b26bc02e901caa4b26cca9289b932ea226cb6998f330f2514c2dc9216b2eb54944dc89b531e665d41e996d3136661e4a2985b9242d5496c7995250b7261e44d95525b1e65494c3c89b2aa4b54949b2979931e60c748b88f11136a1b849e091052f695496b3b98f32a4a397491f8fa5217659dc72e8fa51f5a54949e089b52f321a3c4d9846904d6017c44a90011fb2426c85a9610a17726c44d9846904d6017cb2290bb0499518ea318757299669c272ed6772a4a4f044da97990d1e6a2c72e83d735121b7c4d9846904d64eb40b097ab24724c0490291871f8a3d8cb819953246e254c430886d22be19949655a8987ae26c4bd589b2a78326d49e09a892ab20b7cd0d84e3062e3d7cd48970b13626a2cb3b8895031a404cd4986e11d2a68ec1ce83a310ba0c5c4d883bf1cc20264b3a962d351a0cec29c978106ca554494882ad097656f2d1dda3b35126a2c16f83bf3522686cc79831709c65c2c44a8e95278253744d8818d136611a4135805f33464fd41265a3bb47626ca9e0da8905be686c27183171ebe0efcd489a8b2e1626c444a89b51d2a4f04b3a962d06765e0415689b3271668629e0c2df3436138cb8589b1043e06349e0913d1ce6069c87f513db1e6591c4d953c1b47626cad44c9b505be686c4dc884535221f6cb8589b1112a0634d49868f12b650bc92f972d3511686e2719a1b2782511c4d955cf936a26e42bd895b0a6614b49db53c189c65c2c4d882df01b60364d1d89b2b4376a4444a81e703d2686c06d95d3350e26e2d0dda1b135e07a40f3955f2e1626c4c8184e335220634d4982df226e5a249e095d3136611a402f90bb2c894f064da89b1031a26e44ad857b0fb62114ac48f591ef64c048c685a1301142ee0d3914ea91f085c207948eb43726d40f481e72e1626c4c81818d3522138c1df82df01aa44dcb449a1b217601749e095cf0c0214e442485a10ba1686e9189a1b2ba644f4c95570bb5265c2c89089b2a027138c260826f08ca61cacb6c53121895c2e1ea970b2cea54941eb963f113665b44dc84e3136609aca049a8704815c2ecb689b9108a0f5c27182df07aa58fcb85995b20263eb47889a9132da26d4a2f89b9136a0f4c44d909eae173c44b859a9132da26e427183d507ae58fc3ed83d311362174cc4955f142607a44da952512b63dec79d965b1e225a2407c90c51eb25932b2dd65b04896626cc4826b136566261ea83d72c7e65b42719989087a0902cc4c9b9281226cab85c3d507ae58fc1e9889b32da26e427183bf05be26bcb8590bb04da51a491890132cea0e6c0758e91136a65d4cc482471d7e3b8c7989670b2db26d4aac9a8b062e59dcd4884e3077e0b7c375996d11360f5cb1f839b10ba0e8c29b9a8d24625494a6e90bb0b424ae4ae48f110c0226cc234826b00be5f048ab8ed72002473c9d78ff11f5227c40fe92d8b2db6a4c89089b2a783026c136805d023542ee1df89af013601749ff5a8d862e0efc04c81e92cea3c4486285cf135e6a3441699f52e69448616f846932e56a4e271844d146611244d89a9301aa036c06480d9135e21248909677062e574ca9289b5217652b478889b308d209ac9d697c1275e0fc41fa92b0a2436a4c22689b1137242ec4da5a93b52661e44d95a9389c60b7cd49884b10824484cad5453a8a6511a855d15d21563e9ad49c44d13626a4427189b5352626d422689b10896112448c9a9109c60efc2158421112a1d5c4d9826b2f824f0487d9a8b32d94f0674a93c1062e55649d797810b421bac29b96630aea1ce4a0d94bf1f5623cc7975a93a95a556444a89b3278326e4a939a8727816a464de84bf313553760d094dcb51f16844248832b51b26bc1e4826d2c563ff2d45c1eb2bb16a2626f83d308813d9e7b39878b50f557c0f5909f1369) (ReplayFast.packedGroup 6 0x7340e889af212a3a62cccd5990dc241ac2eb93010cda6664b1b92d8b38b26e4ce2948926fa404c22985ad23f61b848c398fb1e225c6cb7a58fb93726714a44938f039a0744809845328aa16b4370973125525ecc89295992dea1a7cc0f571b9e36177cbd689af1f764e2c7458e91243a5b9c7e5581f894a4df49c797b32b32137c7b299a5258a422c4db59a59f6e4eac29f89af01226694c0f85d12e263f1c9f656f5a0d6175c980863d2de956662ef9599012226baa44c9b9271e16b48fd86e1230e4abc95694891e220a842eb938b0bbe585c74589af243a5b9c7e559c5b38a5c6c78a818323f6461c49695151fb2404c2299455137216b43709a9331f64df495e85750ade1a7c9dd8e7b125a3f6478a93bb313226e49be81830dc2461ca4387331fcd39eea6091252c76546c78f853f135e26dc25f809b0ec25c7ac7dda932e363c540c191fb230e24b4a8a8fd9202651544dc92c9255e4494c7d85750ade1a849dd98992c763eac7da8e7b246a26dac7dcf15030647ec8c3909308c2119c2d686e131f613347ed9361136e060c91a8215212e3ef409c90a8b1f7060c8fd9187125a54547ec85ad0dc263ec22996af11ee6262c7dd2672d8a258447b8f15030647ec8c3909308c2119c49695151fb2114c2d686e131f63c548fd91870b5a1b849b089b72a2a060c91a913503ee425c7de8139215163ee7ed98fb0bae3c6c2ef8f3f206257542a58f9726be667ace2c6e133694af6496906b2d5e220cc4c53619eca3afc12c85cf0bae20fc78d85df1e7e186c81893610c3d5c6e0c191fb230e24b4a8a8fd92026114c4dc85ad0dc2137cb8d8f11257a41acb5789b72116626295ecf1109be26e40c191fb230e24b4a8a8fd908a626dc84581eb226a626495e571ba02647ec8c395151fb2060cb1c84df13725c44849846108ce24b4c2394550b5a1b84d49971b26fa67142ba856f0d3e5e6c9008fd71fb6093c8fd86e1230e6264a4387af2dce5c041264fd7a9824494b1d951b1fae14fc7d389af321a3d8ace2c9b926fa137c229906b1eb24c0431e99c530620894bda8f1b1e7e43d4a8d571ba55e404c229818313725c448fd9187212611842338fdb049e671426f892d2a2a3f64a2a85ad2592689cb8d913b338e15d42b786a11fd25e6c7654fe99fd23e9c3999069136e07ac78052bdad8a5abe980863d14ba60c4bda98559e365eb2ce9d28933a5480684589b6a90f47ec46789b7337648d4a435639911258e2765d1252e863b2cce859c7b38e26dcae1c1eb22693fa626f8fad0a823fa44d795c32cb144ee444913aa0271b844dd99b53525611e0c190feb1832034b764f79a2060d5c3ab933b09c240f41cd8ec3136d51563689454a10f3d1c85a59b5909216b48fd91871e2242a42ec80e101da177c7e5535da6ba40c2c3ad0b5348d55264dc89bb054a6a4c78892cd26024a6c9bd8eb1212d42561e583bd2e255156a2a889b1d02515484a9549137a61d4a508849137216b48fd86e1230e1d34cda90870ce618dc3ca8f79210215d42ec97ef318161d6c3a89bab183183c7e5554991363a044de889b0dc2461caa498c12f9268b4c6c91fb02fe461c4db923512b226e43708fe32aaa46ec78893010c6a4dec85a9731212e3eb40499a0328d25d14b859846b18326e42d686e113760a94a5083d707aa6304ad48fa520260cf44db946922e1404e4dc92b31e2201ec8545095a8aa226c84a94551136404c4dd92011d014256740817f0dc20f4c4dd8fe30aea3c44424889b137247ec8c3874d1d923c1431d91bd26fa4b249579125271e1e64a8a90950f3a3f64c2a52018dc2461c1ef83dd1fc63c44b8595a91fd23e948b889b6ae175b9cb15970ab08f56a4c238fa4ae3705fc4dc92af06de0dac9c795152126427412791952e3639eab85c5e7135d404e44d83d31d015156a2a901328aa26e4b85945534515c2eb7b89bb222612fc4db5013b45226f2d49c9b9054a129496450c7925a431aa2ad18723f65154d4984df20261d842d6970b2af226e43709549125a480444295550c761b84aaa991b0c6a15d42b78fa72d5e3f5c4d78fab2a364af47ec98d9136e07ac912570b90925c2c4dd895924de1b84764857525a1404eaad89b6b52726f4d4989bd02fe16b4370954920265f244db92350dc226e4aaa86350fe25e6c3f887ef0dc255244dc955532364c0431a8f1126f64eb4b5790b5212e5cc44d78fad3406023cb158fa528d24a92d49da93109216b43ab99b4b52726ecc3ac8490e9a2564370991b30ea15d431d8ec8b36b05fc8fd9187336a48d44db59b5889a52844dc86e1336a461c1b8836d2eca6a4c2ef85d0b36b6304a5882a30b9e66d4a3f9482a02726e437089bb054a5554c60930106e20db49c7937b2186404c7d4526f9e0a3c247868f72a40348049809554a8ab26e48c394551e0a3c24786863724de3c347848f0509be3d7cb858f729ebf556c4db526f937a49bc4dc86e12aa949be8438f72a8ab515426f926f0ec21b847af88492e1660f44dd526faab626daa2aceeb1379421ea50874d109216b437092cd30ea3c444a99087224a6a4ca2a86f90dee49bad49c9af33ee513404d89b6a0273ac4a8a583d923e18f44ac91bf30795c2e4dc9a8b136d3d7e4dc8feb2aab4b34c3a8f112aa96306370920529824df4968596b937226c4881996b2591)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x256444290b51f6218d4b398ead2ad255ec788974325524dec95950a3ac7226f40c184532d6e14e44dc86e1214619bcab5955531e215bc35099530fde3f9ac78d0a32d6e19bc29c845303061b844dc91fb230e545475689bb054a16b4c78937d27ba418475c8fa910921dccbda85df135e67dc0989567136d428e4dc89bb054a58e44de91fb230e060c849846108ce54547ec84532d6e14e478786e121463c44aa992b332a64a1c85a96fd2379428e4dc89bb054a11842338453030614e4851937d255a14dcbc39290a14726f4ca995690fe2428c85a5787849e5e1ab1cd639338a3c440c196b70a7226e437084df336a4df4ae189b6a05b10bc21899fa9d3b229c4579805119e1ebcaa759b588a626e4ab48feb24cd58e6ce28f1123f6461c0c1892d2a2a3f6422996b70a723c3c2d686e12af258e433798f1127e24ec49e88cb0f561ebc424883aac73114c0c189b92c722564cda5639937226ecd4589b6b38b47ec8c3892d2a2a3f64b5b8f191e1e6a4c4dd99c52c723a742ba856f27564eec46787331fcd3a768fd91872a2a060c22996b70a723c3c78c9847125a6714b1c866f25163a747569a93205a055c8ce8fff097e05649a7956b13763f644dc85ad0dc24af496692af344e42b47808f6506da40bc7d282011ec20d7cad492fd071a553ab1cda9313763f640c185390dc258e4a2a937d2d7a15d42b793ab1f4e4eeca2856bdb526114c4dc98f10cea3facb5e906b3461515626f89b92b8626dace2da93137647ec8c381832a2a3f6422996b70a723c3c4dc95792aa666d433795690ade3f9acdac6e12c723e9c2b798f11fd61a92b5bc6d10dc25adccda8849338a26f4a2a89b91e1a15d434f86a134064e3c88192a9224a52244dd8f1f1ee622147c054898e9a1e62d01c9bd125a654cd01817f23f6461c849892d137a1184233874d29121e643ca91251232299c94392b2b40722549155489a1021e74a3050879e224df4bdb908724cd5c6e78891fb230e5c6ab5bc6e1336a67144de945513725adc0e881cd271e5224b989103340626ec7518f1530e93a8e4de8ea32f6626f48fd9187110a5ae44db8093250651a411b95a89d47222c74056b7b38a26f4aa996b732a61fbc3f88fe6ad6f67144de9a29338a26f48fd918702fe424c49696b72aa6654c8698fd928aa26e423384611d464a1c4429639313268b485a89b71f5a14f42a0951d135e679404d9469046e08e492d82d334424bf48764ea3937a554cca98fd91372689c96482a5137658e485a8ea3136e3eb4b85946922e23e92c3ac66930e949864de9a2d24c21fc49b7537b86de425cce9937b1dc20fe481693552cf14a1e4de87f1230e434c4dc89bb220652842568fdb049e4a1c44d90830a8226bc7e5812d212e3acc75890c2a50f461c8698fd9137a4a1c4db90b5246a08542a090971f7a04b44d759c5b38a62543ab86e1336a2124a2a89b923f6461cacc81850cca24b480889bb094a440c964912531761e4c47689b7246a425c94685750ade3f9c76e9080a51b21242d691fb21521764c9c80e70bbe41028e0cec332b556663ab89b9125a5bdc915916b1376225488984bf136d625636898949cfb011c73e589593726254a4484a513766714acc8883238156664dc9895291212944dd94550b5a1b848c395991e2241ac31e928d1e36177c86589af1f764e2c7458e91243a5b9c89f559993726254a4484a513764e3c0e681d1338a5154b9892a9224a220c9c797b32b3212944dd937d1eca16b437090c7251a1a7ccd292c4a38324648e0528da0d6175c980804704a64a32c4ad455137216b48fd86e1230e62540c2866521a624b47ec920526fa12944dd888333323c448358f59260257bc07d85d71e363cfca8d599993725154ce29895240a66640c284a51376220c9ab89192e454d5e8c391fb094a26ec441937d21a63f6449686650dc24d5c84b8fb5008a55acabd942527565142cccc4a51376220cccc89192e4566668c391fb030a26e425289bb11064df4954912521a63f6449686690cca3c547b285ad26ae66642ba856f0d3e599c7f39175258a24344838f9127563ed4b9897730a7e1ccc8b389af20d23d8c1e499aeb3334df4ccc80452ad148168fd9187312a061486999c50cca3c54a2a9205125a40429abd1fb230e48d44db52059eca26e42d686e11376116c1529a93240a3c44ce980fb0b9e175c41f8f1b0bbe3cfc4d790310a8e4d5c30d81312eea425c0d48eb125356256ce298950dc226eccda9a92b12b24b4c4a59c5a8aa1b84ce294e1137251547b299c520263d84a44938f039a07442d686e1207a5bd4788869f29825cc4892981eadeb4df422991fb230e5bd478d85df2f5a3f2c7dd961727155386a7099b51ef24df4c7d599993725cc4bd999989ec316b48fd91872a2a3f6449688650e6e5bb44db880d12f6204ca108f611e2a4eecba993ed2c0620ea7b0d63909be422cb33975327da20eace2d45513726714a70937d094a63ea786c8490b5a47ec8c390a90bb2177c4d7812501763f2ac7dc9bb0dc266d442485ad0e9a63ec2ba856f0d3e3b247828f0d1ec23dcc4db96b3097e4eec7d6854103d651144d758fb9eb2176479f8ec8a9c31b84cda8849137216b48fd9187255e4b249c791252a2a3f64496874d0f321e743d189b72a9e20ec26e94e12b85562e07d958aa12b) (ReplayFast.packedGroup 6 0x1b842d688491d1626dc91a8fa92d6e14e429b93df0eae57d48698fd91e323c3c4dc910325663de4892996b224a116448c845507ca65ecd0f92590f9a3b949478ebf1fb565aecb5856f329a452cce8986525f23dd44898f971f16667cb3e935b12fd65ae4dc92b3053e47ec8c390d3136e058425f88490b5a55accb592cd1eca632c2ef90d121f25ed4761939b27264b72c1ad83504b63f6a9aed1870bbe26bccfb81312acd632e81898cb26c63cf437e92eaa06705fc4969995202226ec37085ad2d6e14e429b93df0eae57d478c8f0f2066461c8fd817f2c7224b4cca901113764f7437085ad10923a2c4db92351f521d5cafa90d31fb25adc29b8f190a723c3c4dc92b31ef244949ae85750ade65348a599d10e6653d4af888cf1f2e55accb5944f1f1a667c8de92f312fe3d940fb93590d814d7689293df0dc255a448c9a1f0f8a1f34bdc80f5251d40ce78880fb1eb2499cbda90330bbe4d743225995a3f6461c0bf90d31fb24184b5b96390a6e3c6429c8f0f332a05fc2d689b71d3a40b4233817f137216b4370951b224a1c6438f92ad25920dbc1b58f112ad2106c20e917f34825ee49809a82aa3724b4a8d874d02fe1b84ab4891908361074d0f9259112a6954ce68f9eaa3715d42b793bb2c76546a74ec92d13721b84226956b25160fec9648f112ad25b1474e5995937626e4d4589b69d1726e41b88e8b255d41860bf85ad23f61b848c39093239e699483089b723f6461c0bf9093332a4e2c7dd89b932ca4df4b1c88490dc216b48e79a65137656c49c792952d6e3c640b094c1224a0a5c93954c1a5525304bdc80ed01c23f2cc3990cea0c361bc4dd5873897e1374c398ec329b25c4accac9b90dc216b48fd918702fe424c8e79a65332a5ada92ed9eb2a9d659637085ad2c7247ec8c3817f2126473cd3289b9271e212495792ad1e224494745938b052e26dc42489bb2b6247ec8c392950b5a1b8425f81612b2e553c26e8ec332ca26bc2ef927323365ed49cd9392a4e712fcacb85ad2a9e13747619965135e1bdc37c874d137621247f2890f11061ea43ce87c724e6235c9c04e8b9e2247ec8c39a0f1d163a44bda85df24b969964dc938f03a221248fd9187220652c42529a6527ba5ed49c585df2c2e3a2c92ec9af24ba1d34cfb5639ad6e3c64787963920c224b47f7963932de06ec83089b9271e28240e681d12d6e3c648fd86e11d5a26eccd8937d2e6206ec8fd89b7097e07ac93f5731a7165cc47dd8f1130aa41ac7ac92d1260219c47d58f652e5654744db86bb08ee4a0404d89af0df2652a7f7c9bd1fde691c3f787f132813fbe37089b9271e3fbc9be8a090a7216b44dd845b220652c493393010ce2490c73e969527163eecbdc596fac722824b5b8f0f230e65bcc9789bd25fe1b84b5b8f0f2c7226e49c79061325e3fbc4de9103210e68a297fc9bb348e1fbc3f890b51fce4bfab4ace931d164df44db9695044a4a127f7c9bd13724abc9568f11054a26ecd238fef216964be8c39639141265bc83089b9271e07340e896b71e321b8475689bb33624df4cca938b2e623eec788985520d63d6496893010ce23eac7b289b70d7664bc04d89af0df2652ac97c9b7097e220ccf8892d325e5c8aca5c8831e2216b43b0892d2e46652ca8f8e7d107e6022ccad187141265bc9c789b71f6e26ec78c84bf01264eac4419995125a5d4acd8c9b92c724e3c95792ad05424e2ccd88e8b136e12fc0f59284a0c326e4b1c91fb20c226f4ac582a1271645b40dd89b7097e07ac93f516da0c245b49be89b7137a12fc0f58f00a2db58e44dc958b05424e2c7db96b71e324e3c83089bd1d5a26ec50493ab230e65bc8928f0f22da0d0cad6856f277658ec9628fab0c6a3e9c395892d119d56b68fd9187252a114c37092d12f6656b28b6d061136e26f425f81eb1e0156b64db84bf02c2024c942847b03e256b4ce0d07b0881562e4dc9639271e41844de8a092d6e3c642d691fb0dc24ab495494c126fa41ac98086712b1667040dd916d1f765ee28b6d16d2715670650486e120d619c4980958b0b5a47ec8c399c1252945b64db84bf346967069be92d108a628244db8161338226dc25f80932f6601e4942907b08f611f422059c1a7163eecc2a97b49d5b26e415284a5255941864dc9639271e5adc78c8f0f0dc241844ac8ead32a642d431a99c1054245b4ba159c1a9823fba756c6e12d6e3c3c4dc9639271e418475689591e32222cce081bb32364494150938b1f6e4eac3c79272b23726e49c791fb255a5304240991b2e563eecd2259c1ad6e26e4b1c938f20c21b847878a09111625648c399c1039a074478c85ad32de63dc150938b1f6e4eacba18635216a5604c6c89b701266652c7bc9593382137c22992ad298211fc7f7844131ee42d4d3896111d3226da756c95913720a94a5892ad24ce12947f788ab216a4ea2830c9b92c724e3c50496b70b5a1b844dd82a5220652c4956937d24ce4c04338958b2e365ed2b1cd6b71e1e47ec8c3963902fe424c86990612c725adc4968895326941864969011137a24b40bf8539137216b437089bb08b60a942529a9327ba4ab48308f1106de14dc7568eb92a9264d444d914b2f1a3ebc76d9029010a4d3420b95871e7e5ed2c9ac773326958e6b5b8f190a723c3c4dc91fb230e060c22995151fb258e44de90a32f92)) (q (ReplayFast.packedGroup 6 0x581c41d538d908a16b49f288329f2b21142d686e11f2a4e32925cf1b1e32492ac13c9af23f60244c13921d2c2e66b2b5bc9b92d6e581c18b87572afd5ade3ab86e10b5a5adc42e89b92b3a0e941d18387070a0e741c183812c7228240e781d323f6461c99199670b5a5562cb3c9bd32ce63042ef85d1136e3c3c29c92a31fc24454d399a89121e626c4dd532397d24c8ca3e89b92d6e56741d28b4b263e2fc4c408fdf264e1b842d6885d0742338c1d18387070a0e741c183812c724e3c50481cf03a607340e891311a62461c6a29713230e4e4c9c78a09039a07442d686e1230e177c2f3972f32ae17444db87ef1e1e14e4d2d9a611f4e4a8c1b28fb101260264a8a938aae2726f4706996706ca0da4b8985e92a22177c86d8b5f262a17444db8c352a4258dc5ea98690a72618404c932b2716483c9819045187a4a8c67b93310556418c7d28e772ed646b473293351bc250cab89c381070e47eca3a89b69fc326f47f09713225a4b4ac60d1fb28ea26daa8ac2ab1f494e4e8fd9475136d56763ab9639039a0744b5b885d0b5a461cace89bd2a9a5e8497e85e71d3226dabb4c60f2a7d5676b5b885d137258e49c789b70b5a20cc2f392fd23f6461cace947534a252844dd559daf4220cc97e85e72b3958e6b5b885d137216b4370963902fe1d5c49695f5202226ecbb4838107060e941c28387272647ec8c3889511f63c5485a883b0bce51d44db5393937a12944db89bd23f6461ca3a92592f4a177c1ec93932a2a1742bb4d6390b5a55342f3892d25fa40444dd89b723f6461ca509474aa2b14e49515639a3f6461c0c1909308625adc4dc96390dc216b442e83a5070e0e0c1c0918723f6060c49695151fb25da44db86e10b5a21741d2993b070e0e048fd9187125a54547ec94753182113444a8387074a0e048c391fb308e1d340c1892d2a2a3f6442e85ad0dc248d47c685ad2ab20e1c1d283810e9a3f6442e86e10e7260ccd2d83370672698c9ae99f90a8243e429c96fd2ea93e3688f88cb1f1a3e5ca3a86f70bbe179cb9797fb0ba224e4864877d2a6163062ef854113765ed44ac9858aed35da44db5639ad6e26e4b1c85ad230e47eca8a8fd9125a630442e86e12a9e1ebcb7698d922e626f44db91fb2a9e4bf442e90cf135e1d340c1909308c2119c91a809b2ace3a64c5198752b2e5b9473f84511dc6572494856399376461c8fd85ad2a9e4bf4b5b885d219e26bc4db809b2942496abb4c9bd327647ec8c3976928ea26ec2ef85410ba25ed4c2c853926fa4d2c951912da15a4602c9dcf1b327545ceaa792fd219e461c4429173314626dac60c737318244b28b9cf3d2a9e56c43d79173119d61d68fd923521a220cc4d7809b243a67ac84b812d1fb53a2e31d96b2a55f3c642eb56b7ad6e3c3c95789bd1d1661d474589b9230e5adc78785391e3214dc9579639329a4e3c88189bd0dc2421cd145875937661d4be24e8bad6e3c3c78c92af2c724df44de86e132a642d444f8e8b1372461cb5b8f0f0a723c6429b92af2c7265349c7937d02fe21242d686e1089a440ca58926726025464b8d98089d1726ec31a96b311b266eaca6d37d137a05fc42491fb0dc2434c4968fd932a642d43f787f1113e65349368f971d1656c431a95691e226164bdf83f925153a2e4dd844d2ad65d52b1cd2af137a58e442489b90b5a1b847459387271e4e2c95693dd224a26ec4879a47111667329c3d18723f605fc49690d30dc216b44248e8b255e26f4b5b8f0f136e48d40b0938723f6461c0bf90d31fb224b495789bd2d6e14dc4248f190a723c3c37098352b62256444297c924c242d47cb86352ad23c44c2c92b32f7e0fec9455835ad6e14dc37085ad10923a2c8fd817f230e26dc91a92af137a1d34849846108ce434c7ec85391e1e26ec22693dd27be55ac7d4935d306a5ed4cab8f1121064acc892975533a14e1e8088757112a3b644dd95f527ba42d49d29a571f5220ec761935d25fa179c7fe89af329e0e649c399571f666532d16c9bd110a68b2ab4d5690d5e246422691a72e0e49ec46a8f42b06b26e407d983522054abe957937d0dc216b4b1c9995039a69944dd9061125a2124b5b8f191e1e47ec8c389b7311626dc4dc937d039a69944dd81bb125a21248fd918708d2119c3a6906b0e9a26dc25f81bb23f60d0cd1a938b30da565c1ee972705ca20ca835d06b0aea61647a98fab21025fe4a1f9094a0d726dc25f89b9093e128c8358fe30c6a26dc4dc938f039e074cb95938b1d9e565c419883b2bb6564ac45c757311653942b78eff28ce3f94d2a97bd1e7a1be4c17572b936e024cbd98e8d25b14abe37085ad332a0734d3289bb20c206ec4dc938f125a2124b5b8f191d164abc956938b052e4044c36c9b7097e3eec78891fb230e1d34acb883309ba3b0cc3689af0bbe5ed49cd8fe327265caaccad061125a05fcb5b96390a6e212478c85391e1e26e42d691fb230e434c7ec999526fa12944dd90110e9a61644db8461094a26ec24f84a326fa1b8483595691eb24c0448c841d083e4a4ca4d8f0b2f720964073909d21ca53648685859937615d42b793ab27766164b595995ad6e14e40bf8537230e47ec4969995202226ec9ef93dd0eae1b842d688491d1626dc91a8fa926ba40cc78880fb2f6940ce819918723f605fcb1c9061125a665480889bb27ba) (ReplayFast.packedGroup 6 0x109c9cd8ea725dd4b5ecfd90a709ba49944dd89b90636422c85388492d4614fc52399fb09ba5fbc93284bf13720c6c96b874d09ba1b844dd81eb27ca466c9e4924114ce24b4b1d9910a5af26e418d92d6ad47429c8c389af01aa4612853c8492faa429a8a8d14734fd4b5e29f86e11376518c8c389b125ae14dc48f91512ade5a8c879910f32d2446c7b78fe30ade4f42853c6e133f649944dd946313720c6c4d78279013621244dd9187214e3c64d3a92fd2bf24d8cd0857efafde26e4cfd84dd2ac95fbe3da9a74a4cb67ec4dc81eb2bb167eecfd84e133f61d3c8c3954d21de4bf411f9474b3f726e4c3789bb094a07ac3a79187226a53c4d0f94a134ae43e48c2c9af078651d2a31d463030649d2b60da7b2d814fee31a93fb2d654b5e4dd86e1136214dc48f863d25ae3c748c296a30e3e2364ab799fb24c95a8e37096a32fdd559625f8197063607acd4598f304d626ec1269879214e466c129948aac933c44c535a4f937612941909a4f125a1d3c0f589b12c92245c481543193624f4431e91f6a48355bcbdc857527ed678e3c799e2ad9f3c2cb675a4f93761294190874f125a1cdc8c381eb207a05fc13593e5349e592492088cb20e6240c4698fd9123268cc869923528625fec0e881a325fa5594b5d553f925a11a43e0514fa30e07548a753419e0a3c249fb5475935e09e4a3a515f986a457a839c737125a234c7aa901ea87350e47d5510d9376220c8865805a5fa21aca3a5077b4a241da9dec5ad2fba5712920c26b207a09328fdc68f338545ae3b0892d345245ac9795993b0d2664abeec68b0cd25f72810d0212d6e1a3c4de89b70d9a1b2c346868b2abe47ec92084dd2f4a602c4dd51fba0425adc34789bd136e1b34365955f23f61b848c389b906364ef426e9805137649d425f90731cca466c44d83dd2682177c29f85412ebe1c64a9f957327364fc4977d2ef230154fe4dd953f347264fa9ded6b70d1e26f418d868d0d1653bc81089b70d9a557c8fd86e1230e4ef4877884925fa1ec44d784bf2bb2559cc51922533223c04acb96e5327652f47ec937d2f6a3c3cc2c5241a30e4904cbb88452f363f244d788331e1e026c7ca921c9f2f3e5cbac5021ad6e1b2c346868b20424624c995021ad6e26dc34789bd204212fc36686cb0d1a1a2caaf91fb0dc2461c4dd993106564624496982f11f564c64dd96b7136e1a3c4de84bf0d9a1b2c346868b2abe1b848c396672d3e24b4c988e80b05f226c8a592f31e1e15044dc89af305e026ccc883c31d324b8abb8c9b7135e5dc4caf5931a2d6225c8a592f31e1e15044dc9931135e479c422921333224bf4c13935d1f514086b5b89b70d9a1b2c346868b0d1e557c8fd9187231224b447d987f2296225c2a08f19204260bcc6750219376226c97989b8b3c726e43c683a1054a678c2e7589d935e48f4c4e8fa4a32326f48c890211e9243529e6c89b0dc20b5449693070f821f143bf87810ef25ce446d93ab0aea4f34bf7939b25ea26ba97bc92d25ed61f6c3e98daaab316b4aac56ab925a452c482596393761c94cb14e79a6fa4fdad18d73926fa68c2d08c883121e55bc370993b0ba254fccab9a111e1e3eacb9c954b1cf169ce4249a72b16762cc83896aab4e71d5cd394f198eae4ceaccbd6e5332d418e4698f551195664e61a8c3d3326418aa7bd8ff29ed608eba5982334fd585e61a9617136d5cee675973aa6eb15049ba515fb0d2457a957d869228d3c6e78d92ae9e3b3c7478c9278b26724b4c3f50a7936218f48535363935e026c91a8e99af3e3a629c6c3d92ca94d064d783c3136e412491e9474ae7769dc9e05617984250a4b0b5945937a545cca24f7f9e823dfab5bc7612d6d664e6109862ac2f69fcc11974aad6f5adc4d896171dd626f2818c9af2b8651d44db55c3a5fa0f0caef5617ac2e5adc4d895c309be08e481889b10cca2444cdb503193761994d0089b9125a45ac97989b6ab875adc4d896171372570cb5b89b12c2e26e481889b6ab87570c4d88665122266daae1c9bb094a26dcd0095c2a0636a2cb0f89baa4eb49d44d859fb913667eaca8c2d507424e22a99d5db2a01585eb5b89b10b5a15ec42296170bbe179ca9989b71faa20ec3ed8fc9352265444dd5617a3f65adc4d889af0af61b848c39617294240c2b0bd1e3137540c67e585371f2949d631e92749e1b3c3c7ca56b78eae5adc422857b0b5a461c78690312c0e585cb4f883125fa179c1c989af3326402cb9d5031ad6e16b442290310bbe179c91d89b726824e344de5031ad6e59748c386e10b5a5adc42289af33ee492c2bd8f0d20624d8c37e99331ed23e649754f69908a16b441d8fc9125a57d2d0fc92d2be964ceb5b85ad0af63c34c999a1f1ed25adc42285ad135e67dc8c3924b0af63c3481893630dfa1b84c168f9925d560b62d69341352226dad0fc9bb0e4a243cd0f98f50f4660b2c7ac9bb12d21f747e4919331e93da6b5b85ad108a492c2bd8f0d20624d8c37e89af33ee1b848c388331f324baa786c6e10a5a3c32975c9b725d6628c7b499acb2675adc42285ad135e67dc0bf91fb230e114cc9997e93082137416a918108825cb41799388b26721142d689af33ee15ec8fd86e1230e6224c388f0d32663c3cae28fb124b626ec4b491933179496e4d783d3294256a492d80971f4a41ec14e91f8ac2f))) (q (q (ReplayFast.packedGroup 6 0x26f40f584bf31464b544dd84e10ec257dc8b59a1f1df626e2af2c665137a07ac25f98a31376626cd09916b137161be4db924f137a12fcc3789bb31361d84b5190ef137a12fc0f5989b2bca5d841158761343e52844d8817f125a09ac4d7809b33e23d6c2d687612b8a19ac9ed4f5b93724bcc8b5889b1eb657c47429398a7133b0c9c459d393624e3c94499d32bde425c75a8210a5ab26f4af292d52ec2226c90489bab147220c9045991897e684c7ea89af25fa026c824999131464a0c83680551d1e484c7d4504f935e026c1e1904eb22f311c62496f10d7a645abc1d0812f063eaaca3c9af00aa04c4ca3547b96ee2dd494e861528f53bee2bd88451df6571290fccf731fe487a85dc09306e2568a86bd0d7327247d44dd5067a0ce42ec7d4524fa49e53b43b09a1ea9db22544db868f29da4e144ad92e6a70b4e14ba79985319a1b84347817f322626dc2cf826b062e449c44a94ed31b24b9c25d84bf098225644aa895313761d3c9f199fb314e655c78894f51fb269349ea9a372205493ed0089b0a9db4e14ba79985319a05fcc8989b70b3e09ac7fa96a31f426184d2680591fb253b47e7809b249e5a04c50874f112a4f8c2cf9127125a45344e4912b11a253d4472918d32ad4e1644a9385136e5d3c13598cd0d1e05fc44a9913330a53c4d0796a32fb650249d857db9fea661418b83bf30c2016486b804329da11b423182fb060a3f3c04d90bb2f02180409c8fdb249a096cbed932eb41f0e9418b8fa103a20734b5c9a0f22515d3ec6689b731e661e2a76d4ed1f420c148495913b19a26dc4dc98d7322553c6c6689b731ae644ec799878b19b68044d8817f31995a064359680b19b6334c3789bab19b1d84c6655f58aea5ed2c66d8cd0dc224b444a96a30d1e5c94afa991329e2449c2cf93e3122667eccab974f0e661ef43bd91c6a9e326dc3478895125a57d4a7896a30dc263349659725135e026cd2b83c3062e09e4b5393a52d0d4a2e3de88d311963d54d195687935e601ccd791970ef61df47d48fb934664204b4392172c515a9e4d789b132f6074473f96a72f3e4a2cb4380cf01a6053ccab8fa51f665d3ac89d4f1125a57d4b9298cd0dc222542d69913224e64244a9893f277a15bc9635909b226449c2d694f1125a57d4b928895319a1b84b51868f27c6244cc84894129761cbc39994f30ade5012a5dc7bd0ef61df4d1985d12976239446959098d1e254496390cd32ad644e4db826b259612fca78892d2bea5c94c6686e12d4626bc04d9807135e026c2d69a570ef61df4d1983c3322617447dc979f212d4b2e3b088950d1e26e44ad92cb12e625dc2bd98cd0dc25c942d69909277b4f8c48998a6b21326dc4dc99092bca1a3c44a895b25ce3b4cce758cd8ec26334c3789bab19b5c9448c94f1125a57d4c6689b1136e5a8c34795af277a68a41d2831728fe43e49be92072ec943e63478895062e2464ad792e721f2653ac66c76113724ef6ce793bd136167c6cf898ccb45326e4496889534521d84a0594091f0e19a4cea93a5135e026cc0387770ef667644185807a1121ef497e9806a77b26dc9f29908aebb1854a5e5541ac0e5502a04c8953452502c33490b4adc35f6cb70556199da33fcab05789a41e5e22894ce6b1f5159fe347967ea1cf218487353b3ab4a080cad157ddafba42d2b78cc492de2311a90fd20f31c94f9e4de868f27cd66764de868f11166672b0dd61b261a487abc2c9b91a6244c4bc255a583fe080494a55b1908e56c2acac31b212e568aca2d8f326fd5f4e4969a5ca4975b9c9bf51058972126a779c5bf1de5444644d888b222158be16f962ea90b26c45e994852209408685a8830ad4716b4b515947935e09cca508fcaad4726dcb519947241a5a8c2bd90210dc2492c4de868f12b65f4c2a086d9328a3d1c93357d3ad4626f4ce79187135e03548c253c7937622249e3524bb28e5a8c42a924b2042461c496874f03d65f4caca95a5148e4ecc4d8912928125d74c8855958dc207ac42a9595277a4f1477495d92f4a1f6cae753bd935e03548c255a5ab4a26babe9c8550af61b84d0997d331125f7497e98a320c9651eb51902130de1d3c4dd9909328e138442a9a132fa64ef44d792fd29423c34b8659478e9e24b4b5181eb328e40c49d996a3125a1d3c0f5994730de26ecc2297712d4624b43a786e1204207acca3986f10aa492c8c39829349e633c5239375278a552cc8858cf8e6e1d3cd0f98ceb08b12fc19598452f4a240c347895b25962424bad8ed2b21326f444a9a1f29e26422c67c6e13052633c81e8855247663b4c56857b20e262ccbf68fcf12c64ffc7c192fd0c32185c9359380a0635a8c496874f03d6651cc3789bb13623bacbd25771ad4624b43a781eb328e5dc49d9902713615dc6b51892d0e9e07acca3986f13766114bd289030d1e256cc1592cb12125d6cbb85947b112651cb69595b84d6094cc7981eb04994ef63ab93bc9f7b084c7de56a38b5a5a8c4de868f20421b848c3874f0db23c54334995b21f226f44d780d504e642d481859fb937a17fc2fe9202a5af14e49ef595bafba695ab51c5ad2d454fc61d293f105be656ab51c9b72d4612fc96b868f137267ec85384dd06361a3493289bb0a824eecaaf8f0128625d7c38c873327e60f7434594ef2336291cbf7918710923b0c9e6940d2916) (ReplayFast.packedGroup 6 0x4a5c92587c52d9e3dcaca2c9b70b5a6054b279a13328a243ccf99016af9f26f4b559815136e556c18d97cf13715aaec0a924f1362684c4d796ab136e403475b80bb26fe5de49bb94692f923ecc3f899589d6f493cc0a89b12d5626dc80689af34261a3cd2885ad1d6e493c0cb981513625aac4db900d23fe114c49689af0136684c3479a510ec216b4b5181eb2d3e67c4ae0809b04e6035411495c733a626e2ae0c84934261a3cd2885ad0ec25a7c4d7809b33ee0d7c39c81eb125a22141398ffd2b8267d4a004eb7b45a5f24b2e96971372654475b92fd2a9d3ade4d88453135e026c139819706ca3adc8ca82291ff93ade04d8273212e67d40af82251d6e4a02806da13135e493c3b085ad201a5de4be493b90fe25f4a806c9af0136684c3479a51110a2564b2786e1109267dcb2993c72a820d941b9900d1ee615d4bdc56abb02a1d844de89b72d56556a9e3c9b9278e66b2ad4c05b2b51605692784df137a684cbe487ef0fe25f4ab27da132c9e26e49e593a12fa5593e92789b7351626f4347965d34262214b279a13249e60544db920d136e493cd4589bd34265f243f787f1125a1d84bfe520d93724834ce78761333a5aacaad59bbb13266eac0ada13136e6a44c0a89b7249e6a2cd099a912d46691cc059a1d0da25f72c0ac9b9281e63b4c0a9516b42716b4d0959bd90d666f44dc9065207651fad09da131dd64fbcd0989bb249e26dccef886b337a26e4832903b28fe6a2cb3f8761224e1a3ca50819713625fcc226976527ba12acbdb87f10fde57b44d8937f089a4b0c0cb94cf1d860f041db9a592d5a647ca3455edabda4242b3fd3ef249e684c26f99df1376449c271886b0e9a48dcaf6952f0fde4246347965d21222254b3f90e6abe71f6caf953efa49e26ec4db9525125a1d84cef886b3426509c87687ef2d465ddacefd24f34261a3c4db99df137226bc9f7965d2ef226c47759a12a45f119c91752c3889212b41d992c2b3bf684c7759a13249e26ec4db952527de09aca509041135e677c9e98ec52d2e1d8404d99ef032e26c4bf9844d291a5a8c84b892d33e26984adf99e0b3bf493c4dd89b7241a134411c84e327de4d9413589af01365284cf79a130d1e065ccef8ec52d2e5e6c7d88631113e4e5c7ec922509765ae4b7593cf023a048484e9746b3bf493c4dd89b70dc208e411584e327de26bcd09868f2942065c4d897f3089a5eaccef969733c25e0483c972931493b164249024a7df684c34795c12d464fbc92789bb1d8a26dca509a130fde1fc4d45868f2a4a22547f3908d2d853b1692789bb136e54944969a130fde1d84bbb53efa49e4fbcb5189b734261a3c762876121793b164dd94a10ec226bcae1947504d63ff4d4595251362113476281bd2afe065c496809b04d60c5c44a926927624914cf89281044a3adc84b4ec5937611340cb84411d86677a9f7d24f1376138c4db9a8b34261a3ca9294a1112a42349f787f10fde3f9cb6153ef89c6677abcdc7f12f364fbabc0c76b137626c4bd589af013609ac424954f33ee572cc2490972f023b147d2933d31ba3c4474282a31daa5f92b61c92d0ec22254b5199e110925b0c79e98a129965da481091612a9652f42999782a7df16b434787f10fde42d49f796b70cc6573280dc09720355dded0e88950dc21fc441490b51fce4224aa59a331209684e4db89bd249e137caad87612d5716b4b4f53cf937256e414f95a106a60d64b1450bd8b5a42f49e7856f2d553a164d88fa927163a12ca3c9b1294226bcca3827333ee684cbbb8fa8b42726bc048812b2459533e18b8ec3299d534613d94d0ac9f24b4848964ea1cf1a3c3ab8fe721ce532c901500d8e5e1f14806506590960e9486758e799c633dc90798e6aea33f6cba856c3ad465b0a8a4c86b252d5f3e19587df2f9d623e675988ea32726ec9e589b90e4a25a4420890f232663d48a453bf862e0efccdf8ff51fe15e564dd89692f2a4eac9df56ab8cca245cb555315ae964c5494e97f1a5aa625a9e3c9b90af621244dd93c72fe23d049d550ff88d226bc03083c904f2473c87f95671d123fc29e3c9bb1372503c2bd93c720c9493e813924f137a684c4db986f13720c6c25f90bb04d626c4bf5974d290626ec44199b902fe656c26a81eb31e6634c12993e530f216e43ab96f72022243cad891f521ae4f84368892b1cea565497e83bb1f9e20cc92894c324ae4dcc849918f1f86527aa41c9b104a626e418d84a52b4e520aba6c6e1136e61bc13589b12fd663ccc3c817f249e26f40f59a1313720c6c25f90bb2e9a626cbb090f109aa133c1158e75234a4f7c29c9109215260e496d594390c220f441956cf8b3e3c24b67574da79226ecba696f6a6d735149b551a583a24692d09da131376650c93e5a13a4fa493c4de89b7097e626cd094e8f81263a3c94251a59f3a4692cabd2fd077e3f5293ed86f136e63ccc3c574d8b3e26ec441948b0eae243cc218849297e56c452e93e112564eacba6927d32ae5792b82c3bf05965c129b5d36b2c123542c6dcd4526724cd46a891311a5e5ceab04d32d2c12636a742ce8527bd4b565bb861516e9579638c8fe6b0df493c4db986f2bca61bc4db924f25aa26bc05d89b7013661bc332892d249e26f40f5826b097e628c4dd989b0ec2630cafb916b343e225c4dc8fd525fa48cccc852d58cca)) (q (ReplayFast.packedGroup 6 0x4cb6907932c9dd75b344d7827301763bac0cb84df21b226da813c8f711e6232a795cf251e555f0e9bb97c29dd73bac4dd96cd135e50b44d8876134293bae4dc96cd135e50b44d89a01136e07ac49692f3113667fac03cdb3300d6096b139824ad9b4924bef92492d9a219c2dc954d24923bac4d8902727ca26dab66c9b732c25b32813c9bd0d1e3b62775ceeb204d482e225920aac5f4cfcb1753e7a6924f9a9a2d34521ed601ec03949723d665749e990f6a04f26e44de831b204e26f44db8ef3137626e425283d309be4962801d00321713ce6cae90f6a9cf4ce46a696273462539a926d04b20063f429a0d33531ca589ca2594e7a686592ca7355338b5a54ca9a5d8811bb2416c8f5995cb04b512cb1753d3a2724fc66e19346a7e736dcc03592999ee483c998562fa686592c9a4979d27cf43dc6ec9344aa0b4d0cbce93491bb2416c9a2d1eb26353d366b18f4cb0072fc4c015369a6d2375aa2dd45b268939aea2d8dcaab6f56dc9a25807ab6e372ad18cd531ad14ce66a89338a64f35446b45311a6224c9a9a4ce0b26914c76705931ca637382c98d58819c1a4d22951ce0d26396576706931a9cb7397c72d995d125a5c7495156c1819a5b02b02d6051365480e90189bca1ff43fc4d95a0d8d166832b10d621310146be8d79a30a8cb5194c0359f1ab4667c2d39c5a134e53a3e74789b6ab9f290cae75765aeca26c2a68c4c129a1413e72f904eac2f585c4da56e3adc626da738ce711cd55fd677c97f4a67b033499e52c389a24b0aa6ec2e329b94c4e9899504a4ab1a5492a539d85924e72a7bd4f7243d4c4e82a9312b10359b488c92fd33b53ef609b8fbc9de71d5c779892d30853f467e89880a3f739dc99b570388b65c0ac47cce3311d3bce77991fb249213749f351fba49247ecb179929135d3a2e3e58e8aa3f749248fd93f307ba3bcc1ef89b906424fc49e951fba3f626f29e9d6a3335649229f9d62f135e4924c94924923f6492439b8ef3137226f419093f32c5e3bcc4dc89bd27a626dcc12890f110655bc9a593412d4649244d7980f11061d3c4d78871125a1f0c3e487cb0f8e42042c0924d1e725eb43718fa3293e25d48ec53d3ac5e5a8c4d792490e6e24b443890beac5f49249f392491de65a8cb1793d326da24b49e59a5ca7a726dc77993d3137158be190962f0e9a219439b892d0f6d3bce924874d1de65614cac5a31b46249eaa2ec16128b93cae7959278ad9b4924b5199aab13b0b6c170989ca44f489c30696cc9cbb26f41908e5caebb14ccbae5249a4925b9c4dc868f2f9e493cb2e99792f9e493c924868f2dce26e4b2e83d31376226c4ad87db2d0625dc2d686e1296a15ec42299ad0e4650548be8f411f123eac31d98d120453bc625d8ef0adcf492477592492dce493cbe7868f2cba63cc4db95b92fe626ecbe487ef0fe25f4abf9d3651362094c2d6819714665fccc9c92312a8621ac83283e720765352adcd2492dce493cbe785ad31e626dc9b295b913765f243f893b92fa556e64d780bb04d626c4129819714660f541eb92312b725894c24954320f269c41f396eab1e75b9c4db98f3249216b4be7889b10924f24cf99391249e16b4b5192492a4a509c899874d0fde24b4bbb539193764e444ac9a2d2f9256c49d5891b219a1fc43f796b3297a18d4c7752d5a5aa524ac79c9b731e626bc04d826b24925b9c2d6868f2f9e226c4249745294221244db89af0136493c917826b2d461b84924868f2f9e226cb73908d0b5a065c271822b0472134411f8423274e61e4b7d8f3d0e9a43b481299e124ba67dcd2892e7309226ec4aa923122e23c442e9813322c1528642489b7135e026c927922f04d61b8492496e7136216b4be7889b032e528451983d52df61d34cfb96291ffa6124918946922e20934c4899f51e220954b9a90a90ba614e409a9947232e5c2425d9a61138e427476a574593762564d2895412e8a1d34cfb973f30ce3b1c81c83e3208563cec799878a2c326bc97e8a771046572cb1485cf0ba6458429c81351f8224a4bba89c7097667c2b73d7cf249e492424683dd07be137c4d896e723064dfc4db56e7af9e493c92483d313765b9c4ac948aadcf26dc13597cf249e12341ee83df091612142d689af1da658ac04d985124b9492692497cf249e26f41e989bb136e07ac51b83dd07be460c9bf961f13614926be7924f137a0f4c4dd961f136226f44db84bf03d609acbe7924f07a626ec1ee83df146e065c924886b2dce093412a975f24925f3c92789bd146e0f4c4dd89b703d612fc18d919b29155d7e4dc93a12ebe3eb47d28099250a41b476f575f937225a4baf4edf937a12fc78091711d263b7cb3d575faebe4712924d24f136216b44de89b7097e07ac13581972f9e28dc1e983dd07be26bcb1592490136624412a9285334256a47d2906d2b7642b47498edf34a659eacd0c9bd136e07ac25f89af30a2026c37089bb10921d34cd096531da649749e3567bacf64d4cb385a53936e26bc04d92851dbe3a4c927845330a248bc135819734a60cf41de83632d5a271c84e8ed523c23ea276aced51da149763a6884910664974ae590969d1726ec9d58e8b21015f3ebe7961f34255aae3dc8a770f79503e4dc87db281d5f3ebe796ab1362684cc0a97c90fe21fbccac5815936e60543b0964f2d4607acca2886b2112) (q (ReplayFast.packedGroup 6 0x22543b0947d18b651a4ba4829f28fe488cad083b309565ae41b299f11dce461cb569141212610c4a6356cb9fda53ea93bd47124ee02ec89989aea4ef370c907970f137a51c493b96cd136e5ec44dc93651a6254eccbd892d0ec233dc6b7826b04a605fca3e8c5b29f644dc1258c2103ce4c84abb8bd5327256bca3c96cb30d6425c6149521264a620c9988e773086531c21f9625226626bac21c9b9054634c4bd8892d137a22543b08fa52e920aacad096b906c630d40fc8c3d188e5d2c90f9843087e10dcd2c539f9bb236dc6e39810a98f34c49078cf724ee4c84b659325266239dca909883185226e46b7984317d2487cc749150a82f505cb5c96eab0873784c218ff6aaef5b34a9d817f136e094c89b970f137a53ec4dc892d112a51c43b09a012aee10fc3308667309e42d4a638959273e5894a6f89af246e5c729cfd6cd136e54ec129817f04d6092c0f389b926ca3e94b4e939f2e824102a38d4711f3626e41d295d6a8e354ecb8789bd2efa225484f94709f3754ecb8789bd2efa225484f5471aa765c3c4de997b125a2254b6689b704d6094c0bf95292d42136c26999032efa26e41d2874f2e4a5aa4c9c95af2eca51c47cd8f1126fa12acb3796d127c6244c967946905563efcd2d83e7076e456a7dfc2ab2e520e24d2d52cf84a605fcb8789bd007a550c9ef93012d5a499c9678fbf1ed644aa7dec1cf1f79399e7338e6d137201f4a38884925c16046adb9810ad975b2c8254ff79b666092c74d6cb31d160966a29131304949deb659276b34f228445199a71fed4aa64dc807d06e24aa2a9dc9b72a764b0c44d89b12e1e26f4b669a8734025bbe21b96eeaa771d8496196cd2e1e26c444d89b92a7626dccb089bd23823aa421b96ef122e536ca40886b2a5e199c330969b23fa476c85a91372d3a4b04a6b964701ee4aca754da011379470606483a5062e69f48e0553bad9a26e44d892c3113624b4b54843b2e1e10dc4db96ef2abe5ec48988d4517a654ec6109321262207a4754826b085e065c69889bd18b655dc5f486670cc269b485a98832e6a4ea4a648fed265264a44dd8db33006585c6e18e772462487c99a94af28964cfcbfd9427209d5fee6b7964b2f3a4d1cbfd97c32f2626babfdd88f1a723534b0e8db7292e371c98e90f7263647cc6ea8dd3239661ac46287cb2ff65882791c9bb2bce1c6c79152c393624b0cb8789bd1376222c48889590c7a24b43b089050cce1984c27869529994b0e4d892c32e1e26f444a87db30f624b4a369505a3fa55da961d70f137a22544d892c30fe21fbc8fe89170eae24b448252c3a58654144db99610eae21249705505ae1e26f444a89b1125a54143f887ef23fa55daa82d2c313625c3c4de8761125a2254b9a95051ee248dcbfd5505ae1e26f444a9735136e09ac7f68761137226bca82966d223201f41b8953d00b6440cba4816103ce4912a82d70f25865ec46a289b9226234c45e9953b2d9a26f47f68895136e09ac610932118b62d8482593252162620cc948e77266a41044d8892d1ade61aca82970f137a3fb444a89b704d641044dc89af013667bc4d89a01125a4ddcb9a98d9137a3aecc28920b32e14dde84b8fa92aee4ddcb8789bd112a5cd44db922f13724d94c6c866723aa557cb6d945d244947564dc83b1137a26dcca997b724164754204840d28b246aaa82d8e72aee512c5f486672c9653247e99617311e34e46a6961d28b6370cc498dd9263a43dc98d91f31baa371c6db8db327524ee4b6d52378ec24b84435892d2aee1dd491b4f7190d63dc444a873311925414ba057938ec24b84435892d2aee1e0c91bd2f9246d53164358541211158be8f9931b21ed4b0eb8789bd25865b34064962f13622254d3e94c5213d4b0eb8789bd112a26e418b83a52d9a0324b1789b12e1e26f44db93651d86680427192c3298a5e4c88994cf29b20f0449695770cce1984a638ef1293264f2cdbc66120a15326c74942716c1575e4dc831728fd5e4e1289792a227079cb8b562f9362065cb879a0113795416b6d909aaf6326f43f388952f61609699a9824a06f40dc99f9504a65b338c6a2988f19d64cb4c00936b267258ba9a2d34926893bae98d90f6ae1f1d84b87534baf3a37849a5570fae1e13848778eeaae1f5b34b8789b104a6494c4db570f8ec25b344db81eb2e1e444c77595d709c2532281ad79d1bb247ac99b961d2c4e36dca2d8dc720695326496886b2d523f5444c94c8abaf5b344db81eb2e1e09acaeb8195336e24444dd9a01097e07ac13593e520da5d82b23c0c505c6591aa64c8972991444eb669113136e07acb87889b125a67fa889d1131376244444196cd136e07acb879722a2275b344dc89b703d65c3c25f9a012225400e8019054a85b37848f554578ec2515a7a7cdd923e569b661a90b134da3d3ace1d6db338566de0cb8199336d55762d0954c9ee316dc7b85495b0c652549fe52378cc2532491b59a7a3fa1504cd353e5832207ccaeb563590861bb4b1a50b3922e1d5c859564392b62254b6d96429dd73bacb6693e509be13843b089af0176285caae8fd5285a26c449696a9113243642d58fc8a1b34f942708761135e02ec50b95df2abb26dc25f89af20924bf4432984920da55729f2d6cd135e02ec13993e521b226da9f2d6cd135e50b44d88197033224b43b0891711fd) (ReplayFast.packedGroup 6 0x1848048849242e4e52ab8d0d524560664bcc9157135d435686a89bb352226da86ac9b521aa2564ab890d52f8a48ac86a89b303325e648ab89aeaae31d5cbe287e72ec63be4ab88f4b1cd1435686a96f6aa0f541c4d850d5936626dc86a922b03325e644d789b709c25b7c4dc89b52f4e0c8413595292d12592286ad6411d3661e2b24c8832d1a243c4248757070e67cc80893f927c2504c9d5892b14ba25844b29649235d4ac629b94ad223a15bc8fe522b936a48ac95889b2a45749244d952b1a56248ac4da92b10d1e26e478c86650cd219ac4d890d52ada26ec4db91ad20be26bcc4e806104f216b491e9878a4572254496922aa47b19944d897af246a26bc1e283210dc2033c069923d2c663ecc95f8fe70ade5084ccb97b4a0bf19ac3349a72aadb19ac334868f12b255b2958cf19256226ecd4889b6a563243c4418757125a240a8bdcff922f5638689898e0a66f44c499b59dd91fa26ccbd78fa133b94f06b7891dcacc32154446888f1f4e5d9cb305395acc64e52a21d62b28854ff65a58b5f34f24ff294fd29f2781534623394d0b1c70ef4c7159a78e9e212443585a1107666cccd399b6a24b4494958548597a62d2ca42905eb3671fc4a1356cd87725b32bbfc92d26a3245c9a854719e9a51c2777c757122e3bbaa52c17f0596017c06d94a4a6835dac9a059b7922e66dcbbf4ef79a724c14c838d4d1ded5d2e2d094369e671684799564190ce5572892d1252c814d064dc8d3122624d02c43cdd11ba646dcc358411025a621a859c7572a9a42ccaef85a70fca47f2825d04b18522d2c61e974b30a65bc482f5709855a5c2281acd4d2069536e48b889529b65e6277bd79d1e9a3bdaa1bc84922b21d5cbb19436ad8f450cb63501b935e09cc066901aa9b71d5ca6d5239a8921d5cabe536581a2407290dd32126215c0e18797029def36dc9a2d347292e4d127e5c1311f953be677c8ef70b56486a841c5ab21055b361ce839aa107169c84156ff8b4e5bfa81bcd451a724dac81b58eb81aa63aac43c12f138d4ffe8c393fe9feb58ac7fe56a196965a82b81c0452e055a864d78b5f2d4169e65a59a78aa771f44b07547b8fa221147ee8835135e5a2cc585561aac234e281bcd4d206d51c66db9470b49326bc13680d534914c9e5b089af1696512c9938d4d1a725584a3d9538ac475a344fe962314ee571acb0d29d2a7160466ec9810b2a30c5c2719950ad4354448034f299e52175aa38ce6b27cf516c9f3578999ee5e2282fd1dd20bd5b2e2fc97b4ac5f4c746ea962eaf4f036406d97a6ae1f1f9cb0755eb813645041de95eb1ffa04a4c3558aba68e62aab6cc9432db1640ec81970f137a1f6cb655903936e640ca3896a122666582a38d471136e09acc81953b02fe3fd4cdf8fa9310e640c15689b92d9a26dc135953b02fe3fd4cdf909708d24d94b8789bd2d965a5cb8482ff0612400491c99b3257e4eccb775471ae1e26f4a3889bb125a48a2c43d70f137a51c44dd888b12b226dc135953b04a605fcc4386950d265df4a7d983b2cce02ecb49590393725c3c4de94711376222c4ac89b732063edc0498371125a3a2cb8789bd2d961fbcb4b92770ec251c44dd888b12b226dca9d825302fe5c7c97394fb2db602eca6289aead4326e403e970f137a51c44dd888b12b25b344db826b2a76094c0bf80c92d425df4a9483a5310e4ea4936969731b2024c1b892a906c60d948928ec10712579ca34803d27360404b7081b91d195ad648896b4b20726e4c819137017644cc4d75137ae1e26f4a3889bb11165b2c3f887ef125a541448797232d2e5b344db936512b209aca9d825302fe53ec89b824b34a2421421b8429086210fc0f399c92eca565cb948fa52a86537c980918732025acab65d70f137a51c44dd888b2a76094c0bf96cb275149deb8789bd28e226ec44589592a76094c0bf87e72d96621ac81d70f137a51c44dd89b72d9a54ecc81874f121e5c92a38d70f137a2254a38970f137a49dca9d825302fe427cc3b94faa4ef51c493b953b13721d5cb6689b704d6094c0bf970f137a225449699612a5e4ec4049807d06e266f4b45824b1cce5a5c3f797d928fe541426084bb03f60eb41d996ad25b203bc9ef53b1a8e249dc4db970f13725ec4cb0886b137a54ec3ab952f32f624b444a825302fe4ec4b458fed207641943f79505327256bca3c909729aa0ab415197092f8e12ac2569165078e037cc4653b1ae1e26f4a3892772a7626e43ab89b72f626584a97997b125a2254b66826b04a605fca7d913704964ec4b4b87ef2a0a64e4ad79479212e0ab4b759709282e568c8b284ab095a0f1c183830904023d129d8d6cd136e54ec129817f04d6092cb8789bd29f626e4bd8889524ee4ec4bdb95a7007a017cb2282ff05fa0c04ad2973eab4f26dc0f3970f137a51c493b953b13721d5ccb0952f32f624b444a825302fe5d24b4e95a72a0a648293bd53b04a605fcb8789bd112a49dc3ed96cb213d49de93b970f137a39bc05d968b337a26ba737c9b92e1e51c4bd89277136e3edc73796cd26ca24b43b0826b2a76094c0bf947d18b644dc12595771842079c5ea8dc31f7a397ca63843f2c4a44cc4d754c7a98e47c48a491229f7b370cabb8bd52d9a26dca9d825302fe09ac12581e7184244dcb8789bd29f626e4a3897b124ee0dc47de8093125a))))) (q (q (q (ReplayFast.packedGroup 6 0x580482383d309be26cc86890a124724ba44db50d1ac02411c1e984df0e9e605c4dc8855135e4344d4889b6a08f506482394e72c1e6814432978b0fca2034405892d3356452c97b98b51195539eb0094e71b8657a426784d51a8a50643a7904721de26bc6b78de130ae36cc62d920f19ee338c5a5931f13662fa40bf900331aa4c448299331213226ccb0094e7125a0c6c3a7904721de26bc4da857b30e226dc25f809b25e646b444d83d932924ed4b1591692d1264b47d38f4b1e8e499c3fa95c32b3648cc1a0933d25b542666988e77136e4bcc8d683d92c5642648b483bd049e54848a09340a9cf50643a79047137261c46978d6f1bc25804c2b8c5b241e33dc6718b4b263e26cc5f4947d200663549889053266239dc496935117aa4c5cc34921131065dacc738dc329ce30848a854e79b66351499c96271a5e26e46718ceb311e539aaf4c74f2c0257a44db5047ac026a444db5857b17e137c3a795e9136d58064da89bb109258044dd985709be62fab00c9b10dd614dc871911cb0af615c3a6884921a226bc4dd89b731625a3406880cd2c0212fc82398be9f9b58ac139941cb0af13844da89bb30ae26cca838fcd350226bc4dd89b510924ac28efcd452262477ac2bd85713720c844dd89b7317e0634270955b1cca0f74c8789b2b17f1d3cc5f5857936e26ec4da896909c20cacaad889b30ae601c4d95419a83226d4b7f922b305649244d956ff936a5064b7f98ed136e1384bd256ff9e3249244d958eda45626d4a0c98ed0dc25bfc4dd872512d221542bd890f30523c84441973932c61f5cc7c56ffa49226caa0cd22b10aa26d42bd941913621bacb7f8f8f2155506691589b528321f6cada8f351df260a4b214f35ab6a50644db91b322ae26baadad22b283226dcada941909c226d491589b71e6a26ec19584bf285e4e349c1963f2ca150be27088550fb63cd44dd942f2ca2036406d9633325658fc8d689b2ab6b5b5cac689b2aca3507413589b29e6b1f6c25f88550af63cd4b28831b06e656d4ad189af0132528c442968522ee243cb6e84e12c6260843ab99dcad0b1f6cb4288550af63cd418d965106e612fcad18fcf2b6a26bcc8a926f110a1c9442a857b121e51bc95a97d72ade46c4c1b918d0a5a68e49769962a83326dc91594191e661f44c44958d13653ccea0c89b7245646cc79989aea83326dc4da922b097e506426f84e10eae61c4b3091d1280e5a7ccab9197245626dca0c84e123a221548675197935e09b404d98511d4a465c7d48ffd00ae39fc11d8227228a3a249ef51d1ab1a26cab30c75713761c94487966123a2582c4815419936e12fc9158855136a15ec3ab95e9137625a4392890f283247448c998f522220c6c89a833f2d0a59449849857283e56d4c8a8f7f1e6e18d44d78f570b4268e4805558dad1a1684c3c55e9897e5d8419983312d3e57a4c0c58078e4a46cc4d784e110aa26d42bd817f2a1643ecb44968d278a3c849d554e79a8a36cc4dd936b1a72592c6a694e7300e37446e988eb082a5632855c9b11dfa14dc48b90aaac171d5c487872531ea658cb9c88c32c1548ae4dc922b136e57649158f01136e5e8c4dc90ff13695766aec89baa2bb212492a85f922ba52f431a87710ede47a287fc4df136643fcb4685ad288d43fe4d9895909be21248ac90ff2cb226ca87fd50d032e5a2487f87e71df2670a87fc31b2bb212fc87f90bb33e64fe44428f731f765644a5c9a189e0326dcbd1922b13663c043ab933a9e0326cc4db8849245626e44da92490636576425f8f0109be065c9be950d303243fcb4499f327f2504a99dc84926765e84b4684df288d5d5e4d891fd2ead596678c9248af4748ac26e89b513665e8cb2c97a3136626dc4dc8321245626d48ab92492bb212fc4dd927504d6065c9df5659935e4284aac9248a20b127c88257a3a45626cc4db89b909ba26d4bd189bb2cb226bc85096a3136626bc13c86e128c601842349a1d2a9619a4d06554b936654cc9245659a45613744db89b31cf226e4bd189bb064226d4441890f2ade2124cf996592d9e4924b518fab343a552cd394e79ad1a167ca235659a88e543406c80db2d1259649fc8e78a56326c49589506a1ab26c48fe9506a45726e44da922b21aa26c43758537136e5e6425f89b1122e0c6c27094b324ea26ec9c693831e4e58fc44d87572b1e23f2bccc84921c644744dd97992db266dcba5901920295e663ab891725e6226c4968902a4eb13844d889170a6e1bac77e92750c7a222c4ac89b31f9a563c33397992d1a036406d89af2c626824a6690fd221e5832a59c4e11362245c29b86eb1dfa6a4489a94b313764df444d92750c7a3df4b5989b31f9a563c33391f7221e5e64b468fa7135e58362b7990aae4b1d3cb92511d936214dc3759275223a47f2871c56f21c542664dc8dc30636351462d8d3104da566cb15909906d6093c8a0960d2662548473b9341b1064d02b6cc7572db1435686a89b31d3626ecab889b7235a44cc4d7987933fa58aaab8ce9b137648ac4d9817f137213849c689b7235a643a74dc883121e5c8a86ac9b721aa590474d98791365435686a89b2a18b3eac2ba90c4a1ab43544da957126f248ac0bf9799135e455c86a537993621bac29b891726f240244d886eb122e454c9bc8efd222e2124d125009935e09cc1e280d50eae) (ReplayFast.packedGroup 6 0x4c94a908ceb311e5a2412a824f2662620cd3b929f26d634e4b658e77266e35348ef91231fa651c487594d1283a24b406d80d9070e644491899732f561184b1f95e31fb60a7c39c94b1255a5fd4a30937d2db64b42a38c9bd1bc26804c5f8bd51b6654e4986930528e154ae8239507136e54ac4d896751f8a026c4de89b32b1a5be4a7f92fb2cee3d9a7e2c84913621bac29b90e30b42528cae889b90c02026c1e48fc52cee09b44d9997d00c258ac08d5675a08e54ac42489b10dd614dc87189bd2a0e26dc4d785a12ba23f14a568f112cea4564bab56759366528c4dc96772cea138cb5880db22413f164de89b11f8a4d4477e8895122e249482897e0aa5726dca8390472a56517ca7296d72bfa53fcb3b8f679ece26caafec9b72b1a26caa5ad4b513795b5e82389bd2a0e26dca2f94e516c2026c1e4826d2a5635bc4248c5b19c62d2c98f8de10eae2254bb196d7136e56344d956d7a2b253fc97d96d710622f5482b8d312d2e26cc5f497eb1b864c5cc6a817f28fa0184afe931130d25d748299211310654dc73b970923425b94cf694bd2e7614b48e58fb11fed472ea5e85392246472c2ba81d129c6174a83bc9bd12b241dcca954e5aa5644ca901cde127c2480c37496cb29ca448c7fb545faa566002a7fc849137a26e42bd87db12b653fca2f9952b00344cc4d7552b936e0efc424950718b6411c4de89b32b1a09ac0bf88952a521d5cc508c212d120954127952b27c26004bbd809b01aa0184c54838509b65be408d8e830c0226e42e994b106de0dacb025801935e370ca139047136656344de889531421d5c9f089af1d0626e48988d4528fa2d2c98f8be9200630a4d3c915119c66354a9098831a625ceca2593252a6e33acd3b980131b654445af8c35336e2f54c5791ef1a72477c7e99435317e36ca741c9bd0fb666b4bf0d0cd2e6950d65a589af16be5444cf996cb22464d0c4de8de1336e4d245ea90f72a724c6c8f79434aa57138ca9554b5937252d438b984ca86b34e48f591df28694bee44a9436a8231684cf988490eae431298acb4b262a4542a95c2df288e54aca08512193720c5c91889b3032e09ac23488492ba64484a56816125f65f847888e8307e20fd4bcb598fb31e4c32a72c92d29c93ec64d783c9013609b44de89592db63e9cd2890851f62555ccfa82af1fe94fdecf989bb12b24fdc92a915d351d4956430886d33e649bc42489bb12b255bc9fb918d2d964954a5e86e90dde14b488396b328765ce2b6ad68d0b425b52a4ec5a1293a3cb2a83c849208e26f44dd895924de22143a696532772541c82389bd137622144db8f8f317e43ac4d7809b09c626cc3a688492ca609ac9379601281e508c3a689bb317e138cbb193b9110a2564b4685ab29f25b6c7d3968927f5508eb7d954f33ee21a442f98a1121e24b4a1184310aea679c8f0966b3485541e4d895070dd614dc31e97cb287a450c8df5a43a12e67d4c1988d29f1f26cc82389bd137622144ac89b704d649bcb0088491e5a0924b4497cb0e9a594c9dc8f8f34863b247d593ab1232247c29c852d1f765accab596db0c6a4e2c8428fa7012663642b792852f664b427c7c8490aea3c0c7c796daaf9721244dd89b10c7a247cae897cb27d146fe78b91beac0306640bf95069fa33f44c348c5b34fe67b45e9947d2c01675e4dd89591362675c3758f7d0ade166cc854f039e063c2cbdd543b8e3250eabc1c92d2f05675e4d889bb33ae1c6486a56cb8aea5b2a862c5370dd6598c8625047936a411ca6d88490e9a42dca0c92491365506682394db283226c4b6c957909be26d4375874d2ec644cc4d789b304e6065c7969756a833411ca6d9133135e50640c684df2d22093c12a874d109242dc4d98273261e3cb4b4b87db33ee26e44d9818d136e4e8cacd815f2b06688c84b54199b86316ca6d94190e9a411c42490b71a8a44cc5b08d6f241e33dc4da8ce316964c7c6f09a01317e2f546d9905513662fa4c6a947d31d24c44c34905324224cc4c41976b326e61dc4dc8d312262639c99a944b2c4e592cbce8c3522be623cb9e8d39315640d49b38dd11ba64c1447588e9261a3be68ee98aeb0ef1d344d992192ec644cc4d787db30ee655477c91692db63e9cb448f472b115b663a696d91dde5aa4cdb87a12bbd536e82394db136a26ccaac9248a9b7138482389b5136626dca6d96df2a1a511cb44968d24de6a2cae756df93665b7cbbf54db936e26cc2709047136a536c85089af1ef66a2c4da941913661384a6d90a1135e26dca8694472d1a411c4dd88852f69573e4dc857b10aa1f6cae785ceadbf1d3c782826b09c25c9490c89172dbe06644d8968d01b6036412496331e4e5a244dc857b10aa1f6c4ad9563276d40d6c70964b1a8a44c481a57b593765a243a7890f125a55bc8c697b50aea21acc8854db936626dc82389b52efe536c3a784e11ef64864b6f80db01b258cc79354db935e46cca6d89b09ef709ac4dc857b10aa1f6c4ad94a31ef626c48c695452a155dfec5f89bab03726c477e981aa08f26d4823977f339649244d9577f89c25dfcbd289b6aeff5dfc4dd9047301619ac3349532aeff411c4da9249136558066109146a08f411cb0089b52efe0f4c26f9817215626e2bbfd047136214dc4da86eb1092438cbbf50ab93621bac29b884921c615ec7c790aaa08f)) (q (ReplayFast.packedGroup 6 0x40ae4da97b1136e40ac4d889b3137a497c44a94371a62316c6718b4b263e26cc5f4900331aa4c448299047136e3084a9098832a6e39dc509902b1362497c6f089b9136a0efc42492b100c2026c06a96f90236563430095d0a563370c6a29131266a2d2c5e993171362245c4da86eb0a6e3bf467189af16be544495894ad262636cc2ba856f30465d9c675966334ee6604a9c91ef206e374c887912ea86f5634a1b502b936a5ec46988c5b19c62d2c98f89b317d2400cc6a931120a626dc6109521310654dc73b8c29205636cca3e817f29ba497c4da89bd314237844dc9a4d1092370c97d88490792026c82381e903ce284c4d9817f01aa51acac694a9331a59548078ecd04064f5297dcd6f0eae563497d883317aa4c5c8a8973b304a21a49135a4d9a62316c6718b4b263e26cc5f4900331aa4c448298c212a42620ca9b8e771a8a26e48989335185240ac6d9947d24be3784d3c915119d669dc6e19a4d186a3c1478496f127fa448c77b5a4d98b626cc82389b7184205fc509902b1b66370c61a94109def5e448f79036ad4317e48e55411a7fa34c46718b4b263e26cc5f4900331aa4c448299521310654dc73b8d45137244c499a947d185269e48a8973b245a4cfc67589af24be37844da90472b1a67cca08989717aa5e44b5091ef1ded625e4d98c47312e07dc0e89a4ca05726f492f892d205547d673889bd111626cc8fa9a5120ee3e84cc154dd937a26ec92f892d20554176b99905ca2d35a342d69168a4bf497c82381eb136d497e92f89b929ba26dc1e496771092411c50981e703d251a4b15923f2e7e4072a6ed4dd226626bab9fc5a12951497e4de89b513762564a6e88491372411caaf89b3110a26dc84281e703d263644bc923f2b1a497c1e4809b2e7e0abca34962b2951497e4da89bb137a22144d7890f27ed48b66a2913128955f8e4d791412fc6099cc43922ca9bb537492f501da03a574aa6ed7b1136952a68238a13203a26d404d805d023652a430094bca4bf26e492f89bb2cee411c4d98469032e26dca348a1301b6537402f91cf2002080cc30525f936a26e4823955f136e284c4de8959110a42144bc98d9136e212492f87f1223a06349df53fd97d226cc4d7951127f94c2ea3e930aaf0b3514bc25047a08e5ebc4da9559249226caaacd5591379641e69d8d452e76512cc8393051ff23f4c9f35851936e0f0c1369a4930a25f4296acb61186a2d2c98b8c2130c626dc96a991caf5f5ebc4da53e79e9a624c9f357afaf5e411cbd857afaf5e21244d886eb0a6e438c82389bd340226dccbd89af13665dbc8ac97af32f6411c4de89b72d1a16ac841884913621bac29b90e3135e1d3477e892d2a0a3bbc48b90b50f964404ae1970ca2b34564bab570da42e5c32b99cb61135e5ccccb055eb935e09b4af557afaf5e06344db997b135e026c1368b612a561d346a288492a0e411c4de89b317d25dbc6b79763296a44c46e1936b33ee53f48ac883310d2507406680d124625eacb158ff32f9a33dc9078c5b19c62d2c98f900331aa4c4482993311a6239dc99a947d031a21244de98a1112a24b4a828bd5262e61a4908988331ce512cb258fd3244e4d0ccf6988f2e7a624c6ec931d21ee4c6c8f98dd51b8e36e49b3998f26095076823952b0e9a5ebc0c689b3136e65ec4d7976f296a26f49b588492df667dc04d826d283a65d4a26970d1ffa5a248c3975d33ea4c5444a892d08625e0cce490973066418abe6cb752c264a7408297cca44f489ca5e853323954c562ba860f0ba54daea8389b732f626bcbd790472a561d340c689b32ede52d48988cf7241e316c6718b4b263e2fa480198d52622414c99889bd2ec635bca3e826d16c23514b4696d532ea5a241278c212a4230a4c41976b326e4cd49b59315186a30f29b5c5ab137a420ccaa84d12d1a370c4d789b3245e06341368d4519c633acc47936b2c963f4cb9e9893086267248f09097350a24b484185ab0e9a21244ac93b92ca6602c78b8fa734a255047a48f4725ca66ec88f5a859b6636dc6e3981122826a149995955937a6554c2654b5937a52d484194feaf5f54ac82389bd136e65ec5b0874d241e33dc6a28c5b19c62d2c98f8de134025c9490c98bf112a24b45ea97af1b6641544d98be931aa51f498b931130d2414c908933131065dacc9b94b522624cd46e19345135e026c136874d137a69241e180d528e654a418b91872d1267d4b9a882d10524a2c844873934663ee4d2d53459ade589c610932d99c633dc5a5931f20aa635498b98692422620cbb5920f2622414c998915119d6623c996936b1ba2374cb2588e911d65e748ee93452a72586c6db54b5937a26e4a5a87db213e540cc969522a6670ef4999597ba08e26f489989b732f6669c82389bd2a5644cccbd80d50b425c5469889b933e6483c67b89b718b6338c5a5931f2ef6138c6f09a01317e26cc5f48bd520ae36cca3e90af262e6354610968930d24c94a9091512d96664c9988ceb311e448cbb598e71cee4dac69c9337267e477cadb934921ee4c6c8f58dd91b865e72cd3c9b1334e5dbc4d9597ba08e26f4a1387ef3366606ca83952b208e26f4cbd8b5f0b425c544dc91311a62509c3f79697136e44cc761886b33e654443a6920f19ee351462d8ce316964c7c4d98be904d605fca3e924d34f23f44a948c2131aa) (q (ReplayFast.packedGroup 6 0x44c492f8d3118b62d2c98f904718424c844d98be920065484c4198e7289626f4b2990df17aa4c5c61489b128fa4544c478d3923be483c67b8ce32436414c9988e77266a62fc6d9933f1376378411889b50b4252fc6e1979d268e4d2487b931b23d63764b509122a30b26bc8c29a4931be026c8c390971dda5ae4cf8532d9a8a497c9078cf719c62d2c98f921b20a64cc473b933531ce512c99f8d6f22662d846e1932caca7411c4db99ed09c626f44d9965333da138c6b78d45137244c492f8d3118b62d2c98f9047136e308499089b317d2400ca90988331ce512cb25822d21d626bc1188dc322aa36ccbce89bb28fa483c67b8ce32436414c9988e77266a3f4c61484d909a2088c11a89bd08623db48f08bd5262e4544c47973d1b6e525c6e3945b2bd6685cc3556539eda26c2d0bc1cf0426685a8aac9b733da43ac2718d6f137a1d3442491552ca567b682389bd136a67b4aaf8895213d67b64de99ed2e1e26cc4db99ed137a411c7b689b117d22d2c823925f137a67b44db89b31eda2f5498b874d2ec626e46988c5b263e308499090032a42620cc73922d226235149078cf719c6486c82993311cee4cd46b7964b1fa630a48998b6128fa594c4dd8db322a2623cb9e8db71cd6525c9f8931d20b64c6c8f98dc32dd2371cbc2945b261a37446e997332a72584cc1f4f6d8e9a5d8c4968895226626bc4248537122e54147b687ef2d3a5a34ae19848aca726cca3e89bd24be24b444a89b91a62316c5a5931f18424c845f490032a42620cc73922d226235149078cf719c6486c82993311cee4cd4b258fd30e9a21244da93b922de594cb5a8c3517aa4c5c96a9863311e5cf46e198931bb2516c6e38db92f0a417498659eda08e67b4aaf8ed8b3db26f44da98a133da03544dc91311a8a34c492f920f19ee316c6718b4b263e58bc5ea905531aa4c4482993311cee4cd44d889b317d209cca3e817f1f264c5c1229869184209549089147310669fcbb58ceb311e529c4dd8db3136e40dccf689b70136411c0f481e7294e36cc4dd89b92262351492f8d3118b62d2c98f962f17aa4154c6a8be9262e26c44d9947d30d24844c4198e72896483c67b8ce32622414c9988e77266a30848a39a7f311e34e48ef8fd31a9a05fc06a8273048a09547c9831707861d34424844d245e4dc4b668dc3228224b4bce98111b8e36dc7a69305261a48c492f89b50b4252fcc8b9791186a618a918cb6134926124a9c94692462584c14f8ff32882110281bcde11b8640dc6e98dd1082a26c40bf884901aa0c5c4da8ec32d9a45047e384c1244e627c2d09a49212d529e4dc962f136226cccf6817f01aa09cc12282551f2662fc823955f24be26f418b80d50e9a26d413994a712b226dc0f481e71116243c424965302fe62849b896cd277242144969481275269444bb87f1105220b4c4f99191e060dbc3e087b734364eac84e91a7229e62d495359ed909226d46a28d3124be2d2c4d795112c5e2f545af89b1136651f462d8be933da623c69c8d4d137244c46109539261a4c147a6931f20aa6354bb695752422620cc73944b23be48cc6d98db71cd626eca4b920f19ee338c9889053266239dc99a8fd31b864d1c6e3931d28b643dc6e88dd32636104c47491f334be4da461a96c8a467497c6a28d31169626bca88962f17aa2d7c4d889b328fa316c5f499ed311e34e44dc9131263e4154c6a976d2aea4844c4198e72896477c92f874f2ca635145a589af2a222d7c4d9947d18b62fa4cf6988f1a7235346109539261a4c147a6931f20aa6354bb695752422620cc73944b241e33dc671931120a64cc473b93351fa626d48b7892d1b86645c61a98932d9237646dc8dc728b558beb17874d1092411c4db89bd136a557c91986eb0a6e18f448f895923ca5424b299535237615bca1e8f5d23fa4ada919c9bb136603544dc831707861d3404d8849208e26d43758537137a557c48b8795246614dc4248917208e26d437589bd2abe52b497890c50ade46d4d3786370cc23d4484d5233b1be6924919921728d242047f98fb91f52225484b99af1d225ae489250c58e9e245c29b89b50f2a1f2c862562f909226bc4de89b5295a15bc8da89af25e2245c4de9a6f0cc25202a2dd45b2c5d4d969b289aea4bf26dc82381eb137a497c4da955f112a427a92fd04724be08e4815525f96964c7c4d98be920066354988902b24be34c44dc89b5208e557c6718c5b142e08d482989bd3142600403089b71b86308444a95211852620ca9b8e7728ea411c8158a17136a5ec4d3e54759ade1d5c1e48ed928ea5634aae974b328667cc61a886d13622f5461e947d262e69fcb9d9202b4fb26dc81590473002285c4de9a7d1366411c815823500c2461411683c50136046c30081e703d251ac42489b9062e26c426982310446285c4da94dd2b1a52a4a5e94690a720abc80793df22ca6982c00d801208e40ac50b89bd24be69e486f89b0b4f334c45a5931f13662fa480198d52622338c62d9053135e54445af9a792aea4844c4195371cee26e482389b7184251f48a8973b266e33ac8158a17137a08c4116925f1bc226d4aaf88492f621684a5f9897226239c46e18c35292a47d4d3e97911b662f548f79411200e3c248919906a05740ac4da89b32492556482381eb136d40ae823902b03d626da7a8cf510d01) (ReplayFast.packedGroup 6 0x26f44dd8959121e2254d2593f72d12548c8fa5711ad5226cc4d8817f136e12fcb9b831b03d6212413590472e225634cfe90bb202226ec99a845b1ff6553487894d32fd639d49448045125a419ab88cc5b16964c7c5ea90552162620cc6a9311208e5cdc4d89711136605fc4db84bf063607ac424875704d630d467b9929125a483cc5f89bb1b664cd48d699352e461dfcd489047136e62fc4dd93352e461dfc4969935136212941528db3241e2d2c98f8bd520aa635498890b118b6620cc948cf702fe51f425f831b03d621243ab91311a8a09ac61a8be9262e457cc7f99371da643bc2d095f333c654a2769c9af16c23b4cb46809b2dc635bc69898c92e3e370cc7299a921d2425c9169689253a53a2d48da912ec24bcc6b790ef09aa370c1ec89af2c56026cb7190af310a5c7c61096892bd6425ca14930b17d23f2cc2997330b9a63fcc2e857b1a62616ad25c84933e6692a833d68920ce64d430085d0a02324b480854e9984262bcab08d4d2c9644c4b0e947719ee2d2ca74979d31fa5e24c2f8c492d8e3752cf1d68933c53fee7fd831b09c25c149c1963ead5326dcb9b8761125a5aa4d0a95feb3fb26dc4d7987933fa4124b15568d936e07ac3b0817f04d61f6c42295c710726a04ae1968d25be4bf2cebd26f33ad4d266e193489eef3cac7bb4e5d9cba26eaaffc9bb266b226c44a89bd03d64bca8ebc9bd23ae571a9a4d893268e4d2487b931b266a57fca165737ae6e26da7fdc3d906623feab9bd73733fe58d44dc88450ec2500cd009a9130e257148a5866128ad67fe2d385ab125a452ccff5635937258d4375857b1376220c4b489110c7a577493d93d70b4e16ac4968e96a7af26ec488888313722114b0a941527ae44344958f4112025aa43309666b16326ec4b4910cae6f5cdc4de98b11372397ca9d89b32b1a26daa9dd53b136e35146978be916962f5498b9003263e63544d989b128fa61a49888c5b31064ca4b9b89bd3162285c72f968d0b4226bc61092af34fe5a3c90f8e77137233dc99384e11ade592c7e985a70b56452cb91945722d25a240bf98852e2e133c26a95eb137215ec6e19343310243dccae93352f3a36ccd3489692bba3c5c3524e5f9cbe5c5cb9b89bd3162138426784d5142e26cc4dc88450ec254ecbea969f1faa67dc13989b102fe26dc9d184bf0136566c0af95971d1e3e747d4979f3359397eb9b89bd316213844dc88452faa26bab8bd8bf137562c64dc98b12e6e226c44189bb136226f44d9817f136e07acb8b91ad137a07acb6988450ec2578472f906eb16326dcc5889b3301a26bc4d89737137a05fc4dc9a872e2e46b4b5280d107b241bac58c9b913762fa45a58bd5262e400c4d989b128fa316cb9b89bd02fe60344d78c21255e69fcc588d2f136e6a1c96b89b71b622d2c98b9003263e6354c34931131064ca4b478d6f137a33dc90f87611f0a351473b93271b864d2a96bc9b720924e8c96b8fd9125a3a84a3d534bac4e4d2ac06c9b90b4262c442297d4b1635cdc4de89b1316226cc4d89737137215ec2d0980d28ae3c4c4db58b1935e0354c5889b69e2726f49299a912d1226ec7898f4b207d6036c0689b8ae6f26e43ed88952e6e5c8a97ed2fd23c226dc04d848709066324acb8ea51d5d4d2eb25934a9e4726ec4b488830dd63c8c886859b30395c964de890f2e4956debce95b71dd5597eab08d4cb3d33514b0e99e91ab2356cb2f9305103e697c8f652d7b3fa5e3aab0ccf72ac13bae9a493351dd566b642299ad297a5a2496b534b937636c48b7934aa5c323bc970504da09a49348af904518b649245f3581d8dd660728bdd64b22f65e74a3b8dd530bd63f6898961d28ee3514698978529ee4c149b4922d31fa5e74c2fd347285a617ac3ed20f30f9616ec3e985b23f66384951585fb0be4c6487b51fba26247ea9a5d34326954a8eb13964b2f3a56dc95193351e71400e98f900313654c766ed931ca85b376ca1651f39bb647ca908cdd926394a8e6ec92a2a273376489c53359bb250b299ccdb91b8d69de6769a76b0bf3784c2f58819bc262029a4cde126914c666f093189cef39dc99c5937b26e4cd2c34d8692421472e8e589b0a3db47b4bc459e3b3c6411ac28d851135d5b562d696d4b1d71384c7557a793fa5e9ab1ac9152c6964a69949928af174c94c944fd589c23f5277ec8651dfa5e2c7435885849e6212b1ec8492c79599e3b489b9108a599c2b8952cabbb26e44b487d92bb94386870944cb5036a04a4e9024aa771384a9d525fa94a6632aa3c9b10dd6551abf8d7f12f215cde82387872e6d500e2959402a49b49344d955a981a256a2aa3c6672a8d3f2e4d780551f95438e37585371092438a823c9b3208e26d4b51925f33da1cdc4968865217d67b682389b5249226ca823d04733da07ac4db530b93662fa49855485a90a3eeca4a59eda4be26d4823955f137a67b411682352ca643743a789b70e6e46644969473137a557c27191990fda1d3c90c892d2fee4642a39d4731012676a86ec84921b9594e4de9047136a557cb29895b0fb6654ab29c9b9226234c462d8b4b263e308499096531bc226f44d98be920065484c4190df317e26c45ea8db328fa4cb44d99653137a67b4c5f89bb21be411c11882232e4a246474f8895125a26dc3a789b9046a557c18b8385230a67b44dc88491a8a)))) (q (q (ReplayFast.packedGroup 6 0x26dab2bd937136a26cc924965709be42840cb949d0ec243ec9da95c71371595eb2b81eb136d595ec9b96572da66a2c4db56d3936a26ccb2b993709be065c4d7886b0b4226dc4dc8845326e0f4c82384bf2da641d4d3394b723f1595eb2b81eb136d595eb2b919b276b26cc4da924904e664dc0cb84df276a512406891812d220c6c82389b7209212fc04d922f220a649c94284a31d7a670422298e32315466e4dd89b5326e26cc26f9657063626dc25f919b135e065ca4e91ad0dd6692a845c9bb136a64dc26f831b097e466c8458f7d0c7a244493d88db231a1bac3b0886b125a57d446d8f772755670618d99371366065c26f9047136e412425f809b245e4414ce0909d08c2638ab2bd1ad136a26ec31e86eb326e26cc0cb84df137221142bd965712d2557c8d4949d2c2a505479f910ca1f7137c0cb89b721f609ac25f904901a24ed4d3551ada35a12fc4db51ad936264dc4d989b52492065c26f89b703d6606492990fb2d1246b44dd942933fa5404c9b89b51366492426f8197136e26eccfe92532d1260644b49a4aaa0326e418d919b349550a64da89b3249264dc26f9047136250a416a82d32a0244cc4d75429b26e26d44d9924909be26dc0cb89b128520f741ef9501321e44cc4d75429b26e26c48238453136a26cc92484df032e26dc87d91ad137607ac5f48c2116962f5482a8c352852316c9859853264a0c6c8cd925304aa5a24bd49819088244142308467213a3f6cd259924a64b26d44d99249326e137c0cb89b721f6411c4dc93250ed60b54169843b30254c966a289b51366492462d8b4b263e30849908bd520aa4c94a9098832d1e34bc90f8e77326e137c4d889b724a65a244dc857b032e60644229415137625a467b916f1b6207ac61a947d208e114c44191791b860f741ef9501321e26bc5af8d6f2a224f14c5796272f2a55849a18d4d346267a4b2593f328ee37547a7913920b665743ed92e0a35b07acc9b90471362114c0cb84df235a0f4cd458761137221142bd90752da645e416995e0aa0326dc0f590491f99604e4db81eb108a5b4caf09813209226ba8bcc9b908825b4c8bc5579b26e55e4b6d55db87ba0f7c21e9442b0ff45bc6d95937b26e26d2b9bc8450fa220d2907cd452262483ac9bd9372e6e61fc334866b2bb616b4a80587fb26e5cdc2d6963d136e64dcbd884e12e6e64dc49687612fbe61fc4dc580f9376220cc0789b90af61b8491d941527f264148be85ff2f2a2064a8f58af986a26c45ea947d315d3c6e78d87b91e4a3ca2c3fd87f3292486472e5937ae6e49244d953b583ea033412056c1855e0ab4b608fa4a6cb09b49b2548597d22d2c5e99317290a26caa03d407276a62da907d20f326d617667b985d30f95cdeb9b89b72d525ec4b20914b23663bf482383a1064213849c451b3a3662194859514b925a26dcb5497b12c8226c44d991b30eae58f42d385ab2296411c481877f2b1a62e2cc5c9bb121e220c4248757208e62e43bc87810f96662cb9c564190925aa44d989b72e6e26bc433964121c6528ca568f112166455cbd8904707420c84a949a931376561486a5641935e5aa48ab89b72f6226ccb9b89b12c8254a60bf85a133e607ac424826b208e0e8419084e12a5243ecb4497a72d9626ecd258883121e4eac52e9739235e1e248e9581db03a62c2b99d5392e665fc2b54d6a92e2226f444a88492e6e44c46a289b7136609ac61a8c5b16964c7c82389b117aa51f40bf905521624014c41952331aa4884ac69709136626dcc6a90471362548c0bf9711137a2254b9b826b2fd642ecc6c89f12e6a1f6c89989b707423b0c73883bf294a5c0cd2d95131f520abcb168e9328d2467ab84c9af16c261e41e4806101aa40646e195672e1235bc8eb975d1a622fa4bf597cd2dca4134c5791cb2d1e69dcb92998731ca36cc91696272c9656da8cfd19f1f4942ee4248757253256344d8904708b642ecc30955d21e2534c7f89289008a24b4833586187423b0cb819860b1ab26c462d8b4b263e2f5482a90b13106635498889b328fa1d5cb8889bd112a4f84c5097372262351461a89b7208e33dcc94892d241e62fcb9199351b661dfc5f4931722be63fcc9b908f16c2515cc6c97351b861f6c69894f7245a4cfc9a489af013620a41e193ff21114d266b7964b269256dcb0e8dd11ba635348dc88eb1df25582a2bc9b70eae5c444de889531424f84823892d326a5c8c3bf908f135e026c5a5931f17aa4154c6a93112162316cc419929241e3514b9b913119ee26cc4d8947d17d24c5c8af98ff326e62fc6d994572a4605fc424826b186a51948c38f15246a655469894f7245a4cfcc2881e72c0e308413589b102fe48d44d7809b16c22fa4a3e8bd5208e2d2c1b8938f21d2425c869822104aa4a74d2497331b8607dca26913f1ade558462383cb310e5e248bd5607ac0e5c7ac28c9b7135e026c5a5931f17aa4154c6a93112162620cc94920f1a8a44c467b89b128fa4c5c8af98ff326e62fc6d99047112a24b4c9a959f2c0e26bc6e18cf716962f5482a89b128fa4c5c8af931f2162620c69894f7245a26dc04d8b61125a411c0bf8d45186a5c7c1b8836d21d2425cc289689253a35bca745607862e581cb4c97492afa6122847c9bd109216844359427297a42243f785df0a825b6c84799faaa4762fc4dd53f7ab1a) (ReplayFast.packedGroup 6 0x26e493889b52cae26f4c9b8895136649240cb98d7136e61e4b119a86a4e357cc4d89657137a225449692710fe21fbca825271acae26f44da95f3136249c482399372a4e509cca88d6f16964c7c610932117a64154a9089b32492316cbc58cf731062fa498b961731fe483c4db8c351b8644cc5b094851efa613c6d99627245e1d8444a91311a8a5cd4aef897712e6217cb0c97332b866174268922d2c965e74ab09657137a22544da95f313625c64a0355619a6255846a6961d267251dcbc298111ba263148db98c7234647b2ae1d047326e549ca1399510ec2595c4de8895136a570caf989b1136649244db9133013624b413581971092438c80c930f21c25a74a82527192aa49c2c27c761125a595c4de889504d657cc4d889b51222551c482984f0cc2034402d90b5300a577a7bed657137a22545a5931f18424c84af98bd320aa5484bc58cf7310663fc9079131136226d46a289bb1b622564aa396271efa4e84a298d3130ba477aa13d5f3136a26bcb2b89bd284e1fc43f7981aa84f509c4d75527abe6595c4de89b913622114a9354539696514c9e09790b50f1f6cd439a80abe757cc4dc9937136e692c90d84d909a243acbf589aea437486cb2b89bd349626dcaf989b9136a400ccfb9083326e411c4d990eb135e56a404d84e30e9a595c4de9763030624b421b84312a0a688c3f7969d2b865cd4bd59748b3ef26d4af989b9349626dccfb921aae935d24cfa5003abe626e44da89b3249264dcd2590eb135e370c82395a9136e026c271874d1ade34c46a2913116964c7c610932117d2400ca908c5b2f16661cc41826b09a213640c1947d2436595c4de8c3517aa4c2c96a921f245a592c7e997332ac23534b0e9893112a24b421898a133ee4d1c90899c9344616ac87b909726363d3c6ea94771b6625649dc980b275262dcb6d9697104e18d47a49059211a4214c4c92e52e3e25dc98394ab1d555cce5b08c21136a2d2cb9959f7936664dc87589af09c61d34b2b89bd109267dcb7d954f013609ac26884d90306411c44a892d08626724d11909733d660ccc6c84bb11a6232c7ec8f55252a4a848c383ab2d5652c43c087cd2102175430792aaa753595c4de8885136e026c13593a92bbe570cb9a955f2db66364acf8fb32e9258acae599f4b09f1d8449689bd112a256448889050cc2613c85a92f8a6734ce49a3931d23e643dac50d657137a62844d7809b0e9a64dc0c689b9208e114c6e892272d1657ac77a81cf049e5f8c94895ef21d25a641f591cca44f2124aa78869244d4be697c969d2e6a22c49228fd91edd486ec9b9a4b136a26cc92484e31ade36c4af98d311a8a26e48988b4b263e308490d932117d2400ca908c5b310626dc26c84d121d626bcbf59929330e589c6e18b612cae26f44dd93b90e9a5d8c937826b030651f44428c35125a10c44879505339255bc5ea9215209654e490f91dfaac248b46a691df273d5fae4d9826b2fd664dccdf909708d2060c823809b2bf656cccbe95a907925d24923836704065b02d25c9b72be626e44da9937208e0634d2589b324925244b3b91ff07ae497cb34886b2ab959a64d793652cd152463a695f31a6235144dc9131136a26cc9248c5b16964c7c610932117d2400ca90978b330e33dcb2b89bd3496370cc41947d208e5244c9b818d186a26dc2298895125a51a4b2b89bd314224b444a874d1092492482382a5326e06342d0886b1e0e5574cd9942725320b543f78e5b29d6398c1ea91c32e421ce49f5953f0efe1f243c08905297a62d48669026a8d326bc5b099512b5248bc6b797632cd251a49fb8e6306320b4cd1e95052e422f54230930b25aa487c916964b1fa63f344dc8d3116964c7c99090032a42620c90f922d1a8a44c4bc599872c963f4c5ea8cf7186a26dcb2b904707560bdc8b197912ac23534b0e989320b65e148f69613253a612c7d49775291d3f367e698af2ac23534b0e989320b65e148f690c128565d448b14fcdac264a74c258fcd1f51396e823993705aa1d34229804101b60be43e68e5aa9d70634a7593d933193f361b7948ea8d351a47e653d982c24f629fbcfb32d3a3f36bd58fcca0b74d1c82d5a4b936e26cc13589b5249257cc4dc9937208e692ccdf97eb23fe425c9fb83c9214a65f4766978ea7ef26cc4db9a4b04d664dcb2b89b5031a57cc4dc93f7135d692e3b0892d2cae26f45a5931f18424c845f490032a4226d44d9924918b6620ca3e89bb110a36c44db95f3137244c46988d45326e411cbc599873496026cca895a91ade589c6e19a3f16c2498c5ea92d5243e48b4937890f2c9655bc8b791dd2c3a62bcb2f5a4b936a1d844969657137a64dc0c689af10d616844dd8959110a64dc8238453109249bcd2599f3121e4f0c52485f9301252f4980878923d1498e4de888512222414333866124c568fe435955ca4c726f44ac8885216a613c7d989bd12b22214931969d31b2567c7e6584f937a5b6cc2753a1936a15ec9d09a3eacd30f5c1ea962b29d55e3ea34978eabe726d4af99657137a22544ad966923ae16accaa5669937a64dcb3487db32a54e7eb0e916ea7b3036c06c946927b157ceb2b89b5135e26f44ad87db2be6654c3b1875d2db545bec4989bb1b6245bc9cf505ba6724c7482d91f3a63647cc6ea987f26d16a0642298d7350226bab2bd65703d6)) (q (ReplayFast.packedGroup 4 0x662cb4489b2ae6f64dcb9b89bb12223cb4b3289b5208e3fac37581eb24e2682c44199ab2a8e3c7483996bf1f5615d4a8789b52af25b12b9bc9b11e5b07acb6a9271136a26ccb44998aaccb49c4b3297b1136959964db81eb2cca26cc1399937032e137c93889b91e5a2194b9b89b924e25f7cbff5665936a599493889b90fa221144da99371366065c82384df340e5bcc4dd89692b5626bc2d08fdd303a26c473c89b6accb49c44dc89bd0faa256cb325a07a4e226e43e89047326e26bc4229a0709be26cc0cb89b51fba478cbef83d323f252dc4db992303d60e4ca234e79b26e137c0f58e79032e411cb7989b924e247fca5283dd07be6634422980ea3c749c439b993709be26cc4d789b5137215ec4dd89691106478c44189b9136a25a44968f1b136d478e4d886eb23c618f44888f2332fe65b44db955f235249ec2c085f9333621644288e790d6623547cb910a9e3764dc4d984df24e21cdc4d78871136a26e42bd81eb1cf25a2478d97e7137241f49385689ad121b84929596da4e265b483f507da0fa4aea938d271249244cc4db9937135e26cc13981972bf611a4d3d806120360f24823936532fa559c7d28e89273a425c7665133a266595c4da95f324e2411c92489b3326e11a40cb89bd112a0b34271970501b60364b9099d6a493) (q (ReplayFast.packedGroup 3 0x9acd05843d3032226c4dd89af20e626bc4da89b7326e682c21e981933e541ce8399a0b326e10f41ef83dd11365cdc4dd89b524e2411c92f94a52d464604b67890f2b0a68747d7956f287141ce4d7927110ce64dc8399271101a583ab1ed63d24e141ce839901f2d7e4724d175a0ba4e259944db81eb3416411cc9b9737137626d439b886533161bac7f589b3032e47fc488826b293a24b4441876120e6407cb5f8fd923921f0c79593a3345d662e82399372e6e26c48ff89b2ae6f26dcc9b9737087a64dccc5973707be0f744dd96d52c3e510ab6ad98b2daa60640f59665211626bacc5c9b12dab07acb6a9271136a) (ReplayFast.packedGroup 2 0x136a49c4c8189b2a4e349c4c9b89b52e6e137cbd85737ae6e26d4bd89270ae6f64dcb9b9665351626dab9bd7372cca26d4c9b89b71366682c21e981907be0f74b1e89bb1362244482399371fd6643c3329a2aae6f26dcd059937208e5cdcb32927120e663ac78c95daa0e75cdc4db99371366)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008800800a000004040002000000000000040008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008800800a000004040002000000000000040008000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800800a000004040002000000000000040008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 102, 157, 174, 182, 205, 207, 219, 231, 235, 250] 0x40008800800a000004040002000000000000040008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
