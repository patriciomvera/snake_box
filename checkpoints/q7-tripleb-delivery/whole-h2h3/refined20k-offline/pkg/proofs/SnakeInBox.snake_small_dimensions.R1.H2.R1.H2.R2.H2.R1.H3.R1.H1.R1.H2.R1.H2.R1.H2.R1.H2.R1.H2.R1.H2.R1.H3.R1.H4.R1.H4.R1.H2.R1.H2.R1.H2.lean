import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234467891)) (.fork (leaf 0xf61cc31833) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xa213c2684b)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b23544a855)) (.fork (leaf 0x101177) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xda1341680d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10e1f5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822e45b8b5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca19431845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2c45788f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2d452835) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xea1941a825)) (.fork (leaf 0x1822c456831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x10716f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12223c46889) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1d239c728e3)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722d44a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63b47586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19e32c6384f)) (.fork (leaf 0xde19c2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c632c61883)) (.fork (leaf 0xda19422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69853)) (.fork (leaf 0xf21dc39867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a3144684d)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e29c4b837) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a432849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a228448889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb355f2bc)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7)) (.fork (leaf 0x1622b44682d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac2582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14e29451883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1b235464859)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2e45a835) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3b47586b)) (.fork (leaf 0x11419b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43b859) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x104147) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1b434865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722644b889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1161a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc4b837) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da394628a5)) (.fork (leaf 0x14224446889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb155b2b4)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca1a432863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c638a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2d452835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4568a9) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d639c71863)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1a233c668cb)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1151df)) (.fork (leaf 0x15e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844f899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x2022043c871) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c66851)) (.fork (leaf 0xf61dc39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d239c71867)) (.fork (leaf 0x16625449883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431843) (leaf 0xb8569236))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5)) (.fork (leaf 0x17a2c45682d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61bc35863) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844f821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10c177) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1be344678cb)) (.fork (leaf 0x1de1bc35867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1181f5)) (.fork (leaf 0x15229c52889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec578ab)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x202304588a1)) (.fork (leaf 0xda1a432845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635469893)) (.fork (leaf 0xf21d432835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134838))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc59897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32849) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x104a07) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b448831) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10a16f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239452865)) (.fork (leaf 0x16224447889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1f63cc758e3)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219431845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a23346588d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c678af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f636c6585b)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2d452895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1bc33827) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc48831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1de39c678c7)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22844c889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x10f18d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21e434865) (leaf 0x123896))) (.fork (.fork (leaf 0x102139) (leaf 0x1da3ac668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1722d41c835)) (.fork (leaf 0x1762dc598a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e2344678cd)) (.fork (leaf 0xea1cc31853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x110a1f)) (.fork (leaf 0x1762bc5582b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb4561234)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e2644b893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x4e01c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac738af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1be3746d85b)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14227c4d88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc54831) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x128820))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718c3)) (.fork (leaf 0x15e27c4780f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1f63cc5d8b3)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1a432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x11620c05803)) (.fork (leaf 0x15e29c4782f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2344580d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x105603262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2d459893) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c437851) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea39452865)) (.fork (leaf 0x1a224446889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb255d2b8)) (leaf 0x1f62f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x118a2f)) (.fork (leaf 0x1ca1b432863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x6a054)) (.fork (leaf 0x1622bc5382f) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19623445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2f45a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13e26c4781f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf61cc3585b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c6788f)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc568ab) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11018f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1f63ac6d8cb)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023846f8d1)) (.fork (leaf 0x15e27c4888f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1de39c578a7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x20220438861) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1942a845)) (.fork (leaf 0x1e62dc59893) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16625c49883) (leaf 0x139842))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6565234)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2644a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0xe618c29833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba14426845) (leaf 0x20238460881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61b43582b) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c48821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646b859)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2cc52835) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca354668c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x108177) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc56891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1141f5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec568ab)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ca19431825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae35469853)) (.fork (leaf 0xea1cc2a835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc4782f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b232462889)) (.fork (leaf 0xf21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c456891) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0x129822))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3a472865)) (.fork (leaf 0x14224447889) (leaf 0x1378be))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1de3ac738e3)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de39c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5702e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba344668cb)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a835) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1bc33847) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1ec3986b) (leaf 0x130830))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be33c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1be35c678c7)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b432845) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba35469855)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3746688d)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21a432829) (leaf 0x123816))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3783f) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1d439853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10ea1b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1a22c448889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11a804)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x87)) (.fork (leaf 0x1da2c45682d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16629c51883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b23544c859)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722d452895) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227c4d897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43b839) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3446784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x107147) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17e2ec5b8b3)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19631c61883)) (.fork (leaf 0xd219422825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c69893)) (.fork (leaf 0xea1942a835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1171a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2dc53897) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d236464889)) (.fork (leaf 0xe21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d62b45588b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da39462865)) (.fork (leaf 0x16224446889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xb1d5c2b6)) (leaf 0x1f62f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xda19431825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6704e)) (.fork (leaf 0x1622bc5388f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x114a27)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2d44a835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da3a4728e3)) (.fork (leaf 0x10d18f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1da3ac668cb)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x19e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1b43584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x2022043c841) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda19426845)) (.fork (leaf 0x1762dc59833) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61dc39833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62ec5588b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13625c49883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619431823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa25449815) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x85)) (.fork (leaf 0x1da2c45688d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1c22844f821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10f19b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43b869) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e23c4580f) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f63ac5d8ab)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1a432825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644b889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1d432835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac2682d) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1131a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722dc59837) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b234464889)) (.fork (leaf 0xd219c32829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1be27c4781f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021f43685d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c456831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10c16f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224447889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10915f) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219431825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1dc37867) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4781f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1ec3585b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c457831) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d639c718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1322240c809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1141df)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21a432849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2022043f871) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc59893) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c718a7)) (.fork (leaf 0x13625449883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ce38c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4f01e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63746d85b)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d452835) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1be2844f89b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e434839) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c457891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba354668c5)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1d436865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d432835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44888d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21c434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x720dc1a833)) (.fork (leaf 0x1762d4598a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c436851) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16228448889) (leaf 0x138840))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb2d5e2ba)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xca18c22825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc32835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x79072)) (.fork (leaf 0x17e2c45788f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba3546685d)) (.fork (leaf 0x13623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x16a2944a835) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1f61ec3985b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de37c6784f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e4748b9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3a472865)) (.fork (leaf 0x11318f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235462895)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023846f8a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0x20220438841) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde19c27847)) (.fork (leaf 0x16a2cc52895) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c64851)) (.fork (leaf 0xee1cc29833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e460881)) (.fork (leaf 0x1622b45288d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb6d66234)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x139e47b88f105e913764438a8b11c513661bc837512be2b2c58f44d3963216bc47b88bc89a314e428244a392de128a267c3c3075613361bf838105ad0a861508949094725cc17a44999626292439a42e385c60b5a235cb130e762ef439a445f8222044c16d445d957a2abc2864377923a248416c42a1963a2514150894886e70ddc1b982d688af0b941cf437b86fa0dec16b443b9f623f021a1c3431c1110e61a18e06886f0d0c70244358686380a219c3431c0103fe07f8d1a886303fc68c442f81fe345a216c0ff1a2910ae07f8d1286630cc468644298662342a211c3311a1110761988d0688330cc46824335866a33ba20bc33519d9105619a8cea87ef0cd467443f5866a339a1f9c35f19190fc61af8c8a87df0d7c64443ed86be321a1f1c34118d50d361a68c5a87af0d3462c434f869e31321b5c34f18950cf661e836b067a30ba1e0c36b18550ede58386a2874f2c2c2ec43a5960e16ca163cb09058d0276584809c80c32c2403043a190aa287a1cfc3bb07550e6e589873b17561ce21cccb0d0082038a1b7c6b50e710d8639f869b0e29015e02b805100aa19ac40d8b1286af041c58743459c36215c70e43439bfa00046ff433f8f821f0c3e287c705ea244448a8b2a8677263c1e483ae838b0714589433599c60c3c67243319a02340c361432b99e22d7c67940ff9a1e0c7c68840f1996e03c465c400b8016332465b8cb90656002c1ad835f199203fc63e8c8d193e002c6658ca719610cae6488b57192503fe65c8cb718e62d3c63a400b86de03fc1af8c8f06b632041ab8c71069a318419a833106760cfc1a1832b00163efc7de8bf08017002c5ff432b865630321a1c343182d0cfe19f8c2486770cec61a43318662311219ac34518a503fe1af835b06820d341a78ca3194a32446498c8d18fa31fc6398c7518da316c62680ff067a0cd46168c2f185230740d08c1a81ff30f461b8c3901fe0d821b7cca719690dae1b58c190606306a1b5c33518390d8632c8b0e86bf320c18e8c8486b70d041ab8c6e86830d6c1af8341067a0cd461f8c41187230b46178c29183a067460d435f869e313a1adc34d18b90d5e1ab834f068a31421abc34d18bd0d3e623800318910d3662a830518ad0d16198834118850cc619d833118650cee19f833b18450cfe1a1833f18290d0e1a183451f7a3eec5f7434580162ff21a1c32b18150d06198833d18610cc619d833118410cee19f833b18250cfe19f83411f763ee45f6434180162fea19fc32b18110cf61988335183d0cc619d833118210cee19d833d1f723edc5f5433d80162fe219dc32b180d0cd61988c0f066a0cec7da8fb317cd0cee0058bf4866b0cac601433186620cd47db8fb517d10cd60058bf686633014195cb091801002e5828bf2801300245d1800a865300245d0800a864f00245cf800a864b00245ce800a864700245c9800a800f00245bc800a800b001459d8006863f001459c8006863b001459b80068007001459a8006800300045998002861f00045988002860b0004597800286070004596800285eb2c2c5838b2685b72c245828b2485b32c1c5858b2285af2c145848b2085ab002c57e800885a72bdc00542d195be002a167ca9f00150b364df800a859721ac00342a790d2001a152c867000d0a864318006853f2184003429d90be001a14dc85d000d0a5e42d800684f320c40014275905e000a139c82d00050996415800284c720a400142619042002a12fc6d7000d097636a800684b71b4c003424d8da2001a125c6cd000d09263658006848f1b2400342458d8e001a121c6c5000d08f63448002846f18dc003422f8c6a001a115c631000d088e3178006840b18b400341ff8c56001a0fdc629000d07e6313800683db189400341e38bf6000a0f0c5f9000507762f98006839317c400341c18bde001a0dfc5ed000d06f62f58006837717a400341b98bce001a0d8c5e5000d06b62f180068353178400341a78b46000a0d2c59f0005068e2ce80028343166c001419d8b32000a0c6c0070b2e00120c5c0070b2a00120c4c0070b2600120c3c0070b2200120b9c0070b1e00120b8c0070b1a00120b7c0030b1600020b6c0030b1200020b5c0030b0e00020b4c0030b0a00020b3c0030b0600020b2c0030b0200020b1c0090afe002a0b0c0090afa002a0afc0090af6002a0aec0090af2002a0a4c0090aee002a0a0c571001104d62b68008826715ac00441318ace0022097c54f001104b62a680088257152c00441298a920022091c5470011047e2768008823b13ac004410f89d20022080c3f30011031e1f88008816b0fbc00440b385aa0012058c2d3000902be1688004815b0b3400240ab853a0002054c1730009029e0b88004814b05bc00240a182da001204cc16b0009024e0b4800480ff059c002407b82c6001203bc12f000101d6096800080e702d4002407181660012037c0b1000901b6057800480d702b4002406981560012033c0a900090196053800480bf0294002405d80ee0012022c0730009010e03780048057019c002402980560002013c029000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x16921b7cb130e7e0dba3cbcb1308d61a1c3a182f48e4f1c9c61d43ef87de3302290c5211f111e562908f868eaf0fbc66147118e22319a36dc6db18ed01760ea8757162500ee58c803b00ba0c4a3c8cb1d1086267c4a247338e662c4a3c6c8bb16311e2e1098b61042d1e1e58e83c307922c64421894c8eff3db45478f6e8ecf39c41a88e728ec736943e48da68ec33b0c4ba8ec48ebf36943e78da68ea72c6418880af06251d463aa81e505ea001416d474f9bc60a4c6f0472f9b6636946d38b768e5339c447c8e728b9f0ea45a983b286332c340718b5101c10c5658c8319167e0c5202dc05b0b9e2c3a367c4e70d9e0bd237bc157101a2c4a377c3af17060ea2375c97112da2caa268c4d1163d1b9658680eb167e039a2cac4cb02f612521f8c87d0b5622e21f1c6e50dd60b62149cb1707c60a4c40b8b1287c7206458743db87b20f6c58783938c3e19aa1afc595163d0d6e58986bf0c150d065898a8d09f10cd60a5860e86630e4c4ba8b1c86571be437d82d881ff0c0c2d240f18dee1bbc16c40ef963221cc53788c081971adc3e187b680170cac39480ff06620d3467f833507e20f8c005834106b60d7c66f8ccd19c2324465380ef1922333463180cb161903be6358c7f01e2324c6488ccf199a31cc63a80ef0c962c3a078cc8d18f6322c6508cb101e233121f1c3e31936329c65743f1994e0fc46588cc700163382394c6fd1a510cae69e8d3b0e5234ac1958d2c8e530d3467d84290862105e37e8d26869b105c39483ef198e0d341f88cb28e5333741f78cc1196e32e466d8ccf16b233321f7c34d194e32ba1a7c33d192d0d3619e83e319390cf61f787290e5e0d341a7872706791cbe3888c688e531b6c63c47278e4e2c3c61b85cf18711c9e61b805b18711c966f780071be11c8671480051c551c7e71b871f1c6e0ba471c471f963221dc71c471d8e3a2c3c77e83df1dfd1c7677e89b31dfd14b67b284b31ecd14862968f850a423e0a296c52d163d1c6e7d083291f450fce7d480091f550fc61f18ca107e61b6c1ad8c7c87c70fc438d871107c51c6e36d8c7a8e23318c586808d18c91bf668e8b170dfa347a384c6bf101a1eea36dcc730c4631d236bce6b1cfe3a047388e731cca2e2c72d46d585ea1b4e18e82da8da31ad439b46cf907a2302366c99d13362caa365c7c50f86139a364c90516551b1e47188ed0b7e1b0417a88fd16551b0647d86c08d8b2904514446f9e9611bc7a646c192020bd2354ca7114c91a9e32a86968d4b21cc5378a648d4713e416c46979106221c1d5468b96261cd434381dd05e908be58781ff045e19b2344c6850fba15c2343cb130c16091439a46858fbe1f8c273468186e20d9c16d467f9626206c35c860a8cf701cc03782108a17142c58f4669961e1904331c8130cd519764e689cf05b1195e3888b108cab21cc1e18b188ca7079c0f482d68ca3117c01c80e48c9321544b44647807a2c42322c1e900f9190e440888505b118f605e8b0e80b7174402d8b1288cb119423382da8c6f104c20882d68937126c2528b288c6b26cc5874633963a25245e8894a83f32c3c33781f90cd518c64a28b1c8ac725a42b1895e8c5f095416d462d8116038a315ca950c1518a67a58a351e99189e4c4898b05e9189658e82f50c06128c4a546218e9e2caa307c21116920852259c4b314ee2c62305c731162517fe18f84670286077c0ba45fd8ec61d7c59545fb8ec21d9c595452d9f063e142968ab1163917e64c2897f05e917de3ea8b2a8beb28dc51d8b2a805f00bc58645f393ae275416c45f19ab235ba12ccda504b2369a2f7c6130f7117b642985eb92d22ebc4b1410b82162c3a2f4cb170dba1fe22f3c94d163917961ff854c8bc7215454a85508b2f0fec2cb45e192d22ec44b3447588ea2ca22efca2317aa289a2edc6970d1917667ba83251eed158e0ff85628baf0ffc28745d59e963d345208a4305e90436587828b0219174e0868b0e8b9b0bd441e894c820f2c3c5a681068b8f1b8453245b39d2a3aaa2c1c6e1152621cc2c145a79e160c8c786459b9f1e166a2d1c51f0a1116865c7850c8b3f0ffc283459d925224c41d445798af23e622cdc5791f2d0e261c48b1c8b330fec2c445978a3a143a2cac50f16e214122c9c671174e19ca2c8c7c30f79163e588871104961c3a2c6c76f0d19162e291850a8b132c7c29c854c8aef2b4c2bb4389870e2df41c445878dba201c2c2c7410e71160e5f28a648b031d043a28b2a8aff3d2c2348f4c8a5b3e0c2968f848afb23b45d588ea8af72c6445c8bd9116d15e67c983271f2915de35f87b28ae724bc2b9409f846e0bd200cc019013d15ce49682d88397072c589457191e623d459545478a8e2c62163c857058d15be11782f48adb2c443878bc10e1915ae42788e28acf110c5be84448a9b2c7c0f5854c8ac70b2c17a455191ca2f64471454f95d62c5a150c2a11639153628f850c8a970c9c2a845498a122c7a2a3c86f106e22e204ec6230139150617a84e7109223aa047c08f0c162c7229ec43f088e028423282da85c70bac17144c5898613143984503962216bc3a187168a03257c14d896489ff2b3c3d944fd8d7a0b6227dc7590ebe128a27ccb130d761cc2279c30f0d2a1b9434644f190a6257a277c96717ae2592276c971158e2582275c7db09cd13a64738bd511d5) (ReplayFast.packedGroup 6 0x36ac6e347218b1a365238ecd7f1b291c6e6bf8d9a8acb15946b743f587ea352a37ecd311a951b561fa8d448d5734c46a246518d5619444158f208d571c7479646518ca210dc4148ef48ca310cc4138ede886710cc4128eca886710cc4118eb4886710cc4108ea08867108c40f8e8e88470fb43a78e7887db0d143908e62868b0d141f684230866384a1a2c3451c990fb632883ed10323762328c5dd102e370a2eec5d9102a36b22ecc58d0f0e365a2c6c58d0e6236022c6c5650e4e35c22b2c42b0dfa356a215c3f50856351a1fac41907ea34ca296c01f003a2c3405e865087cb26bc1f2437186e223fc48483670da9138e3a681df0ea1138637689c9061e1aec34c858c87d32074355429595ea1772051c2950145018e14a806287cf0fa41f343c189c61382164c56505910cf619e8cbd07821c6c66a4419867a10642ec8cbe8a4314b4290482f905e1482447cf491eb122367a38f5891173d247ab48899e8e3d5a443cf271e7121fe7938f3690f73ba436d486d9d823b5a435cebf1dad21a67608ed490cf3afc76a48659d2a3ab2431ce971d5521867368e8290bf39bc741485d9cde3a1242dc4351cad0d0e6e6834290b3373c1a148479b4636da41fcda11b6d20d66d18db8906735dc6c544319af23632005c00b1acd10a60058d64867b10a419e8c988853325465643f39f360fca20bcf9b1f3d02fe05f8d4e87af02fc6a6400b817e002c6a8434d87ae34d205fc833082e10c421480bf069a33f2419c3d71a7120c61eb8d3687e73e741f945799f2215e2290cf810a411e567bf87948a5b3d8c296482f9ec214b2388cf5f0e2120b67ae87108e3b20ac78e46db9df61b6a21ccef90871169e77b85a70e3a3c122d3c5a71e2520ae414882b1de21c74780482b8b4e3c3a414cedb104f3b1c412ceb110473a74410ce8b103f39d43a7ce5f0e430d1472444359c3210d2217ce17085d10b670a842c8e3f3844211434588661c7c3908e0f068a387a390c7211c591c7e38f8e3a8687377c1a1441d9bba10721fbcddb07ed1c966eb83ec8867206421987251baa1d3c6f247258e4a37ca40ccdbf102f36a440acd930f0f35f4398cd6d0e4f355c37ecd4308570fd4697441999a60f021fac71b0dfa10ac20c8cf519a20fd237ec6fd1a411c6e65d85d9992a32a21b5cc2906d510ee613836a87e710ec1f9871b1f4d0fce1f98fae887710ec2ec871b1f4917661f98fac8a5b17647b9852d1ed517662ec8f7a8e231c447b8852d1ed11c462ec8f788db71b6c38e8f088db7169c78b443988721c7478344398b4e3c5221bc4370e3a3c0a21bc5a71e2110d621a8437068a389a21bc7211c6910d638f8e42885f10bc21a83451c4910d63908e32885f1c7c720442d885a10bc1a28e22885f1c84718442d8e3e38fa211c423085a0d14710442d8e4238ba211c71f1c790d0e1a184230e9e37b2211c7251bf5107621c841d0e9e37aa20ec7251bf10fde21b83f70e9e37a21fbc7251bed0fb621a83ed0e9e379a1f6c7251be90f5e1eb842f017e33e421143d78dfa34921e0c3c1085a10741fb8cf687831bf4691436b87da1b6c38883d706d60f0439346c9807e2c32363ceef078a3bb2324c7c10f8a1f1c3e186c710960bd42df88e70d821b22310c97112da1884251453b8a761922322c305012e191209bc30f0302055409b46c590961b12368c3bf0f0d180618286030c01181e18286070c0118d6589873f0da101f6182808300f90f7e39883df0c691cc64c683ae87fb0c3c1fe813d026d18ae18280b9012e01f22e8c04f1626174431545d7963e14742eb45db861e176a286c9a5135e26b431e83b080a7013c589805315261cc21b0c361162106563a681df199e333433e875102422c320c9cb1103262d6c0ca4509963e14345c88508820f041c08545878b0e2c4a05bc31d016d1cd639a8b128e771cec58948098a1a2c7a282c505163d143e2878b1e800f001c41347378e6e2c4a39cc73916251c5e38b8b10870b0e1458e47f9800220ca192c32515450c9e1938ae08ad300144364329865215a2073c0e7161918e618e86388fd3252c58e47e3928e2c7204dc6231612026a151c00105451f7e4a48b1c86470c8c4e047dd91822c623edc8bf16311f561878136870f0e1c58e438b87162c7236cc31f0db11f3e182807c81c3038458640eb81d62c32071c0e3161903960728b0c81d303a4586431186222c62016c303005905d618f8174838f071c589419983322c423d8c193162101e60018078831f063c5884757832a2c420cbc19716211a36187868c8533001c14c4317862e2c62189c31316311c4e3898b108e1b1c3458847158e2a2c42387c8b7163119d63878b108ce722e458c4671917a2c62337caa9163d04160828b0e8207040c58745078a0e2c7a336c671161d19ae18286008b6319d458745758cd62c3a20ac673161d0fbe3368b0e869f1fe458b40418cde2c3a004c0090ae900fe020803f163216c458840bf882a02fc66b8cd9199e33346538b0d023232dc65e8cab069e32440628c92817f0fbc65b8757161a329c655834f192202fc64947a99d8617e4762419183222c42177c2ef05ee0b5a3d3c3c913320eb23d2c7650945054e5898153039a072a3cfcaef15da0ea23cecb0f0516013c081479b9aa61d1c6aa479988060b5a084c109161d169618188750b92))) (q (q (ReplayFast.packedGroup 6 0x3a25c3c08904aa085a5c2c147170918b6586803d079618b257ec52b15f92e1601e84b103352e0e3b38e651c8a393a5c0c7b517921eca5bfc9af07be0ecc060881e8cf3203c3bb867896fb21bc43a82d896f30ecc4da82ed125d2d962af8b1f15d62c5a214c87314c9015e02b802c80172b842148b791a7e2dd45b2800a96f30f5c0054b7583aa34aa53ccf1913b23c6a539c36b161929ae5358a7916391b1e58686c714e62c625b2c34d017d25364a68b1c853f2c642d583f1053e1e325b1c4c109292d7e2e188ee96b300c40714b578f3634b25a7cb11006212843a6c1470321011e58986b30e9a1ce2017c047005e00b25a6c8f7131d2d2e667811919990a5e152829712c1272e4e58b1296830b642f986bd09e52cfe0288b3696772b3c56c850e96730a9414b8968966f00c40164b35836207041f74b338d2a19d24c0c1a1033a15d2336c66d035a15d2309c61313012cc65898a930b9603c44814b2f89861252560ca6f158104c6220843f02621182596c85514552c9e54985cb11c52c963c6829f0ce50b0e16182a29647214416c4b21848e1cca58dc5130a211cee589873f0d661cea58ac0a705b52c2e589873f0d660e6a50ccb1909ce2862584c9c50cdd2b365668126960f2a5c473436196221cfc34d8361174a1c5a582c49716512c0e39f82f493e3257c4f8896903fe0bd2580c61f12bd2bfe7a2888f13723d4c7aa857f1e763cfa57ec08b15512bee10281ed07dd076e6a981db1aa92be66d287d31b4d2bde3cd8d410d5517be27386cb0bdd19e630c87b2867b329c19e443b8cf215c21b5c43b007e0daa57ace4f1cc91d766a9875d1aa907566a981d51aa92bce58882db039a00dc3e8498791ee261a572c4a30bd613bc4268ae495df128c2f54ae58c2a0bd2570ccf3029633c256fcb130d6a289c12e873895bb25cc30a896495b73cbc79f4ac38fae0bd215dcb1d056e2c1415d4ac194ea12cc5518b10946328c45894abd882e0fca50dcb1306b61afc50d4ab79af6360a558cb130d661ce412d87bc955f2c4c35987bb04b61ce2554c147041d2a9e47b898a87c70f8c3474aa59b4a1f5c6d346279d86189c7624aa3828e1112550c7b9048e1eca49fc93f0fb908ae2f3822b0c612a7e41b87f889ab13545894a9d85e60bb416b4a9b812a02da547c8e717a623a2543c5bf11cd160e53a8582950b354c3a68d5494f3382c15c8e0c94ef0abc16b4a739dda0f3c7774a6b9c160adc70644638c2e259411b87b888c3118c2304a4f92d207fc4af4a45908627ba51dc61705e91a3e347868c94631afc546835b143706c439c4a0f8f82283a50cc2f50d9e20f45d287da824f1f0c48b408f811e038a090cccf199a048409382da94271a3416c4a118c0a1f8a507c7c71655281e75d8ed094073b4477249fd830e05c40dc868a93f7015445842c5858a0a8a0ddc1bb03520fba4f8c84912d20a9447649ed93ca27ae251896493d3139c17a89e7909223b24f2cbb10c2e256a4f1c3bf0755278633a81bd0e2927465db865693972a341ad49c19e6626fe7a18f52937b0f642e749bb90aa2a2c476433186620b6a4dcc82f105a15e43ca84170b360fca230c461165107260dc81c907dd20e64278839139a1fe24dbc7c505e926d61d78b85075526ce6c18d98930f261c5e9898e93172c642d7898a931f170454988e8931729d44c4c78d179e19c24c3c5c11526239a4c2c6050cd515be2e585e28a032c3c30f89650a0215bc33649818f8a1ee24bec5ab05b125763e286170f71256658789ad12b1256e25182f5109225a24accb0f0c3e172c2ba49558b5e1e340ee865692a716a407f49518d661f0c3dd494f963229bc42181bf8ce606fc3ee45cd963a0a8425186090b99253625182f5107a1fa24a5c5230a0d25262508594928f186c33544b9897212524a2cb1d05ea128c30487e892871afc30f8ad30f6524f658e8abb0f2124e63ff85e8925f030406182d69257070438649299632129c01e8310924b0b6448380fe923307dc0fa881e922f1adc3dd47d196221ec45ae81988f97139c3e887ca922707cc0f7881e92232c4c54a835a921f2c442538147121e05fc0c8490f9622129c0a382ad120a0642483c6f10dda0b62482c17d05ad240e47188e7052e1a2a480c6e70dc60b62477c5ab01fd236e018862c91a304ec462c1570fa9225e58680c1112d230609d88bf82ee1f5218bc31316f60c5a45ec6e30bb5164635b859091770bd4273884b11d922e64e389c905b11b3e3678b18916f184c3e288b58f7a2efc3dc48b3946228cc17a460d8c1a18023ccc2e50186208a200c4010f3118b6586827b0c590a36142828d165122c601880c302f200b22cbc597163d22be58f852303e6142a44dcb1f0a3e07bc2834897961a09ec04180e2912b04f420381f5112705543ea440d881e103416b4891962212c40a38845831e2d9c0c841cd839a074416d482b81160e12414cb19056a12c418848278a3a1442412cb1104f604ec0c848238066060c01648218c7619aa1e7c3cf133e2c7240fc2f905f60b5a3e5c5710f96139a40ec9d11033213c3fc41f183e204ec107427984ca09e450f42b7856e211458c4817961a03ac5a580e4886f3c7c7798436902b3a7c75c47879d3e3aca3a8ce771d190d161a28e608e9f392c73047259c96399a38fc7250e3d1cc66d58dc08e4f) (ReplayFast.packedGroup 6 0x34fc35543c5878a2c62624c2dd1891315e58980f10c15315658985cb16ed314e5468b030dc21cf2628c9a7189f26bc1d64c4d8d7e2a3450f4c4b89460bd4426896898930eec1d94b779626206c1ad48479b4a09ac6d34835908e20d46d28da71b3a2ddc6c74c2d8abe2c7a599c52f15561f62443cb3716220c0c01682d9007e2cca43fcc2d163d1b1e36388868db71b6c443442d8db621fa1fbc3f708590f5e1eb8d60979b02fc6b14887979a221a21acbcd1e6910be2178a6b086a3962619c42f1ca92a662178e5288733b9c21c44d595321352140c28116190b0e00a82c28ff305b43fc4b8d82da30ca415cb1d0a5620aa5c2c27b17092cfe05d8b3e8b5b2c342d585ad171a2c4254fc86f153d20e643c8838925b24e458b481d925a2072468c7710c0a2082411c17711a10bae175882287e30fc458c4abf8a5e2afa5a0c16f168130960278c248dab23fc34089090da91b7e2d586de800711e400148c5881623123efc7df16392da65b48b129313262458c46958ede1a54371868c862f0c5c58c46fd90621bf2623cb0f012a0422622cb0f1359310e15182d698832c7c31b850687d718dc151406380c60faa61fc84316312c2658f891f15962c22501ca031e6530f67728438987727644e985069873248430d84ee81d32c3401980e8858710341614c378d321a3261ac9d3163d30ce0b4891d10a61fe2598cb13164e213c59847378e861cda618c051021530be4268a3105e930b628387cf185130ae5a082d89853101420382d6876b0f641da4b4182d6059c3b58b40818b03145864b43961e04245a1810a984f1b1c43f4c25817605e459b4c2388562f542f881d51a7d0e561ca876116392d165878109168a174a610c05f00ce084a5e8cecd0b4f2f4477085a68bf7354c2fd8d5480e301bc039821280d701ac038821296071d0c58141d983b20a623d2cd531aaa1d743d24c1f8eee1dd416c4c1d84ba0bd254dc0230042006c3178a9a872b3b0c1ca8ec49837008c0108121161930664078b0e94072f3475d8a0308711fe632e883b0ff1305e3948b18971739c45c58e72982b172c47349e7934a279a26ec85509b9304e08c8b0c9823185c3eb8bb78f722eec3db43a195160e8243bcbb716190ba61748877163101b6107806d0429303e6c787631b3236ba20ccb0d194e10624e0cbcd1381303601b81d10335302e15881cc9537117c54d462f84a618ba070cb0d007a09ec070451186ea148c2884bc596261ad454a8733178a1cda46dcb0d077e2c3406188da98132c4c39f86b30e711f6658f853903d614223bec66d1542140227fc61d0efa13fa3afcda51b4e1d7c3ec8b2a960b1274582472f9b6a1cbc6c78d988b27164c5874c0795f22a9417a46df8dbe169223ac13b033511be7a58f4d08de11d23f0cda50fc2369a04fcaa10f72027c4b14c0592ea152a05cc0b901760b5a001c47705b62904001403b8ea600ec16d4c039da23d4c7728f4308722d465e68f3296732ce42be410582062d440824c018c46257a462c18111892ffe3a3846a97fb203c3d94bbd94522ef4511404b8096041a046c08d16192fee025810a807300e45a4400380060bd25fcc8530ff12fde4d7896897eb04ec5f9c27b041d2fc609f843e97df21344b14bed8dba1c52032c35700ca040a5f5ce5b1cf639f43948e470e9d253e58c884314de1f744a782a505e9079624b84b883bf354c6aa81df03ca0b6a5f4c19101261ec204cc20f0132084a020c5cb00812f9e08a81171651054609c81510fa92bfe58886a114e219d22cfcb1f0a3a167a53cc07100d60832457cb1f14f2104c457863694f32c7c29188090a1e07bc1bd48af86f622ba20cc33d08322d2c65b49b986e6278a373c63f0dce1714477477f8a460e1236ac31f05e915963bf8afe86d72b8469f8b0d06d6329c36a8b130be22d5c2b2434d95c235045898b111a5a07541a68d491ab921ee3bf89b88d8f1b1c43d443794f21b1c21b465195c229e43638a7314d619447a045a78d8e169a418cae110611c7e535871e885b29ac21645dd95c229cc2ee8dc6885f29ac217485b94d6216a1ebcae107ad2f96570834c87eb29cc57083f4817f2b8405f43ed95c229ac53983ec868b29cc5708a6b06891c865708a730e4117665708a730bb1108e5398ae114d6108c7464bdd94e62b8436a4bd994e62b842ee8dc097ab2b84539856488572b84539842a88332b845398418867b2b84539833c8b1b2b84539858d1b3520ce00588328863002c218482f8efe20ba290c77f0a411c463bf8710905b1dfc416488794f2221a43fca7910fd10e636384388db71b1c77586da97a329e47914bcd94f23c9215ccb0d017a0ee407342b7856e0ae458e4bc9961a044c01b80ea82b305643ea40438322010c0cb47e594ce29b459547e18fca1f8417a4bc189263d6a5dcc2f51166212c51242798eea1ddc589880d0d7e09e416c8907034e0d6a5dbc0e9167a039a54fc851153d1f7e3f18bcf0fbd2c265558b08975f2c3c05e810896d3071c5b481ca91232c4401e827b11212eae73883711ce52e8e58683c30066038a5d0cb1900660c5a5cfc5cb152a238a5cecda504de369a5c9c2e105ce0b5a4fec61712c5263e5898a9313fa263a1c4cb1d077e0e225c7ca7315c210ac2f885650f3635025c6c27b01c518c6045808d0c612d2658680e51692)) (q (ReplayFast.packedGroup 6 0x349e0238c09032d347618e82f49643096c5904b319626172c4d681f9166134664d688550c862e7a679cd1d05e92c6e2998b1a868b0d143a84c919a320b6263fc8e9175223b2611c8ff05e9297e42a8a5e979b21545704a5f99162b4c6268a5f18fe17ca47ec7c50f86283c47e82f495c326b455ec61f15a6257a3caceb7187a3b345a885a71e863cbc7a98f3f0a423d3c2bc8711157a166e3ca859a94e72c7c2898533101129ae28985171651218e2978abb087d1cbe4298c4c8833324420c437986f21cbc43144358e5e10d221bccf31922308a219c379192233cc5e6843714d629cc57084331db90d0e1bc872f06851596397856486d73244679836a971f33cc6488b8e90f71cbc43d465186f233cc6488bcd0ca11d461bc87508bbb324467985dc90cb0de443245b386f216ca1facc9107e90d166488cf306891c866488cf30e4117666488cf30bb12f766488bdc97b332446798bd897ab32446798bd488573244215433d99220cf22f8ccf30be116366798c910b1920ce6798832801733cc0058d771b1915e639785788b371cbc2cd4d2586f23a42691ccf31ae934866798d729a3f0de47494449828e147c2244d1d909622ec5d488e89a3726b42df89e89a3317cc35e8a1e9a2f26b42e288e29a2b170446788d309461782689cad31386215451444eb8d1213ac2b84b73963e143c5b985069a132b544af4589963e121423e8487151616242f281470a3e341c56a8449138621546844d119626204c2e18c5696ab0eac5aa83b29a1f1ad45198bd6936f1f0c4db4d0d827a1f52685cad31899342651a8a28806b00d464e4d07828e147c21f411b850e046c6234929935a2c9a0a7c14f0fa904b621f812d08850fb658c83c312510d46679837919220fb43a88cf706a134166798c911af6176439385dd1a0709646c74d01997e24b23aacb130b7a1d546504cff9b6235ec38e4cfd8966064267dc5cb03f2240a67cc5b712a5326639383f6935312c40c844d5961e135426084c3162626a42e58883102607e464c4cf79cb62e2a397cf8b15aa3e321bcce8706f23a1c4918e8886f32c741bc8e88886333cc6ba843084df367c397426b84de09ac16d4cf5817a173c35389af11d9224e09e889299e735a43bd8d6a99e32c7c28e83750a0d1dee58b877a8b3f2c7c2ae83750b3d33be0b385c919ad330658f8cc10a092d862238b61088533b61e78b18808b011416d4cab9d9a32aa675c3c319b533a65a88f428b8f29d42e3490582fe2412673c74f19cb1cc438f4ce38b9223a2670c84b11d1337e28f82149713051c5c44bbd87fe147c5514b8984f62e1a1d8c3b117120eba165c84d177a0b2c2f54cdd87b202f41d64cdb87b202f41d84cd999222c3c65c8b4b0855335e3218a8e99ab0e0c1d44cd3827e04da649c419192332440628c9299a32a647344ccb8a3a0ffc2cf8b730a1d33265f38106954712845514cc7877e02f41d74cc58aba167a661c87910fa0b62633c14718cd33065ca850a997f1dbc3b882d8997b0dc42be4cbb8df21a325ebca2517ae289a65acb0f162616f41a0846b05b2186c59a4223844618ca659c181030613321e9c3d307720eb2658c17f02fa13324a1c81b128532be58f84090fb12706586811313811a0673886811ce532b61fb8daf1b891b5673886d51ce532ae2d38f2e9953182417a4ca58d7e28aa20ec13d087d01be1c2806f07150fde5e683f686872f3441a8d9f068636cc42d8dc910c210742d98a9910ce39a46138e7f11123a4c62e887a8e3f2f3438f4ca3979a107242ccbcd10b1108e5e6834287db2f341f64345979a0d121a8cbcd08450c4e1a8831299431bcc4098734960f130458346298802127c24a44359e7610d47a18565111e3cbc43d8f290c523d4a64fc87316320dd41dd8696993b0324027802c99372b641d046ad8d5a1a34125873c993326a448145198a320ca24e0cb0d006e205a431ce4f1cd61b5c42e8e9310c63a9c4338ebb184e3b444448c3d138221ea64bc16f02d62c4c2e58c56992b05142338444956f36cc3978763156d323e58c84e70d9e16bc4c447379626170439b4c8d95b214e45104c8b95a618744af4c8996261ad43a48738990f2ac45d88aae8ecb354c3b28d54990b2c4c2e588130d0d320e73889091ce530764f08c1d0e2925664ac881b161d320628d832898ff17244714be1943e2f8451049398ed22c5c4068bb5127131f62e0890911c931ee40d86bf0f7d31ae5928b02974b3d2c7a68a4318d51c5e38b8ba50e29256e56e895a90071ff44018b2a98f317043a1873498ef001417a4c75811203b2625c4a31896185c2774c738c3615d254dc08915352dde2e18b7698e3095c1288b28968b02545a246018c22180236cc69b0f861cfc36c4c6f901a2c5a636c6bd0d192f366e982811ba102fe5e680bf16da352205fc0bf1ac12db66a98d551a822db469f4c6b9e96000c7a64c698aba19f61ba89e2881719f434182f482b3079c205815898cf022c13d820f16df2dbc1064199962200fc13d819898cb187c3be4c638c3e19b257fcb110ffe2bfa630c17f167d17962f28b1e97bf18ec31f82d883a7074c0e78b2892bf257c5ef8960816f26bc4d283b280e3265417483aa80d701ac0388c21016d317e6ae879b18b131767538f5318b73aec7a18ed1187a2d4262ccd2d0dfa2c446ae8d5f03aa) (ReplayFast.packedGroup 6 0x286c569873909ca2c3c05e85e307920f0c58c885510e61cd44fe8a21149a097436740c7818e2c5c5758588818f2c4c58b880d16220784586811f1626037c6b980c7162e1bcc0f88aeb0ffe2a2c588836f14ea122c6348b13090a11f424684870a660a1c4398987064226bc4d087a70b9a2ad43d0871513562ae42c041f1962e2c4c3798a8b16220dbc0f08b0d023e2d2c20c88311a7e352462f8d2101be32e41b58d851a56329c3cd858d017e10c46918d89106a36ec211826f1b92328c2178d730916031c6348e991db23cec242847d091a121c6bd82590bb236bc39887270e3e0fdc7288c330dae39ac68f885d10ca0b2c0f8805b06b50b2e165885510e6274c4e189871efa3ca45b084a30a3e15343ca8ad50a0e10fc29d8f4d12c6051409f89af08ee27dc31184cd08be1744085432189460c82143cb130972131c1e98cdd07b20f1c6388be71652041c143827700b62ffc14c42cb9626215468541f18972131c1e98cdd07b20f1c0838c7101ba2f9c06c8515042507865898b0d023e031c58c83c30bc5037e08f8b0d1ae6122c0638b1716261bcc242847d091a121c545881303c2117425c84c707a633741ec83c70752037c58988130de62a2c1b781f106b5037e5888b3f099a037c52e8a5e81bf2c4413d8c710276209406f821683c32c4c586847d0916121c5458b19062a0fb46bb83c3162200cc1d68cdd06de133c4d7830f10aa346463e81e083e316f432f86671ab507862518c38823f031c58b8b130de635cc586848508fa122c2438a8b161e0f9c409834b023e18ec31f8d070be62c4c687876703e20d0208fc34b16262c5c58788131516121c245847d161a031c1f38d7318d21bcc242848d023e2bac5308a5d1afe1e0c0f084cd06062cdc02d84f90c6507866bf8b0f16260b2c1d4411f8ada35cc5458487091612145868b1716261bcc587881308fa031c1f38aeb023e0dfc1c0834b18d2123468389c303c2341c69486c317ae28d422441e185ae2cdc02d8ca109f207822b6c34b090e122c6b98b13018e2a2c23e8b0d07ce2c5c242848d04f6341c4e18d0f15d62d3c5898b0f1026122c63486f3090a11f4246848715161c1458985bd0b86128c2b6827b16260c3c694813b1a6e1d9c3618b87032e1f7c39c860309c515b626683ab0ada141a382c60b0d8634a426687548c670b64306c61b11a115b629786d086972c5c5898b11161e2a2c2438aeb0de6204c1b7848506962c4c58785ca869732843a1854d15b2256a0f8c5bd0cb2196c6ad41e195160dbc589874309460c0c53a8b0d0916121c3b38c390c3607c461c81e1135e1e9c31941f1935e0d3c30686070f4e298414087010f2e2e8c59240c7961a35cc58b80c7017a030c2b68b31162602f458788130186031437984850916121c5458aeb023e1334187834b1626121423e848d151634a413d86c30e721d1c3828475069e033c28f81f096632c4c587848508fa2a2c68389c31a1e2bac3aa848d090a2a2c58980bd161e204c06186f3099a34a4361860b0b950b2e28289af15b22b741658adf05ea16f44a98cb494bf0dd426687839626297c18785bd0b861e0c09e88630faa110c3618d5717ae128c5208ca90fbd297e30586c3027a1f523c1cd0f1576128c3ef86050ecf330c5c682d88eab09ec242847d091612342438a8b0b9e14144d78ad9028e2b943aa81968adb2c4c58788130de61214245848d090e2a2c5888aeb023e13345898b0f0b962c4c37988130c161b0c6b3434b925a1dc46618a5d1afe2d7c65f411f86de173c28289af15b2034e5728add030e1e5a068c7671c89031e5898b17161a02f4587881301862d4c0628d7308fa122c2438a8b062a03441f68d77018e1b2406985cf099a0c3c4a684c716262c4408f8b19102611f4243834b125a1ffc52887830ad925365878b131662172c4d68c7286970d2c6408c710f151cbe4a68bad0b99178e245848715160eb466e89af14bd139656986bf128619e42e187750e5d136e1e3832888bb172c4d685e287cf2c6418a83c3018e0eb2190c9e90a76182422e87de818f050408f8321018e136c1f283e709c914ce29985151011362e34f89ee9b031d3c3a84d7f906e2fe26becb130aee185c617cad3162630bc6264d7992e61f7a6bbcb1907860c426bac84113dd35ce58f8aeb162d04160828b0e81a3034406783109ae3117c0834d6f8c86345a6b6cb1f06ea332a6b5c3c3075913ce35d84f29ac321346b047959d5e1d843ca4d3380b600b20a7cd330d8a2d8209cc139029d35a61248a289acf04fc3ea495b935a256a6b2c62312bd358e4d789a70b9d1e5e1b78b1305ea16f43cb4d6194822882425c84b11fe2392397c2d90be61cba6adc4a309dd356642685ea93fb25cc4fe4d578d6a290c5eb4d5195e22c5a6a7ca410ad135364338c269a972efc6994d4790aa342a69bc13b1a6e34a26a2c91b13d9350e31282d89a7b1dd43bb8643183e197469d48199076273440c4d3b9076206269ccbcd161d1e564338795184e222269bc52f1576202411082149a6b07bc6944d33830e062c2ef47959cb6394436b8e651a3e2fac75387949a6305cc0c485de82b304ec0ac4d2f9b4a09ac6d345df916628a42ef884b0d6e0bd23cacebb1a4a3b4475187949663190c5984d2982761f5239acad3074107060d681c10e69252e58f83751295)))) (q (q (ReplayFast.packedGroup 6 0x2fd427a8d348573333c6668c7d024109c656984de84cf09c41338be7057137365758b1e955309ec5544dc782320a4c1ab4dc386ea0efc4da4c19817a306465a4bfd8c3e2ff2126c6b117ae093465d4dc194661ac45eb4dbf963e07ac6ca8c2e9b7b147c28342bf857e0a8a6dcca8f1376016c4d781029b6f365401ac2e7006936d635e87349b5b07d40fb8b929b272c6458688911b2536ae407866c9b532c440bb88249b2f2b4c64889858c3a2612048cd97198102060488080886b3df421a4da382f205dc16b4da197b21c7a675c2dd078633ac6cdcb9119b900d60bc8034937f26fc7a54d9783ee30a259ecad3101a2cf26cac381099a30a41654d93962e364c58c8b110bc62c4c6a34d9395d62c7a6c8cb130de62b4c40686bf13962e042e4861d0be5308e611884099532c4c569880d0d7e32a45c04d8d9b5e326208dc11b161d10d675e84349b173abc1a1436386c618ba21aced1187a1b6c21a85a71d9a3abc75b4841894622cc42082f4929b2c4c5878813129931764448e7f10f6347c62e439f86ea0e7a2eec5dd07ed35be28e837b16e52f6e3ed8bdb0e1d097e56986b717ae097c3db4d198d7a3572617c51f1852141a56fc8551add0de61dc83788a8721cc68c437987860f1c722837889bf2b7c61743c18a7e150c1e084de97df2b4c4db84a317dd35ce55a832693eb3d342ea89f513f935ae12e8a209553147c5544d69858a257a6aeccc31afe0b626abcc2916e534c658f851d16e634c421f4d378be21c6a237ceb71da223421bcc46f06f134c609e837a98930dd46244ca98c3a32a2626cad310a627546264841909a21042b44d1990aa24a240dcad30c3e206c59ec6bf17011d5e0cb8b3d0ead343e1a68d2099ff31646904cf59cfa3492673c7631b5d2fc6589881b17e12e8e2f88ba31aa92cc66678ccd166204825aec44716ba110228bc7e1068512be2578517078e0a0c1944cdf880e30a454e88b0863700f425883c317260c6a65ec7291cf532d65e3834e99530b640d28c5699432c4c27585cb0d45325e45b812705e92e8e6968ba31621110e221871e8da73d2c7a685d508f211dc3694c7d800a102a165c177059531e61458102977306340c3818b1771317e23b8446874f016c1d3476b985233c2221c8cf0e610bae3b582ea887b110c5ca843c987339c47398c8318452fae5218002957334b45888b131a82075455c4b8b9a4a2e2c5f54c379cca2cfa15cc2b916512ffe38282591b5d2fc635c8c9693532c4401e89a8974717c421b81951aa52e366e48ca2881b10343ec4b8787f611942244b5f828e337a5adcd5d1a41138e2718d54967f39ec6924b31863e102a1b1c36318e12c1e5f280bf1a4636241378d8508322ae635585f0853307bc0f982d6850b0a1414c4a5f807e00f43394a5383e62a72526cbc714c928d653789c3178e29924dfc4c51e99234661e8ecd11a113564368ed1184e30f426a421184222d6c109495b8be23612468c5a70869233e2f8871c9127339c3a847a18e9e1b543a847959ca23992351cb1301e21a8a3c1ce7b1a4a3a8a3b3cd2f000a301a382cd850e091d561fb8d851b8a1c166c78c0f1b3233fa367ceb717a11a966e283f68d2317c46c28d98810302043e746858c5e08622d1c9d913a6168a333c27d1901197e28f8147096230a421f45e393b2270c2dac4b11a0d13564448b51137e21ea262c47708f20b6a243c9c3178e2a2c3524371894627a417a84e717a620f42b441e1962620345854151961a122c0a883ed1621054658b8af1018e130c5898b17101a121c245847d161a16d426a80c709862c4c58b86f3090a2a2c2c4815114a62c641e180bd075a26bc0f08d770d920fb42618b1301be178c25185e1119e1afc26241519516031c2618b13162e1bcc2c48aeb018e130c589848b161a0fb4243847d0b6a135405e81e1061e2c641e183ad135e0c546bb86c9162e1bcc2608485091a037c0f7815114e2178c2518371197a2c1c424884f0b920bd416c861112ca2b6428f88088bc71cfc34e87128b6b2c5c5758b1e89ab2c34245847d018e2c5c26a84c309822a2c24385e314c22c3c4d68b130b96204c3798b271206213c2da81f88bc72c5c5758b1e8b6b03145ef830f03c1135658784c316261bcc32084d48b1331e458942eb8d7a30da063c0c715e22c5a05dc04f01760baa2b6cbdf05b2171407f44eb93aa2a7a272c84314de362a25cc28906ad117661284cc87cf215464d8ad91ad10d2e34886b119750b2e0fa8892829f1a1427540c7818e132c42a82cb1ae62c34242847d0916121c5458bcd161e053c5888d07184a270c56989fd0e6a34c436184e719ea13340f788c0852b0a542da414f961a2f3458780bd018e132c42a82cb10e635cc242847d0916121c5458a7515a627f40a789c316c2037c1a084e719ea23b447484cd135e016c17587a7191d053e569885510e61cd40a786b705ea139c476898b135e35aa1a0c6b7148628820ecc1d90e250c8630a84ee8597031c265848b161a11f46b98485090e2a2c42a8b1907860c545708ad3161e27f405e81e1075a0c3c06f89af1386177c64589090c8623b203bc077087d031e58b8af1018d037e28f8bf0818f35cc06f81eb018d0a1e55c8ab5165507c626683a883c32c646bb8033099d047e19982a281bf2c4c58b86f3161a2a2c40686bf1396) (q (ReplayFast.packedGroup 6 0x4bc5758af116ca0ccc1f3816702ca2b7c58780bd06062b4c6e684871622051c08784af0a3e09ec42a8873087e2d742598a4d000607bc26683af0a1e0ee409981230972074c02d81af033203fa001c3410a3e051c0368c3b13fa133400181771ace1b0c51043e79626172408ec80d1395043e087811d08790d3612c8f7d1cb634b45f280bf1a46361c588827b10aa21cc39484311eb6150c63f8b13069a23dc4488dbf1a42391401881791b060d0c3e881d10da50f06588814704f60f0c32f89a900520eb219dcb11028e09ec4a3833b0be636fc526803102f233f2199ced91efa396c2438dcd1a5a2f9405f84311a4635ec6c3883516223ca427588550e521d847ad8d8f15a6307c6488ca708322bbc30e8c5915722c4c6a0866b1a421c140ea8891160e372c7228859194636ec42d8a991b8a218473483f71cfe393c68f8e6510ca39ec6928ea910d2309c5708b0f19722d2c5ec871f0e9e1d440a68e9904e225045fb414d9d463af4768881511a104be0968b171b26121c5458dcd0a3e2c440a38b0d04f621cc197833715d62bc45e38b65095e173c1c083e702ca0c0c61484cd087e2d740f784b3021e2d7c4048a4d025e04cc56c814d023e089410e8b13191216e435a414d9622051c28f843f021e07bc5ae84af06720cdc13d83c1179a0ccc0a688c087cf13ac60f8af1065e0cdc5b285cf07020ce428f814704f613ac54583e703d6047c107808d06762c3c05e8cdd01b2041a1f3c32f15e22d945e3833709d621544398a8b15a62f346488b0f09be187464580bd19d6292c4b1866b11961e9c49f433b9626172c40989470d4504b642a8d9310e62c5c5868d2d17ca02fc691843116222a2c0968e5b15e22b8c5e38ae716ca3b640da8cb9067a31646908d890d120c0c44f833b135e26ec47188f711ea172455c8d8501220f9a19dca8b162e364c586812d15e22b8c5738b650d1206d45878aeb163e3cec138853b15d62c7c5788b6515162b8c57381b5161e09c474c8bc7113e0c0c05e8ed91cb63df42438f2910e61d845888f5b1b2a36ec19d86ef1c8a145c2f188f711e21f8474c8d2d17ca02fc6918cb9067a31646908d890e5210c4454889d0b4a251455c81891b0a17546c545e3949a276428f8b728a2f39140b28d2d17ca02fc6918cb9067a31646908d89161e396c43987290ec210c47ad8a8f19de016c2dd819d1572041c3ed8d851d5e044c41e86d30a2d14ee3b4843a87cf1da42f140919d5e2bac58f8d951b7602444ec851f16e5024647b88f10fc22bac7be8b1f090e3ca443987291e761d847ad8a4d0966228c455889d1c8a02440c483e70baa33041a181f703ea1b1474c4091963e128c4a2853b012234c2362cc291add178e56985e118961bac402812688772b8c5738aeb163e21544398ad30876292c2f18a0d024e1adc4028a3c8bc72c44547819d0bc6262221dc873149a1cd435b843b0e6a1adc4398a4d09662b4c42a8aeb163e121c5888a8f0b7629ac3628147087929ae4fe82f4947b288451e8570941b23c447b84a305ea257430488050fbe2ad42b8489f82ca06d45878aeb163e21544398b13130e33bc2e485a511e223d42a888a5113e26bc138894514162f142b886eb04b609745638d728d132a2c58b8d9309d6215465f8d96887723dc47888a3113a2512032cb0f04e23a6414580bd1db2041c08180650226025c75789bf10ce309c444887b1ea63d0c5a88c3d1da23aec7538d1f1cfe39a454c8e45006a2e4c267427186ea331a0dac4eb10aa21cc4d68c7f1a2e18340da88e311ee32fc2f9834b1a36128c30a86090d1225ac31c8ac7087506d668b8632825b2c5c5758b1f1b2613ac42a8b0d16222a2c1978337025a2bc45e38b650b9e0e0408f8b130ed220346cb85c906b504b619c8337065e2c5c5758b1f1b26121c275885510e62c345888a8b15a61da46cb83030df62bc45718ae716ca173c2578bcd13fa0e042668b0f185204f405e83d3025a06d46c8412d9516293413884b309ae12f409684b88b2313340bb814d1a690cce28f8b11028e09ec199817703de34d4107819f019e1f420dac30316222c7c25784bd09ae2d1c4ec81b50ed22b4c67c861f101e2ff42c887b9192e27dc50684a31a2106d658780bd07b2144c26681771a6a053658781b5029a0d5c08a811717ce29ac22f4513961e0f6405e8b1f095e26d41dc84b90a262d74091850e89732c3c5f384b91651344641e8569121a242c5074a6b94d611c45ae4c89961e2f9c5d74a3b96261bcc5458ad3101a1afc50d8d6107821dec2bb8c8714750f064e98b1f0a3e27645458b5f0a1204bc09983c095df1ddc30e880d0aed012e58781130095282e589880719111ad62f98b1313aa34445058a0d0d6a2bba5bcca3d064d1f5e13d8a8b0fae2d1c5bc88728faf2b4c5898271101a1afc30b87b30f6a1dec3eb8b5e98fb1af45fe4b7984f628d452684b3028e147c6838cdf12a707cc041820e865b2c3c1ec80bd070207dc31589b50b9e036419681068b7316e44a9411f968e337c1658a9d1162365416b811f0b9d0cce06080c316a624bc54e84cd05460ccc5bc44f5810618aa138cb13101a09c226fc27b060a2a2c30e860704be083c0f78a9d09be0f642e784cd184a2c4c4068d7c89bf18745698b0f1286203c33c8b130efa1b0c5a388b1135e173c266817703de) (ReplayFast.packedGroup 6 0x3cec3b08f5b15d61f847be8dbb1d5e048c6ca86ef1c8a0d0c08f86d282471bec1f340659af607ac5c48aeb1b76019208fc037022607440248078821f000c58b805d0c7e2c445868a8b15e2373404881a50df62d94196811f0fe60d6a048cd2d17ca02fc2188d2300062c5c02e841918b234846c488350c7e32e45888ca7161a2c3c5a584371b0a09bc42c8a8b1b2621f451a8f29034a1bec5788ed91b9a1d847ad8d8f0e0a372c651842f01222a2c6c98b1700ba21f451a80030c7e2c3c37d830315e203146e68b0d16220f645b284af021e2c345458b171b26000c57880c51b9a1d8402e8b65162221f451a84af1a5a2f9405f8d23083231646908d890c7e32e46538b0f169610dc6c2826f0e0a372c6518ceb1c8a2a64218883510b210bc794816902ce3cec7ad8aeb19523df46dd8dc507ee04ba087c7d704f6051c28f89d913a6043c2208a3b168e135c2c885128123396c547872910aa0f9c47b88f110c2154460389af0122069442a8551135e18fc5878af11b9a1da45b28271087502466bd88910e3a39143938aeb16ca2a641fb8f7d04e236ec7348e4f1d321cc473f8e650b661c7c68f8e7b0e9e3a9c692875110d2309c0a6405d962e364c0018af11db2373458687611a5a2c447ad81230e52121c2758f2915d62f1c5b287f31b7601746bd827b03d62bf45c48e990122048c58b8aeb1516364c0018af116ca121c6e6805d03d63abc5868b1104f62bf474c851f028e254c6bd8dbb0fe63ca476c8f3b0ec218ec1a6811f194102465878cb9067a3164690820f1cb601967578be5017e10c46918d87106a108c6c1826f1b92328c21788610b66219c6138b4b04f63df479d8ca7086e1c6c5ff8dc507ee30cc7348e7f1a3e3a9c75d84351da23a8c61e8d2516a239ec7a18e65111e393c43d8e451ea60f0c29689be80bb364c10e8b11161a2a2c58b8d931b9a000c0628af1024613ac2438f2915d62f1c5b287f31b762b8c57381b519720cf462c8d211a5a2f9405f8d231b1210c41078e5b161e2d2c42a88730e523b640f18ca7086e361402e89af1376238c4af84ed12ce23dc2b8805b15aa128c505809102f22cdc1ce81eb1981017672d8be5017e10c46918d89106a108c65c8b0f169610dc6c2826f1b92328c21788611efa3b6479d87611eb609c474c85b31d5e219c613805d03aa0a2c0af81b303862254032415f9a82163467381af1cd239fc68f8ea702bd017676c8e5b17ca02fc2188d231b1220d42118b4b086e36141378dc9194610bc43082711d3216cc3b08eaf10ce309c79d8f5b1626263c02e81af1cd239fc68f8ea71d763b4461e8b511e86223c43d8f530332342a10ec5f3025a36d202ecd3f162610dc6c28ce70b1a2b4c6a98d55150a258c02e8620841f2154545832d023e2b4c1ad8c9111c2322a0dac0c5151618ec0da8ca1065e0cdc08f8381075106be61983f71b7637120cccf4d0baa27cc4b9896282bf3aec7688c3d16a23d0c447887b1ea63d2c7a6847708f2117c6238107009226fa0a0c47108e6117a099c3bf1279048e5458b171b26000c5788ed9018a37345868f3b0ec234b45f280bf1a4610c45888f5b1b1e2b4c0998d7b04f6361c41a8d9d02462c3c65c8b4b067a31646908ab710b21ca442a848709d63ca460f8c91028e147c0f18aef021e329c5898d411572075444887051c8a372c682885b19460fdc54c8e4f10be1b5c68f886515d62d943f98f7d095e36ec3dc812f17b2396c38f8e650e9e32f43a88d251d5221a4613814d1d3209c4045814104ce0832091c63b02461dd4096413395a6363c5458b171b26000c57880c51b9a2c3479d87611a5a2f9405f8d2308622c447ad8aeb0ec61da47be883f02462c3c65c8b4b067a31646908d891b3a36cc42c887310aa121c2758f29192205ac0f18aef1952329c0658d411572075439087050e4e372c1fb8ca3186610bc5718ae716ca1fcc257895d17021ee4273812f13762a3c4d08a0f14d229344fb837103620c92097ced9065e0cdc19c84d7097a370c1e983ad1d323abc25c815f06f104b62f98d5c82472b4c31d8bfd0be63462001ca8b162e364c6e68b0d1622121c096827b028e147c0978aeb16ca12bc0878953000607ac5af82570246059c0b2830315be30a4587854d0266089410e819918e1048e0018b171b262d942438a8b1b9a04b40f58eaf1622051c586827b0a3e319c74c8b5f12a6043c257812f1af63cec3b081af02462bc476c8b6515d6121c7948dbb0699048e0a08123161d06be2758c1f090e2c440a3827b1b9a147c5758af116ca0ccc0f5820f010602346338e991efa396c6968be5017e10c46918d7b1b0e20d479484eb10e61ca479d87611eb60cec5878cb9017a0cf462c8d211b0609bc42c83c11c8a216c43085b3035e36fc6dd800f009e37246518064835f35ec65c833d18b234846c18aeb16ca3734757808d1d3209645788ed91efa2f1c5718d2d17ca02fc6918d871622051c7948f3b08623d6c5898987035e396c3b086070c2217546dd8342835f17cc16c8a4d049a1aec25984a30d1a2f5c21e87df076e28fc55f83e9158906665f383d5175d048e1ea8c7080072c345458b171b2637340968b1104f6121c0a3851f12a62d945788aeb025e2154439833315a60c0c6148b5d00060d044d789bb11ee312a001cb17178e2a2c6c98b0d025a))) (q (q (ReplayFast.packedGroup 6 0xdfc266892f16b1014e5aa83ab016e03142c9402b8006130428c80470abe2c5c5898151152e00ac1df837500a614e448c851080a719f45aa80b7018a2c3c40985cb0aea186c099402b8006130428c8047097e12dc588855f162e054454b82a319620dfc245802b011a09ec0f58159099a24bc0188b3700a62cdc01881eb04f62ccc29c84bf096e130458b8a97011e10c402e83b9078e1b445878c7108e603dc0798be7049e112c602405381f2016c046805301f603aa029c9ad0aa2213c589806310e6014a07ccb0f020203e408b8473075a08441e38c7087cb172c0fc4101811a03aa031c8130dda241c5ef8c7280bb21cc229402b86fe2c446588b330f2209ec0ac84cd125e00c459b83ad01ca03e4080802b00ba018c1f24453962626b42e580530c1a1c142a842a3808e14e42af8b1715d60d7a099c5cf135e2c4c2e58551109e241c43980539626204c4d685cb1205011e00180c7161a14640a880030abe04cc5898b1100062c3428c8b17101a09ec260815110862a5c2af87b1008e0efc33e83750116148c28d83af05d2122448984ff04262cec3bc89af0e9630443734047808e2bac58b404780060544586855f0546122c439851f162232c45898b17101a13044218a9708fa29bc37988390a2e261c05e8047079e1e9c4d7868713da2b6440481ef099a00c459b80f91691011e05e8b13130e2c4452f8825032613340238303166e016c0298a8f0d721daa151c0030916157c0018a9702a2146458684c116222c5c1af8ad908a621cc22a85cf054626bc23c8b13162e20343bd81f303de118c49782d70dce05fc59b86b300b61d4223cc3f30d6a24bc1d5899f162209ec42186310456179c23c848d0df504ce2608abb16262a5c5888b17101a1da42dc813319620e041ba86bb09ce180c17482e508f6207c54788251a6a17242e0803f0d860dc4251898913b627743ef81e30c0a1b5a301cb13162e20343b485b915760dd435d84e70f621d244394133962620343b485b90f6204cc1df85230cfa0ebc59d82e9135e180a3a4c6e7151e26bc2e087a70b99180e4ae86e682672aec35d8b13101a1da42dc8abb09ce04cc174860282672c4c40687690b721ec42e783ab135e04cc37386050e911aee3048d788c071b9c547824d0d7508be1178afb0fbd150e4b986030fbd13fe18284ff0a86207a3d8c0c5017a2562343cb130de6203464386870b9234f23b5c8f11a851d4659087ba8a3719f417d851a8e972c4c4068779103a241c6434749962620344378b7d120e1dd435c860b190e3452398c4e7117616fc27444399d9a10e21dac0bd07691c9e6198e688c57133427a41f783ee18aa38fc5c111d11c1642789068a332bc458b42838506146237dcb13101a210c54b8b1108fa29bc379894f14be011c3d845b98d661f0c2dc40f7806200b407b84308d131a2458946e789ce27a42e08a8e859b0b342ba422384461ed2270c4e105b11b5e4838a128a370dd45cb84df115e244c0f981ef08a6310a239c51b08e51b165d887bc8d7717042e646b582fa34a2351c8b31172289a2c5cb130d7e286c39c858b05e905660be815882a305440014689920e1a2416c469385021642344c5c9101a0d6a310c83b17f10fb658c82e507d918463b489b70f450fce2978aab0a0d0cce19983f28c0f1afc21745e39a962ee22c8cb170ed220341a741c183820bd2001c003162e2a2c2c88a34864f291c19345b98f7a2ec44a845a5981e1a92205cccf081633322c8c00310e5162e3a4874b165515e6587861f135a26042b645438d8634d229dc6090c2e18e226fc94b1732137a299cb990a0d14b616e83b48a2f2c4c5878bf112b218ec587894d0c8620645ef4515939a078a18cc27b04060c62289c33d0d55113673484499cfe0baa001c00316220fec58c84b1089a1122276c37509c70eec5aa44d1899a134226fc3750b1512be4598b2c88bb02f422e83aa88f300f41e180e288ef148c045821288e714545f34471939e1dd434986af197510ee59f8cf519061d3c3f08ce487f339141fc443181d6039440b808d127910be569885517c1108e6bd8d830e362ffa20ccebd1da1105e54781a913110fe63928b3f0e510fde1fd851f0fb10fa66bd85d919ca340c6d043e7975a1fa21ebc85519150da64b9896686c731c41b4836287830fec2da43b789c6354a1bcc4cd0ddd0d2e4eb876f06950d3642c842e8677108c217433990b2216a19bc42310b50cce2bc8416865f347c432432d9a3e3aa2175cd1f1d4d0b2e1eb8d22817f02fc69142c39b96328a133cd5f1a41095e3b58b1e849b26644d7899f075e2c3405e8c44843b247c1c18cc4841f1bec1f341e3923a34ea0e1c533163d06d66658b1e836714e464d41af82d21fe20ccc0110585057e1fc817b09422cba0a6c407059504be2aa84ae82472724175410f996a2c5a048c939162d019643a86e680c31dd44e486bd1179017602d806080071d846968b1115163d6c58b8d93161a37340018af11db2017443e863f034a28d420c8b0f19723ca462c8d210122043c72d872910aa15444d78b6504e23a640328b0d15162c5c6c9800315e23734087805d034a21542a889af0c7e2c3c5b282711d3221f454788f111ee23e43948e5b012234b45f280bf0862348c20c8c591a42362465c8b11194e2d2c21b8d85146a3ca41818ed9018a) (ReplayFast.packedGroup 6 0x241425384948a372a844f54501900a001a24eca0f121a0cfa233c14508ce1102035c56f00d5054624e855704fe0542265c14717e5125e2ae864488c304fc307412d86ee04b2040c2d7053202e4040426d852609b2185c9a70615116622f8b4887cf07ac6c743e18b66219a1acc4591e750cd61e184cd07690c2e3368500859318bc1ac8c708583318416b42bd925e0eaa148c75d0eca0bd2146c6090c210a264aa8b1884bf16ac4c44231900a1baa098c75b0e29002629b83e100110356581873c8157271c31040698e861c4a00cc01915d62c7a00ccaf1003101564b883e6805b0a646de401995d60ffc586823105e2146452b8a5d14c20e0c5288055161e0f6467580bd16321e9c12f805504622c3c675851914c200b402a8231161e33ac178851919ba02f41e983c716320f643d38a61099632cc24a838314a21ba402c801905021ffc3f387eb00d233ac58c82f107b202f43d38cb3108619cc3648c9d015e1332034c497015e035428f84cd005e327436480db0f1a2c945a1835711ee146c31182890522215c160809f097204c42308ad901560514034854a84bf215412f402d80321ba458783d9005901a603482da84bf2b4c11e8a1f0d6e323a11ecad313f908c602a8b0f0a321914586405595d60ffc02a41d98946356417a405580aa2c3202bcc1f17f9015602a852705e21464265805719660e04314405780aa149c178851900320d7c56c889b0462187a02acb0d05e214644a48b1914ea17f4374851f047a298452e80550a320bc437485fd163229d44a4851f047a2b9c57182810ffe1ff43f687e70fd603544d682f119660dfc52b8a5d14c22c6453a861f04be02bc266892f00ae1b244c48ad30c3e2b7455084e680ab015426582f1196612541bf8a750dd210540f5854d038614dc266892f1afe0c0c1e982bd160a09dc06a4055935a0bc428c8ae714ba2b8c28f8949163229d4374880f0c3e015458c863b0c7e1fd4226812c80ab18c42848ad912ca25c41f3858f154216ac3ba87771ab900b6659837f0a3e0bc44a48b1914ea02bc266892f00aa00bc01687a70d9219cc4c486750b1e210c273814b08820c7423240d589960bc46598495093a07941bf851f129210540f5854d038614dc266892f00aa00b41e986c918e20a34582830b066a03540ec425f8c3e2c6412f8ad309de2b943758915131508f658c82f10a3219142e7835f16e6141c4d78ad90ef62ff4407861f15420b2431589650c7618fc3f6883709460b6411e89e08bfb0e0c17885190032226c28f8b0d16e6141c2e7877b03e626bc59d861f12be0b1416b8303089a0dda118c5cf099e26bc6b4892e80d718bc03582da842b08841188214882b079c66943ef882a2ecc1f7457985ae194c66941258c5e04946384235846a08a4307457583ae0b6a1f3c96d094616bc2fe430b965231c413b8212861302ac106401980322bac58f409981ba0262164c9af07b21df2163c5cd09460f9a15ec3830c1a0aec18784cd125e015444342bb86ee18ca0c1c1830ae90066178855d003109b6361872b038909a634688bd02961112056c30906162d22055c26d04d20b6a04ec75b0dd5006628f83ff15d6132c00c8b7b092a060c2bc81f31966141a00ccd51179a2bac58684cb161e01641ec80ad16320ffc15b864504e233740558cb305760f240f2849514ea0af4212801905920b1c1dc83c719660e0458780bd0a3e0ffc1fb80af099a327406d835716860a4404e806700d212e4298854a858f0b1c28d88730fb91a3e0f788228d0f180c5ba8b5a8bfb17f432b467f8f6a1edc5e5407d83e601f2322c2f1137918c63bd834e8c57259458c877d1542031425189b50b5e07241e4870e80d70224035462780b623ba2cac4a70b29180e37e8b5b15ee099a1c9c80f07250d1e0a2860f01521112057c18103de055c6b340ad815a02bc1a345b9961e04445a2456f84a615ba2c9c6b10d1d15e615686290aeb060416b456f828a183a293c0550f31146e02c83d911f20d1a28cc55f15d62c7a28bcb0f0222311a288c3c317261432161cdaf058513fe08787891169138e5148bbf144911365698c7c874f2a642264295852a0e9a26dc1730d3e1842260c9af12bd12fe03682da88a7324c22944b7961e203c2bc448d8c4622d2244c8050f75121651984e488fb2a945ce8bea88f72c346538cd888f3007400d801f15e511ce73f832e88ab0fa4390845488c71ca472344558ec63392229c6fd16b5112e5bb8b12886312cc25383e5987e19ca1dbc84311850dce72d87291b010a8e5528b9d076d093e47d88fc845f0f0c5aa422b87720f541d7421182e2189a102c37309c5056613d874c82a3149c26d4133961e32dc5d1410192ca2f4c4b140fb89ce1c7a063c80d0ed216e2001cb1100060ffc2508d0680572c4c58785cb135a018c4ac867f17bd000e001802b0986031a07cc0bb099d03de0f582fb0c56207a079c8f7151e03ae0d487da8057000c2428b0d000600ac063405d935a15ba029cabb0d75011e42a89ad173d00ae588855f0006011c28c8b1716260544599802b12e61b440298b3312e61b4429c8843123201741ba882680bb0bec17c8973162e08ac3ef808d02b2133440f892f16fe191458788130b9608ba029c05306ea19f45aa80b7018a2c3c40983e480a725cc3ef808d040a07b413d815900a6)) (q (ReplayFast.packedGroup 6 0x1b9e43986e693b721cc4f4410580b20f64082459786ea165a4e9c9d31a1e1d546498ab893a70fec4ec8d46939f207c2e749cd9a922d6a4e5cb9307860af24e4cdbb171926f65c9892f073d1d560f58dbb0ea91d2e54e874a88cb008c012801f0a3a11922b5c9ad0ad60aea4d4cb17102617a24d3ca2317c628824cfcb17101e043a4c7cd9d1b651b6635986d8930b396c3948c3681ab1b7406a491985e2246245ec7651179075e35581d693072a3465249819166138a4bdc8730e610c86251832105e90856694813b0429259e5758b1e92cb06e4476430b961e203c30f830a92ab0bd44db86170f7d254e0a5813b0ce9253e407861f154113462688b1e82ab0554460491985d20b7448c42ab963a022c29182aa8df31be4091471f8e3e3b124a6cd6105e9251e56a8acb101125066b3813f042924fe58c83cb007a20a249ec2a9057d24e656a8acf101124960c58187031a2b4c0ec4917923e248c11b44fb8fa6245a279c76f13ae13ca04ec4fb0139246651a8b1885bf102416f41c1990a07022b3c51d098a24542b3814305b524561598c5e921b1a84422443b967e10ec739469f9e86222c34f470d97861c32036c13f002e0a6428f806c8ff32c3c4d683928f771fe458841fb8f7607ec3d9490395aa2b2c660453b962616f43a1846a8a0b26dc251853b05e9029e4ea8504808b029c02249018c2e25cc4b548fd916e049c2f78cf291f72b4c42a8a2091a307ac30743638c3e2b4c1b148bd8eba34740ed48ab87ba2f9a454c6e9162d227e1d689af15792276545864314c905060a08be6912b2c4c5498588911f257427342df894e0b7a443cb130aee185c56986bf190e286c17a88b3109a28aa16fc2df16c521f64ae89e889930bec61244bb89761324594487b88261332432c6bf01a90f9647b8a8682f32c644cc83e482a72c4c0bc828b009e054a42dc7e3011a038a1e6c019079a2c42010c0211755216605e8b4888772cfc21d88ff1ce1215e27388b30d6e28aa41bc55d05e220da3d8c8810a2914ce58f85330a1511961fd82db08ca1ec2422cb11120219d241dc80d0bd120e600c8b10906f0dd434648279626172c54a84f8836b2c7c2ae81b4904709ec57e47b5971e10dc5884467992a2dec23342379b7a2c7a0ffc23703fe1ed240ec18b03122d2c2058b0e90330b642e1892485970b2c6a980bf17ca34b46958b6b1aa914fe56b853e874b2c3401f83a480ab015458842698dc609a219ac2dd06690b1e1638b1c902f0f644d788550aa11496195852487c705ac1f1462b830618aa211cbd508450a261448b10805b00b458f477d985e2c7a07dc17301f5136e0c684da86330c64586406380c62c3a079c0f3163116560628c1889cb2aec27243b1934a0ec22bac1650ef90b5616a857486cb0d94587408783e6021a1c9c393161d02be20780ae879b0b7c2ca4283879a0a0a362c9211309137e26f8b1e8a87150c58e46bb8d762c72029c053163916865788b168a0b24746bf437d963e168428242a586fa0a92310c6c50f75105614986208807100c20a43ef87de2c3a27ac2f313f507a60f484f485ef0bdc63043f787ee2c7a306c9210c190f7e0ef83de86630cc4761472b8e561a1a301c60319fd20562ae82e509d91ff600f801b03b50086012802103b512de25b82d88ff300f44124043888a010c0cb47eb908a2c421fcc3f916310aae1558b1c8fc32b4c58047d9963e0a644a547d7903e31a23e6c3ff129110062008948876326bc4d6863d07611ec61598b5c86633b141ca833083af329c5868cb7161e17c45c78d531aaa1d740eb82b88cc72c3c2e1863f0cc51e460bd8b108087010c58a478d84da0e822abcb1d056a20aa155c2ab07090ca62ab832889233d6c2488bc113c511fe7ad848108fe278a357cb1d077e02141c243e38d5e0f8a3beca8b15bd1de658e852306ea0e123b5cb1104f6051c0ac8b67031d1d6e13681c796ce071a3abc9d907fe2a2c214475195a6185c4af474d951e06744c44485938612123a5c3bf19b51a1e3438cfe8cdf1dcc556866e87d70fac16b42a5810a07da14dc29b054a23923a4c519162d1d1e507876911691cae5ad879b19fd1bd637a8b168e3f25ec4c18b2a8a7b0b6c158853c8847108c3524705973a076a37dcc010ba50db676785a686cb0a2c2dc4363934e13c2129c25304aa0d8c1b2836d05b50d4e1a98c7085df016c47142c185de0b0224ec4a108390cfe24e890b067d1a1e4188b131a82352434346d19b06367c55b4607952a181a364c9a51106215447141d78e8e075c58946b1935e269c1d7458d856a0e321e2c99f07891496321856c861314941844423992620c46a48b5b1b0a163467384228d3f3d4c1e4c82d07910d8658886dd06c11a361df83b48cdb2c7c28f83fb0a0d07b60f681ff0fbd19865be81e28ca72c3c04b8c788c671d5c58846318106132a1eac3dd07aa074a315c2d7103e3272314cb0f19722d2c5ee4579880215e22bac7cd0f950dce7228372879314842cd85190665077e1e48b0c810f00341bd80870f9d076e6a98d5503be2c443cd8b1303b615d2310c6230cc2040a2fec873151615ba0acc15916211776588827b169d176642a8d088adf21544d688e28a97329c5868b0f19722d2c1f44423992620c46a48b5b0d5617c42118d7b0bb217746818c98835f330c0d782d88a4f) (ReplayFast.packedGroup 6 0xc24e82e30a4d105e059843e87e71fa458943ed961e2f7c6d543a39a820b2c0058d0f1b1220d45898b0d19262ae46c2826f171a0d34430832f1cfe39a454c88911c890d3e48e85ec864f0adc42183ec8503061c0b8880d0d7e035213ac641135108565da834e83c7271c0f18275153d082e46287d50d8610ba104c96511c5081e30487c512e618e20f6c769101e22da0d9c859161906460ea8b1281ff2e2c59f40d78d86055c39a408f962e023c1728b1910860bc42408493091e0bec17c8a5114ae298c530856115d62b9c5718b1f0fb20a6406b852f15660fcc28484cd0706145418780e3032223c40f68ae301ae2acc17882e516322b9c5308a5714a229742478aeb163e0be417d82990ac214bc28483f307061454266830f032215c447880e315aa229449b81010c3a0b6440286170bbe03fc46381b281ff294452b8a6314c203fc34587ed12a623120f6c673040e2c642d581ed1619081e16c8625161a15c447a88f315aa00fc41288030d3a1d6438a827b1a6a08543618777077907b601f8824836723244b4419195aa2c6442187dd0e9a24dc16c81010c39038e58c88f7082d035e575808f05ca2c6417884810926123c17d82f914ba294452b8a610ac2064417282f905f62bac58f82990ac2123c2498a5d14ae298c53080d70fde06cc28a8b1911e223dc58f82990fb22b540718ad5163e0a640c4802d099a04fc3ea86c3074202bc60f8b130b921a2a071c4e70946245c07141b38a3e142206bc2f905f62bac58f829915c62b9c1728b190926123c52e856101ae00b428f84cd0a1204fc3ea8ad50d8606cc1de82d512e20c9a06bc2e5163223dc17c82fb15d62c7c14c8561091e1f6427384a30a3e245c28481ed01ad06464c48b0d032200fc0ac85ab0a2a307a0c8cb0d163e0a6401684cd061e14543a682d90322147c6b389470d861bdc1d04191963e147c09f8d670a12251c30786c3044218743d940e383da040206bcad50201023e24782fb05f215840478b1715d62c7c3ec802d15760b9458c838300a61214273408f962e29441728a6113122c644218b0d007e1f744ce83c51576123c17d82f914ba298c2b08aeb15ce2c7c3ec8299011e0e8c016408f9692023c06b828104f6081c2d68b110a0e1a84266838313de1c5428a830f04ba0b6402a8a10811f0be417d8b1f05320b944c48b1910862c3401f87dd078a2aec240849301c6023c041820b041231040c887eb0d42134c3ff896f0c211fae1ba838310b51f465738ae3029d1ef64988b1e8e9f2cfc67a8cf70e9d0ed61e183b485570aac58e475599ca1d4e3fe87650ecd155e58e83cb0aad1cde58e82ab05311c7e00a82ad0cbd1aa64e186a8864b28b4192471383be2dfc586466f959619ba386c61f12c114a617482f105ca2c6427389ba89131c3438943bd85aa12242b8432987220e3c0e9427d8a5209f41de8328892b0b942ae84948d57226445388e68d4f104c694469f85d20bc402346938b122eec39b468f962205a40b28a7d0b5621121becad515960df2327cccf18263332325c383123e141a0e3c1c7038915265a8869e8a1700d41e184cd08ba07a45c942ab87960aaa1aac35506a510de089803701d910961e182dd19b9103e0888c7486d72c6401e84a707860b943a942c5962634fc3cd89cc857f1b445c642b983be26d2125c50b17361522118c621102208c210dc6c30dee182a0fec71f1d8506ae207868e83330efc15e41758a3e0fec404413390ba217c67b8e688083010458741219a5a0dac5878cb7067a33fc3aa8b0d03320dac65b833d19fe1d5455c8b0d1a5a2c4465381330d5634fc12584f504961a9c14c8015153a0dac65b833d19fe0a640ba837f06d632dc19e8cff0eaa2c346968b11194e10dc66680db024105d66968b110eaa2c346538437049605d466685a10abe26d40668120833335ec0f58d831b76363c6cc86a51b5e2be442382b9194e1ed20bac37f053104861b58cb7067a33fc3aa8ab9162e1bcc5888b0d058a1a4c1258d2d13a6329c09986ab1a7e10dc60d8b0f0ef607f415f819902422cc40e681430fa21afc546894315a606ac10d8d6102e90b16125836b196e0cf46968cff0eaa2ae458889d3162e1a9c5868ca702661aac69f8437199a333c58780c50c82193c27a8299099a0bb421283bf01b6037458e81fd058a2af2212c55f136907f660d8b11055204840e681430fa21fac0d5842503fa05d2125c55f06d632dc19e8cff0eaa2ae45498b0f0b9634b45888b17161a329c21b8ccf10261dec1258b1910c60314320864b0c9e1ef46d6867d179a2c723dec29b199e3334341840b136e1acc3de486386d632dc19e8cff0eaa2ae44ac424b86d632dc19e8cff0eaa2ae45878d2d16222c5c5868ca7086e25644398a930b96333c40e86f310261dec31d864b0c7e193c2a88c1509ce1b2c35987bf0e7a092c504884f0dad17c635c805687cf36cc1f38d9c86d7218c65c833d19fe0dac696886319720cf467f87551622075423d85f086d72c3465c875516960daa4eec3d9017a07c2119c22d0466040a431cc9319fe1d5455c877b03d6250a3f4ca9518a91f2e64986aa8bef17dc3f4474b86ea1d2a33bc61f135a19da2fbc2b710c50b5647a88f305aa17dc3e546a7801e005c14c4379806a0de20f8ca9d09ea07c214dc8490536238c2f083830d4d))))) (q (q (q (ReplayFast.packedGroup 6 0x18541b4440b94fa29121aecb1d15761f8a1a9cb1114fa102a164c2c906ba18ba164c3530591114e4d6895e88831f2c467440b8b562192127c24f136d0e7e53e86a10b5e06c4244433d9b1e233a161c3b909710afe2228b7b088108fe6cc82c283af0ba432a888316a9065633082d880172bc40054131867a2d6c1338b6d0a25002e0058827163e33ac58781951a8234fc09882bf0ed21e2444c4131832a2db46a0823f1b76209c58f800b19d632dc301872b106a0cec5c6826f0a322c3c1e180911c8e2c4469587ff0dba0cf41b08b5b0b2203140988ca7136a0e0c38f8925081506564138b1f001633ac65b86031a9206540eb8b5b04ce075422941d7832a08fc6dd8827163e002c6758cb70c061cac41a833b171a09bc1cf8827163e002c6758dbb196e180c0ca823f0e5620d419d8b8d04de1ffc15f8d2b0a26256c3cd81d6873f2c44696839e88a734ac289439f83aa144c4ad42bf904e2c7c0058ceb161e203c3b4851905ba024472384f5021e165431f863b0262133c187812c832b08fc6dd8827163e002c6758cb70c061cac41a833b171a09bc28c8b0f078602447238b13102609cc3b481950ffe1e6c36e89a912b6031465389b502622f741c18ccf0c9a1cec492840a832b2c44696851312b6354c6aa8195194e1c7a139c6031a92099c1628d2d0a2508fe4138b1f001633ac65b86030eda09cc6a08827163e002c6758b0f1036209c58f800b19d632dc301876d1a8208fc1e1803d112e34fc27a85191b7d09ce6a48b5b04ce144c6958d2d03aa0b1211fcb111a561e6c22941918e3e256c696879b032234aa0fcc833057d002e1398dbb001634b45f2872b0eda20d419d8b8d04de08fc0058b1103f218b45e68b1c847f2c3c65c8b4b194e1c7a098c3c3163a022c1cf82ff0ef1002e00587f715e207e40488e47104e2c7c11f863f0c762a2c53a88730be604c4532423f84e632e4301876d1b761cac41a833b171a209c58f876307ce09bc452851915e22c3c56988551696002c3fb87f303f202447238a8b14ea21cc3ab8557046e153449189fd047608fc1208ca71b721c7c2738d2b06de2304285413185ca2f3440c400b8ffe2bc413981f90122391c6dd8827163e146400587ff0dba1642005cb131a82002c3b7883506762e3445287630ed20f9c5738a8b14ea22a4571810f133e20143d687af161e2154410842913b208dc2a6855707020e0c2ec8241020226bc3ce8dbf16221bac02a869b026120863f78815135e257c58e481998d22c721fac60307e90bae74082ea865b3a04196432f9d020cba099cc3302651ff66198e6a8f872a6409947b5953239aa352cdb10d491dc66cf8db285970b2c6c3476f85963622005c2cb001502fe05f8d868edb02fc6c4472b817e002a38dc7b50e351c763da871c8e3f1ed46c246fd99261bf2389cc9310610cf619e86fc8a9f29f42a744858dba1212386c98d0e251b163e18bee8d5b26bc38646898eee1dd434446ab9a022c5a353cbdf10311a4e4ea884487fb1a4c58943b585ba0ed210dc17d0d4d055e0ab821a820b0414587417582ea2c7a1f1c16f07c503ee0b880fa82ef05dc1fe460192421802343caeb162d081e30b82068497092c58f457580221c7a2b5c6190eee20820aac1e702a901b6007806c814f21e405343e582ce15d2055c91d015509d63b686c484e71cac0fc88270122391c649868719fe019413a87710ede32fc5be80650b962c7c5788a9307ca09cc49443e58b8e0b94634856b163909d6649868719fe1b7403287ff10262c7c2f482750c7621cc54988b7152621cc2e588130786146452e82e50ffa31a41d58b2707ca30543558b1d07062124450856b0d5a251245bc5f30b8d1cae65c833d10621cac653885e83f302f45878827179a155c58f41c183f207022a7c6a11166210c55d89ee81f30b942ae80f883af35041658cb7067a075c343854e90cb2c443ff890c83af324c0eb482795d62c5a15fc835057d153e2a78865171a0cea15fc2bf067502460488dbb066d02460488d2d17ca02fc4328c9319fd024604880bf192620c2048c00b0122361c41a8dbb066d180e19e88308a9f36246c2826e812336ec19b8865104e324c58b8d7b1062180c34382c51a56024428c854f163e05342ab850b1a7122966c78763131d226630f8ad318f50c56158831490cb002c6c4883490c7302c5c2485f961e32e45a583f490bb117c076485b87b60eb2413cd8f001620fc41a87631af6361a2abcb1d06ea155a244c48916211e4629b8c708e2f00643c846ed96261bb45898813104d0ff60ab83fc86e70dcc58c46e58e2e2c42073cb0d0dca33b4073485985e233722f6cb0f07b217b2043c013010d211e2b88b2b150623b2422c88117f11d6e58982930d861d6a41cc14d153920964d78c8a8ffb26bc4c987ef87860b941d647eb82fa32c44e747e9929220e23d9c87316311d6610489f08b132c4c54a858906de0bd237bc08b0a461bda37dc357135e1bea37bc1ef17e91a7620380de8d171af43d9409988be036404c4639892e2c3a312c625162518c617284ce8c4b2a3427c45ed961e016432945ad802a003414c86308a4f2a2419f451597b62c6224ec8f10ad1124e09e8632815302a4307448f8a3a119448a84e28087105c0214485952a2034432448196262a54344410d80920432001c3ff1622) (q (ReplayFast.packedGroup 6 0x32fc4218abb138629bc327869919760d2c4f789ff1402281425185910bd6246430a89230981014e58783d9017a09c40298699197627bc4ff835d12323352029cabb1386014c09688b30a02139425140538c9e0ddc587805307b209c2075c0eb090d05e63b4859481e72c74678851d04ae108435740eb80b60b1c07580f3037206a40bc85bf073e2c345878843034e26941db41a7937202f442a814d1b2a2a2c439863101c6228c3ed40f3961a0b1c0758843157621540f181a7035e2c3416380eb15e203cc42a805b13720ffc6ca812f12062c6c545887317c21b0c39681c103c621542e28ba90c1a231c45c8dc10e62185422941c1961e0a2c05e8947038e08ac0e784ba834f2c443ff8a7d0d421a3c1ff8cbf034e0ffc42a8375077e22dc10e837d07622714527854e834f069c30289210a02150c3d1835d0946153c28f825b048e2714284871514b232320d3cb110d421ffc34788b90a9e245c029417980321f3458840f380321f3458840eb858e06bc586805b03c6145458780eb037206a407989a502f20eda079c0f30f5a069c43d849681e70e7c58680bd0ed205ec4dc83ff10aa210c5458873085e23b436189af1a1a1fbc0e0870d01e503ae58681af058e078c07587691576016c2ef83ff161a26e40bd859f151610bc3618d0d038208da2efcb110ffe1a84030868f0c220b622cfc855123e27140298a8b130114563b4844d118d03ae569885510860dd41df83b10a2a05cc0dc81a90b7e2c3c34683b7102a2d5417480eb12661f6a28ac3ff077e0dd41d88ad310aa33c410e8a8b138a24042ef43b790e226ea0d3c1a90372210c1e68a6f053a145437c80a7034e0f3c15d8859161d05e61ff83cd110629bc0bc439f873e2c42194ca8b1a2509b63b486170f8a09b2163cb1d15d6167a003c7fb100a1f04003429d837220620d7ca6f161a1da41fd88d91576210c5758cf10cda0e041c18053138606bc02d8177099a26e424341af96221ffc37486a108160ca42ca87150d1e307412e896f053a0b1c28085e1035e26bc18787a7103e0eda308c6050a0225bc308466d95d619b2260c4c10b9d23661fd8b1d15d633c2280c60512421f7a1dbca6f10e6139c5268a811522236446e85e112da25c425181ad036206a41db899d0d9a283c3fd85008d1b0bc4346478982f61e224dcc2fb116112561fd8cb3092926a62518100892b130c24f8494857b193415e4527949a149c3ee490d935e24322b9cb1f138a15cc337499383f60bd24c6cd371131259679d8c39174a31724acc74f1d45254e6a484b8824f2b4c09347738ef61dcc6784949941e18824a3c05b0d861cb45b44245848a35aa362cad312c61b1425186b70f7d092642a8a8b145209241d049458e3e2dd44ad4137827a04da49dc4f51b29194e0a6865305ad043e3bd810e89c31724270472396221c8c5f647cd85e215743e643bb963a0eec03749379d361122102c017002a2e4c1024929967e0cb20e2c4c30389228e45183df11d920e62f68838922b2c7c28e8d56921b188c2ec49059c9e3d0c1a48a0291ff0c0c15d8b0e91ef11a415f48e7963a0f2c042838485d71c9c175446f9c9e0d2222dce991d5e33442248ebb08de2cfc7328e4f195a1d8a0e2c45b0389231e2e282ba8caf19342674329836206a432b406f963a0ad428e838b00de0ca245ec95b1a6d199665c8665196d1c863d882ba8c9f1834096443b95d62c7a1a4c7fd06910d9e7238b1919722c3c6958b11167e10ec7388e730c9e1c841b388ff117923167238cb902622c3c1a48e4f0c9e1c7c2d243c9911211241e4441d880e10721c5cb1d056a14741c54385963a0ad428e8384881b103458f45d3902220141434095961e025408885d2821b007c00e8b0f08be02f4086458d96220b5c48285dc80431c746728e471632360401083508a5714ac2c6452d86ea0eec296446f963a3a643b08ea308dd22de2ae8d6c9153147c03542eb88922e0c17543c99d76300c1e4489984b232b22a4cebb10d23b446138c3d0a9114d66bd85188a6314d42988b288eff022c3bf46c995161b2243cc8a51af61b423dace4f0f690ea658f83a91136294c11b48658a3a2dca422c23b0482040a26fcb1f0532137a2f4c0c50bd120c616c832b18d9039e04680e69057207c0af424d92d217ac58689af134a09345878cc70bcd03ae1df83b10bc227b4475893b01d5209e5758b168a17142c58e436186c22c420f0c6dd03c10d863ff83609043077c1d647e1935a1f82316c62d0a1a1d62392ce510e4920660d486708fc7128468347af901e318a3d6c01909ea2c4237aca9519c506160c286f5162507062668b0880832c3c2e581c100811d6e3dc8bb70eb61eda3cec2e5045d1e5e6dd8b8c8f13129c24a46818d02305a3bcc0c113711cee13382c51a5909ce69f8272869311241758cf71cc9012e58783d900950c5658c834906291bf658988130dba1e5a064cb0f019230c2136c7b904da19fa133c6fd16b6099c5b687ca8a1b26bc2868b910759071e0e38b128cc32c44258819286530ca40e6464d962e2e4c17384cd0c120b844978dad15e22d9457586ef198226bc2ec862300f918b64d287588c132c7415a851d0d5d0d7651988b3094618241ae459185ea22cc6ba45199a6e32b435282590679142e1df882a89732d6c5ba81308913233c5ba871c86d3) (ReplayFast.packedGroup 6 0x2141cc4123963a2f3458740ef95e215843b483b7161203bc17886450f5a00641c08401162103be2b08769076e2c2402980bd15a62bc40af8b191086078c16981bf076e2bc43b48b090ac2014c077815f16321fc440287f3024609d452b8ae31a26335c51782c6837f049c4ae83cb108221cc3b48b190796215427488e9135e26ac4d08a830f4e06fa169c08f076d06fe58c87dd0fb60b4c2d48747073e187427e415f90aa1da45848053017a0f0c17280bb099e14341878c8b1516190c47140ef95e20edc2b087691612014c42a80bd01de158424a879c81df2c6442180ef1632078c4e185610fe21fcc0918275032a0d4c047815e81df0f2c077876915a625740938b190796210442182e907922a3c4d589a11506285c1cf8a7b133a06fa077c3e7135e1e9c07743e7991613a42a88b7d14b2048a1e5cad3024e223a1dbc3b7035d0f26569812712ba14a21dbcaf10ac22c741df8859017a0dd433e8053076213721d3c1af077e203c17883750cfa0ecc06281c707b5021658787f90c7603144d6861f07de203c3b486130bde150447581bb0d06213c2b68877061e02143eb439996322c4453e86a10ffe014c407854113c20e643fb8676851b062c14643a5818e35021cfc76912910e6658885af12550e4e5698769101e187c0f6894f0d821d1a09bc1f5026d00863ae802087172c3c320839286fb1f340d7404990aa2a2c56987350492123c27186c309ce0c744ae81cd0ace0a4c02481ca847f363c3b1823e86bb2c7c1ba8864869f1e3c246807c868b3ca419c87c319a216cc6a683299e521a044df83c8864b007436943199c8a2c6472d8729074d0c4e5878b4b197218a424442cd9b1e110a163c8110ae103ce3ae876501e50ab661e8ea316a23adc655826c853b0c7c4b242958266076c2d985488507139c67082f484db157c2b2425b85c2091a0edce5b0e4e076a123c03d09620ab46bb422b85d221cc49f420b8e8e0b342d840ff9ca2399407f420588c60d12101cda70fa636920b9c02500461a0200ec17102e630e200dc01b003a1a02100cb1f138a19ba0edc44908c611ba0e3c053035f2bac58f40f398ee076a075cb1d03de0dec39b406f824e1054065405381d607ac02981af161a01bc58886e914e21ffc35089e101d62bc40bc8dc3163a071c5868b110ffe05e43748aff16320f0c07941c7938607b42a7405380de2c34587822b035e2c443748aff033a1ffc3508a7113c22bc41ec827100a62c720d7c0eb03d601bc58886e915fe29c43ff86a113c203ac3bd81af038e2ea44078201163221cc1018b110dd22bfc0ce860d0f6230aa101cb1d06ea1a1c52b820b15aa175a0e3c1af161a01bc58887ff15e205e407586e915fe0674115820316221ffc0bc8a710dd21a844f087b1038e30aa101cb1d122619f2100cb0d0ffe05e41e180f2838f2aec35087ff060a18440f787d6835f01bc075848716221ba458687ff02f22bfc58c83c301e7080c100839880df03ac0f5806f0f9a03cc58c848681e72c341e1806f038e203c075877b01e62c741ba824715e2370c62480c5135e2b4c30f8257192e21344b0897f071503ce40781ed0df2270c3bd8abb15e203cc0d7861f024e29bc05388b50b222f7c3c2899e838f01bc5868b0f15e233aa037c0eb03d62a2c4e180eb0ef62c3402d86f905062c7457881c7161a0a0c58e8af1077e0dd4075877b00de16fc5d4880f10aa2b4c30f8127052a0e2a037cb0d163a0dd412d8a8b13862c3c01a881504e2075c1028a4d07ba29c401e8b1d077e0dd4304806f1b4619820e3cb19090e21cc0bd826d161e16fc2e28ba9101e07b40e3873111fa2b3456a859684db21cc24383bf06ea2a2c4e1827116aa26bc245885515a626ec104826d10ad0a562fc896085071be4075877b05062f3458683c3007a03ac18c8b0e85072c64537887310860a7454589c3052a2154569812d0e9a215c464875083731db41f389c8835306e40d4870e84b712d4141420b929e21f2079cad30c3e203c37c876915ce2c6416e803d078607b445a87c101e606e40d885b704b60aec429834f113e1bac400817881e7049c58c884109620c4a075c0eb179a03ca0e3c5e3136e203c3b481ed116a260430c8b2282b70f0c326845c81d72bc40758b19161a2c3c42a8a8b138608ac07987b10df22b4c105815b035a06c42dd800706ee0b6430e8c8b0202268446989ab12e20c920adcb0d01d62c640798af1161e08ac545820b0df22bac4e180350f620b1c0ad876910aa09d4490861d0fe61b120adc4e106562274194828b00b6056c0e3845103561342194c9df06510b1e58680eb16322bc458780f3151608ac10586f90ed21ec414a832b0c861aa416343258fca2932163c8911619082e01a80bd0f3a03e40bd887b027a082a14acad310aa248430e8c8b047a032c464884084572c443ff86a114e21ba44f0822a84b729fc5338324833f067c23a422b8e4608ac33a42578f5e2c3a079cb1d15e20dd40798b110ffe2c3412b8b1d15e20dd40798b110ffe2c340758b1902f2115a12bc9c314e205e44f182e915162932079caeb01d62c6412b8b0d163a0dd417380f284af2c3458c8b1d079600f4414424786ea0ed2115c19d052a0e9210ec4c308121e220e0c2e90f4d06be2db864e834f095c0608dc280a7029c4218abb138629bc65f8053014e))) (q (q (ReplayFast.packedGroup 6 0x248c1c080ab01bd021642a887315a62b9c57187690109037e5888a7510aa2a2c43981bf0c5a26ec456858e81570bfc18080df1725025e11782e705c200b2038cae715c62d943b48b0f017a01241df83751b8609c403889af15a62154042c9bb12be1d443e883cb11e623d427387ab046220142e98b79108d01de11d822d0a1101260298b1d0a3a0dd403b804900ee2bac5b28b1d06ea13d40918dc30ef602f406080c502f22c3c48a87e70c3e13fa024c09715d62d9458e837500922b4c3b48a8b017a03040618b0f122a07b44a789ad12f5012665387130e562b4c0298077010a3914394887310aa2a2c72d81d515d62f1c5b28b1d0a3a0dd41df8e9b1db20ebc4d789bb041223e402481b516e636ec7ad89d907f61d5c685824914ea35043d484e71a5a04dc1d187cb063a20743b6895b106a09bc5c6831910d202ac6dd8b8d163a0dd428e8b7307f63cec0da8f5b1efa3a6c76c82a5023e24547578153068902ae65b84231c9e26147518434809321cc5b28b1d077e0dd41d789af137623d4365867d09ba016c389872b15a61da43b1805300ee021472287291cb607545758f7d15ce2b8c74d8ed91e52363c1e58709072620fc14988051a822c3c42f8dbb03fa18a45ad83370346256c757876d10c2393c137823f0b660d244c288671d763a8c6138ed11d6e30f47668b510b4e3cbc2b28f5b092211fc1ff85d714ba07140244097963224fc2588609056a10745c9408590e62c7428e83750962182415a841d0a220c6c47c89ba80ef2d9458e8b110ffe05e46e18085162229d46958be50e561ffc5758f7d15ce2b8c5e38b6500a62c7428e8375077e3a6c76c8f2910e61d5c1ae877319e2143c6c78ad50ec6165441f867d075e01dc4d78e4509ba26ec757805b079623d46538293101e2014406866519b2099c6dd8b0f03fa06e419b8b4b06321f0c4a28ebb0b6616944368ed11c9e309c61e898516a23a8c75b8ecd0b4e3cbc2b28f5b0922297424581c50f1902162ab8b1880ef2c7428e82b5060201dc04b4053810a04240af82e9035e02ac243820116ca014c0428af1021202ac0d784f5090e2c640a68656838f0fd45ad405382be0ba404281af021202ac243820102be0ba404281af0caa06fc0848487163200f44428855151602ac5b28053193e1a5c4728b1d12462c6442a81af1b6e0c5c58789090e420da41a58c2282bf2bc4084815f035e02ac0e38b1905ba07dc100cb19029a091c49741f796ca06bc0af81c71632042427a80ab029a195a0e3c085146a2a2a0afcaf1035e157c0428a8b0212121c58c8855035e02ac02988e30ade26bc58780bd029a0de2055c6f902be0a3430686430ed2187c40788b5010a2b9c37c81af0156082c0e38bdf0abe014c10083db03ee0f0c16e8af1075907de10589c3163229bc4218ae303ed0a360af86f9035e2c3c05e822b051a2bc45878085035e33ac58c8486851b2d945788085090e2c640848b0f13862a2c5268a71035e00f42588855017a014c47189af1b520de2126cd9b19b508ae17488550caa190c0df8c8a83ef2c643e387c10d9a149a0afc109163a08ac0af8b1d035e157c042820b0c3e203c57381af00a6080404281af00a61da430f880f116a071c1ba83bf1b861ac40fb838a8417270c5338a7f1499080605e80c502f2200410541c795ce270c54589ad149a29b4324415f963a04240af82e910e624fa0afcb1d161e06bc0af855f03ed057e0848b1d161e02144e181af090e2a2c5268a71038e15542ad815e83ef02f40d78af11b85071e42a8a8b035e014c07788e2834f16cc43441a383aa256c6dd85a482bf2c6458e8375127e12c447383bb05c22e4c6d18492826f34b413341239b86030c0d34109962202143748aff15162d9435481a3110204243ff81af193e05e2084cb1d1576270c5888a710ffe1a8437489e118560a3430284db0b2103be4d789a504e1025e58e837505c2239c4e54085810a15740d74085810a0ffc0d74085810a0df40778097161e2154545810900a606ba084c9ad0aa102160778097161e2c443ff86a10d1e021455d860d003226b445c88550816065434a81c713fe1542042cb1d010a209c1ae40ef835e2c6407783cd10aa014c04b8b0f135a2a2c53088e281df06bc58c8b1d06ea0f0c0458384812f06bc1ff808501de057c0298097099204dc54584cd102e2bc42e7409782be0214264828b017a0bc40298137103e133404b81f709ba26bc4d683b101b20422077c0ef02be02f40428b1907860b9409181c710aa2a2c0df88e307fe04dc441815a82bf06bc1ff8b1102be29f407788430402071c05e8085058e100c126838106fe18ac545803f102e1e9c2bd424d962207ac48b86a10ffe215453e8843157608dc48189c5049a1e7c205897312de205c52c8c1c858f021420180f68403057c0778b11003202f41e182e5037e014c42a8a8b0aa106fe4d2850c82bf06bc58c8b1105ca03bc00c8a8b10aa014c1e180bd15e2143453088e281df2c740e3815f01de06ba0afcb1902be2c6405e852d0d9220520afcb1f040224c4576879c81df0efc1ba868d01de0ec442a8a8b11c5048e3d683cd08260cd2077c2e910e22d52042c0ef024603bc5878af10ac20e9c1df8ad30ed203bc587894f089a187c0f68af10ac221544d684d9038e1fe406287f70c7e115c03885731632) (ReplayFast.packedGroup 6 0x2d2c38f823f0f8616cc4338c270a3e3df46758e5b19a2363c1fd84671b7616944628e4f1d7639947688c3d16a209b479785a71d9a3adc7518b3f06ce0e945d540cb9b763cec7948eaf0f863a642d98867184e363c6cc8e5b0b4a116c14a801b064902ae28f80bd06ea19f4077808b05ce0b844af82990c4621fa04bc9230c5901be0378b0f051602f404b804b00b20f641ab85ed015620e449d84f519be336c32980d901ba24f422f814303d6147c34240ab90e62c3c04b804900de0a2c082862315162c4453a8019149a27645738b6515c61ba43ff8aeb10aa07ac1fb854d122e2b5408080550d36091437240978abe2c3c037809715d602ac1ff84c91b2a147c5b940ab994e2c3c037809715d602ac06584b30ed600c46ca81e91b7d032e65c860310be12e45878b4b015634b438f8f5b0eda014c0378097029a056c7228dbb15161ca44398e5b00922bac7be872b0ec23b6479480e3149a27641ae8e9904b207ac1fb854d122e3cec56a8eaf019502ae587806f012e2bac05e86e914ea1d5c0f5854d046e36540278c25073a211204bcb110dd229d43ab88730abe1ffc42a8a8b00922bac587806f051602f404b85e5080607ac56a80f7122e08dc1c0837f099a18ac027803f0df6163c06d862c812f025c79d8cb91a5604c45878b4b194e1c7c037804915d6014c58886e914ea1d5c439855f06ba3a64301876d0ffe2a2c3948e5b1efa1cac05e87611db23ca47ad842904b207ac2a68917046e2b5475783811b76042458886e914ea1d5c1e180ab01bd042672280e3019727d41a1409795d60fdc0374085817a00d432b407189ce262a037cd8f1972180c3958763107e2c3c5a580490ec23b640298f2915d63df40388e99012e3914042805900de2c4469681d50f9a13d40988f5b0eda229419c80cb07020dfc2668cdf1d5e36ec5c68ca708f61f0c0d185b31c9e11bc4338ebb184e3b4461e8b5104da3cbc2d38ecd1d6e3a8c1fc84551a822cf414c88c10c4606dc08240cb80de02145888ad315d62d943b48b0f07b2173c17680bd136a13d4097805904f6051c28f83a9053230a466080830f9e086431187c902561d6c25e84d7058501be587808500b20f6404b8ad300e22d9405e80491db22d04065892307020dfc03784f503e2368c66f8109198609d430e87f317021b0c69a4109961e01bc0298f291d32363c65c86030e561d8c41f8e45194e217c25c876d114a0ce43cb87c30b661d8475780191eb629d43b48ad315d63df45738ae3178e2d2c0848a75014e2b4c3b48aef0e12047c61541099a822f740d1846f1d760a640d588c11e761b0c26a8f4b1e9a28fc1de8a8b0852262c4fa40cb9d5e02145b28b0f07b2173c17982ed017a0ae443980711d32363c65c86030e561d8c41f80971c8a0124653885f09721db445283390f2e1f0c2d980191eb629d40538aeb1efa2d2c3b08ed900a63ca406581091a822f740d1846f1d7609ec28f83a9053214cc2038c291e76020404184d5179226fa065c08516ca2c3c1ec85cf05e60bb405e82b910e629d43ff8059012e01240538ad315d62f1c3b4828907520a64614830501061f3c61586230b560a7c06586750a0a371c1a7411f867e097a037cb41161e29d43ff876900b201bc5698ae715c62f1c02a811f198609d4280861d0fe61e4c3dc411f94ea1ffc02a8a75014e2b4c42a8101047a1874273825f185501be569806e82131ffc3b48aef167a1afc41d880d1856185c0d2829f18a5021604b8e4500e23a645758f7d16ca363c65c86030e561d8c41f8b0f017a01243b08ed900a63ca472d87290212248c1c0837f1d5e02145888d2d02621db4452833910c216cc4338c271b762e3418c8ebb1da230f45a8847b0346393c4c28ea31d6e3b342d38f2f0aca3d6c1ff8a5d0992163414c80d70d69021604289af10e6029c5698bc70ed2047c09380cb0fe6187420a86271855047e4398a8b14ea038c42a823d014e2b4c27384a312c61d3430e8c2a821301c474c8e5b0e52363c65c86030e561d8c41f80971c8a047c69681310eda229419c88610b6604240ea8aeb1efa2d9402487611db2014c7948eaf010a219c4d78c270b9e147c6dd81371c8a3b647948913037204847ad83191c9e3aec4c28122826f2e3429985071876351c1ff8d411eb6144c348845a82473b44156411f80a63ca476c80711d32396c3948d8f1972180c3958763107e025c722804916ca329c42f84b90eda229419c88610b661d845878797063221a46138873151629d40718bc70eae04245758f7d017a2d2c75780851d7626bc1ef8ed10b9e30f45a8811f1a822f740d18e4f130a3a8c75b8ecd0b4e3cbc2b28f5b09920be4016411f967a031c30b8a18821336ec0298f291db201243b080711d32025c65c86031a5604c43b688a5171a0c647228b0f16962d945888ca70e3e169472789851d463af47688c3d16a2396c3948d8f0e561d8c41f833910c216cc4348c27178e29d43ab8aeb1efa3abc0428eb7135e3b342e785a71e5e15947ad82fb05f200b204bcae715d62b8c5e38b65161e02f40248053078633ac42a8085135e26840df83af05fe248c11e809710aa2a2c4398ad309620de409e8407083a10f427b8177117e0d0436184e71ac2269c54782f5147228fc0d681b1000e2caa04bcb0f19d60f0c56980bd16221ffc53a8757012e)) (q (ReplayFast.packedGroup 6 0x193417380130ef9011601e80bd078609ec2da851f081e06cc0c782b1008a11121dbcaeb162d0ed60d38419184e30f44448ce902a60ca41d8c13d06671d2419943a78aba0ed2153caf1162d03463ca826f01a21e0a073cb1d09460bd43ef800508be039a0cdc4ab0335086e5898b0f1026086a04bcf2902660f8404b429795a6215454988e30afa0a5c2e482a70c3a17cc4c143a596320dc417a8a19133a17d21d1c9af134a1fba07dcb1d0ed22a5435f8ad310aa2cf431083cb053e03ec3e087c70afa25541b889a11356255c51b82870d9a1732141cb0f05ea0a0c002805b1ae102d605a8b28837f06fc4db439f90922ce21cecb13152a270c4434211934a351204bcc271e52025c10842e387fa312a01dc2e300750a8e47082a2873323844884069962216bc3a189d100d10e4e2898366808712840a38043154501a60348b10872300fc69940698b5e01a21c7cb130dc22a341a4438b9626202c2c242918bf21ab20fbc1f70521087610e8b10870b396c393835486fb33941374379995a1d4c1b3436f866a1dba1b6cb130de60fca1b3c8bd067b226419e86a486c705cc00d8d2e81e32c4c54680f086bb2c3c4d6804086ab396c18d831d08c62bd21a9ce5b0f2a0d0a124c2490eb109be392895884171d8413741779d3203fc75b8177187a082c1a842a1963a0a8425185f684232bd45038c3d06a233a45e881ad1d6e054c3c18333003604f43698328841708440c4820a81ff396c07f43519e520d3a108ce99163a2f44108820b9cb6082a1a7c181035a054c199813d065207b42bf8f3b15b50d1e32d8346869318d45d3836e868f19642774345952632121a1c92908c60bb2175c2b908c60baa196cf4f06590cfe5788b1686730fdc43c4205983e08120c8cd7b0322019a0fbc9770bf50436006810c835f1c4c0d781f6866b09cc3018952865f10cc798865083db3d540f6432d9eaa1c420a1cf5302850ca67a981ec864b39443fe41539eb6054a0bcc47302f10c76239886686370cbc43342ef88e621a2137c32f10d1025604a826e85db1d3c19642eb8e9e3a9215ccb3f1d49082610487b283fb0ae45894191832207f214ec76905390af61e182bc855b0644156411f983e047a12cc259163d0b4e1a38b0c84b7096c58c4191813a0642164c34d03490b1e5c681f903490b0e48d8cd48547237c305420585460b62010ce5b00420812148c5fb12f20a4215cc3fd0db20bd204ec09d03ed0ad635b8ad314662a2c4e18b2c854b2c4c6a082a4855b14d40ea8066854b075422042a38d72176a14fc6170f8a2eda14ecad30d7e20344aa4295980e242c3af429388e20652146c7d31585088611087d4851335ec6958d8f0e3a2c443aa83e884fb0bc45b142758c3601c2136ca7500dd097e4d783d90eb109662ae83ff16e5093e255843f088a02cc23682da81b70b6460f86b90c41019e6bd8d2b04ce360c58880db085632b45ce8d7b0a3232b455280f280bf29e4085806700be0832123c77b03d62ff211fc9d9143d08ee2cc8b1e81e303c4225423183c6241c589880d13861a24443422f955e264a116c3fd13d908ae5898d47041e17ca07fc0ff1d45085628f83fb11ed07f60fe8215131a2d5c06d42059cb608141a8421b962633ec5874219856e111a10ac89903f9082e5e8836d072a1e843c342018dc20ff20fecd8f1b3232b4151851883ef1c4c39d41f1963229d4499893507e106be0d7826683db3d6c41641e1878626d20e3c92706c5071658c8873154d06fe12789e683730b8411741b7871e0e4459440a3814615120daca930dcd012e58780bd0095002e578800a836321543f041af96ea273204ec13116ea071a02acb1100aa1a6c04e86e4835b22340d1857f1e7506067978180834b396c43084630f85068e5a8888a83032d447a241799d7621aa0bbcebb1da5057e395883482b720cc41a41539efa20ba0a1cf7d0a4104f67be859a826f160c6164123811a19aa020c041162502162dc8084823f17cc418410d80261de2084c83b162d03e63bf8b1c81ef0d5416440f583c22c4a077c8b7163d037e10a8b1681b7025438d40cb894a09f2055c1ef0435025e17581da812b099c38f40858a2e02544d782ee8017002c5758b1e80e326b42ec406f951610a2024c03f0a49002e00580491799014e58c887300e20bd2005cb0f00de2c64065800b029a157c042400b8abe2c3c065806f1632012457583f719d621545458b11078602f45698b410456002c4ec8407080a193412480970579002e0298049161e01bc58c8aeb19d6215456980ab1d3202f45888b410456032c06d8f5b07ee147c0f582591efa2a2c65c86030e5634ac098876d106a0a2c0058e4716963b64284864b048208f40868dbb01be329c38f877081bf3abc79d8e5b161e1d847948b8d0f8633442d98867184e037c4d78517053a0d1206fceaf0ec217843ac8975063e2a6c19440db817a100c07c40cb961e01bc58c83c3017a014c065803d006a09ec20780db00260e04041807d0abe03b407a837881b715d432f8da310c5032e2af8049161e01bc58c8aeb10aa2b4c05580bd0ec2032c7ad83ff01f229740c081ef01ae359a065c0531db22c3c58c800b1c8e32e43018d2b02621db44528b4b194e1c7c11f8e991efa33ac06580531e523b645878b191d5e002c7238cb90c0634ac098876d114a) (ReplayFast.packedGroup 6 0x156c0db408383ba020a075c1dd01d50e4e0ee839281bf077406f421b83ba086a1dac1dd0769043e0ee810e812f077404b433983ba0ce2205c1dd02a50d460ee83508477077411d407783ba01da201caeb163d0ea60ee83a88803077426f43fd83ba1032077c1dd01dd0fe60ee87d8805b077401643f583ba1df21f9c1dd19810fc60ee8dbe87df07741fb43ed83ba252a1f4c1dd19810f9e0ee8cf087bf0774657439f83ba2dca1c5c1dd0bc90d7e0ee8c408683077445742e383ba0d7a149c1dd0bad097e0ee850884b707742a6421d83ba2022073c1dd0a1d028e0ee8506813714fc051809a80772c7c2ae821d0b420034001827b007a0f0c1248b0f017a20543ce840f163a32c4073803a84932c7c2ae8bcd03622c741c1894b001e18da10ecb11163e15741728b1701ce2c744a5837515e21044209819881cf215458f855d07462c5c37482e5078608745e68c8b001a2c3c05e879d075a0e0c073838315a62a2c42a80bb0c6e1334187864304be0ad428f849f092a04fc1a0844481cf03d4073421d95e22c5a0cfc25b163d039e5898a9515a60b8a001cb1f01ce15741d18003162229d41ba8b1d07062a2c42a8b11162e21cc4dd86e9115a23d44798ad312d21d644b8858f15ce200a073cb1f0aba0e8400682e507860eac061877c80072c7c0018b13094e05ec545827b007a15741d0800d074621542a8805b0f3218dc3c48237099a067c4604003963e039c28f800281cf0ffc58f4003963e1574284850707462a4c58b86f3163e0dd458e838315aa2c5c4398987073e092429c880d13da000c3bb861d0a35000e3598189163e2c5c406800302d2172462b80d50439000e58f8375163a2c5c001865d0525000e58f8375163a0e041bf83830aba2c5c001838b01cd09264398ad510aa297412443a3935a18f41d143cd95e22c5a1e5c6810f060eea0a0c3dd028101165868b110962051c02243c990e6228457889bb0e92313a1dec873114e26ec4d787490f4d0b1e30a82c683bb2bac58b406b89ea09ec0f5851f00d602a40a68d95185207721ddceaf0ec21b3a05cc0b910b90ede15780f887672c4401b876a876302a40d582d6874b2c3c63240b181620e1a185c00b015e02a441541bf961e1904185417d935e26942e7406d8a3e0ffc0368b1102fa010a001c51f161a06fc00140878182021a007c00f00220bec0cc4043961a2c4413d804283d30e040f442f785ee1332006cb0d001a004c06086308497092c58740eb963e2c74075894a87432bc458b430b961e253c1854393961e070c664438b892a17cc1d041e783ce1182089c51f167500e6089803884b31d0c39f8c4a8497044c5fd42258aba20dc1008b1c82ff05fc0618b36842712943334083801609ec58f855d0106310431b825881072c7c0418381018201f4109822504950dee2508147082e2a8a159cb0f19722d2c04e41d39622074c1c542ab963a0dec15541dd85ae2a7449e40b1816203e20dbc2b3036e0e32084c77b021106f650d8aaf03f625320d4c1a90e6607740de438b893618ca196c46f08920d8c6c64317961e187c1f68c1f0a3507064c481c10e1d0b7666182dc862305bc2f842dd92fa1a9a163c96d134613ba02bcad309fa015a111cb0f0c3e198c02b420187fe0bc43f48b16837b06f438741ff83fe0b0c30b8222830f28640c38b13191e0bd45248200854730242518b1310aa1afc11e85e107160a8c4d089ab074908b620f831082eb2e4c18082ff0d3902860508145057d039e589817515aa2034585822c814b0b6460f861d15622c74251861d020224e429785e70a86039a03fc6d1058d01ee03f807b0419002e0058b0c8127024c05242a782622c4c69f879b07250a7605f86d1131e1c144e64297963a0abc28540a5814a0832101c203154a28620c9c54b04dd056658884a102b100ee588827b163200f425387bb17d200ec0c94129961e2d2c66c8cb90322108c0058d3e8153147c2d640a1814202a2059cbbd01661f8a005c00b162d02d609481350169096e1ff823684b30554266421b8a3e096206fcce901bd075e57781e3090106fe588827b007a243a0c7caf1162d050e5638b78824f0c745c1831a80131564263800881bf050c56d80de80572c4c54987b10055010658b804115d62c7a020cb1700162c4c54986f30082049c4068a1b041e1afc406876907060dd458e8ae710aa2cf457780c715a618844f285f3053a260c3e089a115c617d2093cb17001601045898b17101a1bcc35f839b1526286c1c18375163a2bac42a8ad307ee08ac122861d1351043e0a180df865a0ec2023c4391d5e3ada020c041162e002c58c80df0786011c16e8cdb1626206c58740df95e22c5a023cb190082011c3a48b1700160db458780bd162620343798a310ed2075c37789af024e0a5c14e404780822c5c005876916261bcc4068a311106037c4008a950d7e20343b4862115d206fa020cb1716320a9c1e180410e922bac4da8b1f0182030c0238b171632010415383c305ba336c3a489b5018a030c0608aeb00162c4c58788130ffe043c3be40479622096c614802c80832c5c0058b13031e0104174804680832c5c0058b13031e1d242e58813151a1bcc58c82a707862d541d583b3018a26bc10d80411102221442586ab0c8e0c5a0c7cb19054e0edc58f83c3161e02f43a483ab1b5a)))) (q (q (q (ReplayFast.packedGroup 6 0x35c00b837f052e273c4218817033a065a06bc17b07fe0a6416b80d71a51005658885ab14fa080c586801506fe0a5c4218196840700b414c8cb3099a359c057c9c301ad000e0058049161e089472d83ff1e5221d46bd8cb90c0602fc58680bd06060e8476c8dbb0aba000c1ff800b0a3e0c0c586827b02f61284054814706f61f8c60682b702a229d42d58197027a0b4c25f4003962234ac53a85ab02621b4403f8b8d040629d472d83ff1e522c341d08ed91b76002c6bd8375070204dc659813d06fe133458e8e991d5e000c2bc8d6701ae02bc0e28989063221543b08ad307c2363c79d89f511e2281c11e8c271366301c61e8889195a06ca101c79d01fe024410d802d05c607cc4898d8f052e065c3eb89cf1366071475782b7179e3a644d788550ec20f841f5820306321d446138359195a281c2ea8889187a06ca0cbc55d161a1e7407f8673103e077c5aa4151961a002c13d814702f61284606851f07fe0dec05481510aba01b40218197099a273c044830907a901260b4816502ce2c5c586830d00ca2c440bd804902b10c4609b81b0861b0c0c58683a10aba2c64006863701d62f32009c01306ea148c2ae81ef06bd0c2e586800b006a15d41d841c1961a070458c406b961a002c03542018aba0802183c65716190c06586855d06150bfe0ee834e85572c4c37983448023004400b82aa81e305a40b280f0815b102c05642fd933220820ffc1ff16390a8e50d82a285370a6c58642058dba0812112c22516190b262e68040857b004c00a8381057906961e881a48587059c1884127824e0d52158c2c30b3a2c7a156c349162506461568190851f168c61a403b80762c32043c087161907a60f48b0c8427154c109417f85f605fa004c28f00110a0641b8b0c80d301a4020427f8c9a2c32124c5571619090635d8040838707ac0ee81c2829f053c02040ff880e077444d40d181a203fa114c361008104be0978b0c83fb0e0c3de418782ce05a40b2848081eb30a412d40a1826e2c5c07a81870c2e25cc569810081030f0c05e80390a3e0b8417382990142020415882fd08b1020628f8b610d3a1334040853d098a1afc47d40778a3e1afc58781ad172221546a389d904b601dc114824103ce133418185d10be6209408140559a5604dc0d88cb902622f943b6833902be36ec5c6834d07de363c5458b11162e1ba45738b0d161e2d2c42a823d0ec20dd474c8eaf17223ca45718af11db2015458b8af107de04dc0d88b0f06ea2e445888b0d084a07f40058041162603d44398c6f01f507f67948b1715e23b6475783751d321d846958be5026e06c465c81310eda057c6dd8339171a2c345878b91084a0b241f08c2707de363c5888b4b1af626cc0fe8d7b1e522c5c5788ed91d5e0dd474c87611a562f9409b81b1197204c43b6815f1b760ce45c68b0d161e2e4421282c907c2309c1e183ef1b1e2a2c5a58b11035a3504653803900ce1c740ed8a07187a0d441dd80ff19ca06dc3b341fd8a260de40ed8a07187a0d441dd80ff194e0a2202acb191c8a29d4053887304da1f0c4eb89f907c2309c1248b1100161ffc0fe8055107a1272124cd7b136606846a0851306f211bc5038c3d06a20eec1378ca70511068658c8aef05b21b7c2e481a1090a08de478898883db2c4c63782a2836f170414041b39e522c64722872915ea1e0c1dd80df038a17520d6c137161a02f458781b0829b002c0a68b5f051a19fa0d2c4ad04fe32020c8cd3f16262f740c8419f99d2054e444840b065202b60568332827b07bc266413787061ef2094cad309e1045e4d78991075904566a08b13001635ec165404180822c32056c1dd027902760ee8b1f0aba067a01dc1dd007502560ee8248812307740cf400383ba000a022c1dd161e2c7c58683c3008a12c424f84a9095a0f3476c8ceb015a329c3898cb9161a2c3c5a5809d0eda057c58f8dbb096234ac04a8b8d06760f3467581a51cb63b642ab8f290a120f0c05e8039061a0c1c72380411ce23abc66880a100ce1d8418e8af5184e24a45038c3d022a3cec22782bf027e2c7c24f8b0d0aae3ca404887c307863b646758e5b15ea1d2411b894b1d5e133474c8761070a00cc0ed8a07184e06cc61e811107960d3a08ac49f163e155c1e18ce9035a054c199813d065207b47a589bf15b6109c044867b07761e0c74c83750a5502b60d98855022a002c0208b13015a2c341e18b0f061a06cc18084271e96127c25684a9194e1c4c65c8b4b013a1db40af8b1f1b76051c6958095171a0cec23d813f008a02f458b85571e521d245788425075a133c76c867d1d5e069445583031d321d841f08c27022e3ca4653871319722c345878b4b013a1db40af8dbb012a2e3419d81a507c2309c4398b170f362a4c09485c703b6281c61e81a302a60ccc09e832919d23cec1fb8aef0be5045e5898d4100160ab40ed8a07187a0d3c1dd80ff051207ac53940ad90e62d3409b8b0d017a155c28f83c3057e02b418084a9095a0c341d68141036502b6586851f087e0ac417f80ad075a2d5422f89af12460c7c4f28d5a822b2c3458f85570a122c3c08b81150ec214c479d8eaf078602f401c8111137e329c3898cb9169602743b6815f1b7634ac04a8b8d0676069479480a100ce117c1c28c271112054c199813d065233a461e8a0703b63a64045894b06ea) (ReplayFast.packedGroup 6 0x44c4d7861f048e28744af40839af634b45f280bf04ce1b445c687611d5e391458c8b0d1622396c3948cd1010630f4503844912523a6457a81211045020e7948b190e523abc7228d7b17ca02fc0af833704ce1b445c687c31cb633440498c270a3e2c3413d814706a20eec5e68b0f08f602f41b38af50f060ae474c8373011611944e080830419021e4b38b1680272c4458b80110602259a003cb170082021c58e8ae300162c4c3798873152621545738007031206341a58a0b015e26ec37a89a1025a0ddc04a861d0025001e42a8087163a001c4d7804100162c4c0da8750800f2c34020800b16260174587809b017a02d402d8107162e04640438b1d014e172465f8ae710e6261c5718a93000e021c58e8206800f276c1b882f50506268451b85f5100e1afc5078ad3000e161c3df8b110c461874081822b043e08e42ff40b580162c5c01f409b808221cc58b800b1626031c04d40b19e76067a057c04111ea23cc0a78571050e1bac0a1409b810e2c5c0058b130082203407d4095962e002c589880d0b15021e58b808712cd024e18e81790ec224da043c04100162c4c02e8b0f0e92021a047cc270051020e6bd8d2f0c5e0b32008cb0d163a1d240418011011e2bc458b408f9b860dd406080c318520a5c016401180222bc458b4011963a020c28e874900222c4458683bf162e0dd43748ae715c6023c53a88730eae01bc1cf80a301ce1dec56a808b01f2092407f8297005a0e1c15b892f0606134c1d785f3135e21544dd861d12c20b543db86b70bf1023e1248b188107259c58b407b95161aa2029c6f7015229da027cb0d09661daa024c80d01b500463a480108053316c0a9401180a62c7428e8375161a0efc0418b0f017a013c5868083161e02f40298b1d0a3a04bc1ba8b17077e004404386f70152022c13d8049028e0a5c16b8437061200c407680b915e2024c6638b55115600a40cd404f9626002c37b80a9011609ec0248147052e368c16b8389041a00c4027807301da02e40e6807b067e072c07e8cc6810f2c5c4068a93161a02f428e8375031e1da46638dc3135e021c4ec83fb1a8d021e1cf8b3b12a225743734083962e0db40298b1d06ea2c340058823052e236c14c405392ce2c5a008c01108062c5a008cb0d00822c7437b8b190022014c586804110462c72029c74916322c340f98b1715e226f2024cb1d0116148c1ba83bf016100fe58986f30239006609f822103cd00560f588a8802725c456481008007002c58683a100322c4401f80bd0992000c00980a90fad000e58683a100322c4401f84c902a205ec001813d099a21ec0578d288007000c58683a100322c4401f84c902a2023c58e4003802a00fc2ae8b0d0742191400c8b1d01ae2c4426481510006173c4d7885515a61d4464588b9032a1af45458209095d00fe00c8b1107422c3c01f82f905f6244c1888049161a002c13d855d077e148c0098401032e021c23b834101063084497812b075e04d404d4049963a2f3201fc0191622014c0bd8b0d007e05240ae816102c6051c0e9403f816a2c3c586803f077e2c745e6403f90aa006458881cf0092157458683a1161e00fc18885cf135e09ec58b83ab0182031406680cf0c6e0b8c56a80df179a025412b877b16e2253c07540b580322c44586855d07422c3c01f83110b9e2f342ae8b0d163a0efc045852301960d0405a838681d70a441c340df84a20a12029cb0d078e084a024c01916222c340bd8158807f00645878b1101ae2c3427a88b100b617f200ccb1707fe157402483e7163a02441bf8381002a035c0018b0d074202545878019061e1dd4315803f00a5006675783ff0aba01241f38e99163a1d8406b872900162c5c00c8e5b002a39146dd8d7b161a0e840488381012a32e430180bf02b60cdc43083e1161e2d2c09b8855047a2b4c0018ed910e629d427581c5025a1754653861d01d604045c6896f0f4a128c18c8c07056a1adc5038f29187a309c0d180df0aba024458b8b0d099209ec0a684cc81bf34ac0338af503661e0c79d83bb047606046c781a1021e3504197409f9e52391457a81b30f0605c41dd86d301bd01262ae891301ae012453a8b0d074207bc0cc81f303d6000c00a8ad30ef62c5c5e68b0f099a13241bf862b007e04dc0298855047a21cc37481c5025a262430e88f109ce027c3f3858e80a729d442a8137047a2c5c3718873046e05ac2f9859300a501260f98b0d074207bc2ae891303322f3458780bd01ae2c5c00c80150ef62154001817d16aa322c3a883cf0092035c586855d074207bc489819910aa05f43a88c8b162e006400a877b000600040d882d88093060c16b8a8b14ea012416c81b18be62a2c0e283e313b506665868b1d077e0dd41db8198821b1574586810d032d01f603e8b0c832f157458683750a46003c1af40eb9af61c4c05f8b0d0da20254159407d818201f2024c8510a8e0e442a84015961a0e842ae82e50786003400a8049161e0eac061863701d62f3206bcb0d0742157458c82e50786003400a8b0f00920eac061863701d62f3205dc51306f101261d08015161e04dc0d840158aba2c3405d801480072c341d0855d060601245878003163200563ce8ceb027a00ea001c00310ea01245878303074215741ff8015000621d40248b0f06062c341d0855d001602a45458a6f1386)) (q (ReplayFast.packedGroup 6 0x3443c1828915ea391458683c3017a00e428f827b007a225c25881470cce103c0728175088a093c0a083ac81171bdc3a5406b88de069a032c011161a0dd466389af07ad017e4908d7b06ce15ac23d4037825e013c2ad803680af051c13d8b6f099500de00581eb162209ec01b402d8e9200b202ac2d9183e1a2a016c96715e20114589800b00ae32e45878b0d065600b405e83d900be015c195805480bf03fc1d485cf13b22a740548b1104d901560088af112ce1d84757837f07020114589800b0a3e2c3458780bd197200b46e18e9919d6391402c83d91b763b64439848710aa011c53a826d038a17cc18185ab05ae0a644c4813f0c1e233446588ef0fda1fd43f980550eae2b5410e4055802207f40228b13161a25a4251858f009e13ea023c1151626002c6bd8d4119720cd43688b8d03f21f0c1f08f29184e147c5868b111a5a004c0ea827b028e368c2898f3b00be11e445e833d137e01aa016c96715e236ec02281151626002c6bd8d41066a1b445c68ed900222c3472d807f090e1ca4794804712ce0114589800b090e147c794872910e604546bd8af11b7601fc72d86d1171a3b645718ae7002229d413687570be60c0c2d5805512ce121c53a87570a3e21cc5458af1161a02f457380110786215401681fd0702133409e8175027e08741de811707920afc56a88c30eb225a42278a4311e623d41228971134e200c1218718805b06e401640559c8a07144c48cd111e223d402a8e5b1c8a334428f8dbb1af600445868375099a04f47578e99027e183c10e8761063a0c641468c27140e369c61e82ff07761e0c57a8cad136608d46c74055873e0b8c0168d8f15aa0a544d98cad15ea24a41058c271db200445868eaf0ec221545038c3d05fe0eec3c18e99077e331c04581f1055e26bc1c6897512d1011e5888d2d1122075405485131c8a015445e833d19a22bd4494820b184e01941ba8eaf1d321d843c18a070776011c1a84065808a2c4c0098f3b00162c344488b1103aa147c79487291b763b646bd839f1b1e233c0088eaf0ec2281c61e82ff19d20eec0a982b91e963d34047837280af0cac0328167012a015a032c967065601145898011161a04b45ef8cc3060633e428f809303fa0e04266813d185204fc10e8ad501360044096806481372c4413d88bf0d86187c492814c812b259c4eb803104d901be26683f4809f002c05484f507e100c60228b1300162c3458880a907e200c4027806e8127004409683e515e2024c1ec8b0d12ce0114589800b01fe173c54e80a916220192049ccc3065612da03cc0d1077501ae4828152809b2c3441183ed16222764136403796be01ac07b8b11003e01341d981d1006e12ac0928078808b011421d8b16810f0f644a18b0e81030f6c42d81ad0b9d01de586824d01ba03643c540458d7e2a340438b17008a2c44040800b0e920254049807715dd024e3a480871b7601146968be500222f3465c81310eda02040058d7b0da22e340fc8b1103aa2c3c3b08eaf1db21afc5468b0d1e52004c03b88911e76351c47d8d8f163239142f989b30e5211ec3e185c9067a233c40b87b504e2024c74c8c2708de281c61e835119d20eec0a9826f011e3d2a04acb0d00222f3458780bd10aa2b4c58b8487085e2c640d583c3006a133422e83af172626bc6b2807c811f11f467240818e92020458b803f00b620343798a31041e2c340088bcd161e02f442a8ad30d7e2a3404780a700ee001c1cc83d9191608cc42285f309020fcc596834b03fa158a047c081008201de0f58011179a01145888b17101a1bcc586851f028e0fbc11a8077051e351a040cb17101a1bcc518820f15a600445e6804516221afc5468aef0be608ac5968081101a1bcc5188011151a1afc39c8ad3041e2bbc2f98b2d04ba128c167803f00b62c3458780bd15ce21cc053868900922b8c2bb81fb045e0b4413082d50c4617d436689a1064622ec08c83d90215020658c8081183e1ec448e8693056e0f02040c887045e29041fd851f028e0afa02acb11161a1d5c6148031009d01160228873163222045868655110a0ba40438b170d7e2a340088bcd15a6215458780bd0a1a322c2f9811f040a3244596814b0429011658b86f30d7e2a34008807b008a05bc0b6816913aa2274259851f15a6313459683770d260fec2348218808b2c5c047820f00160c0c0b28a8d0de6015453289d713b21d2440686bf00222f345698855096e0254022823d03f61dec48b4045810e2c5c379807b0e922a3402a8a6513b2023c181820f001600445e689d702ca12dc04a8b0d017a147c2e4880d0d7e068406a83c3084a0a6c08b82e101020a6402240958a3e2c5c40686f300222c340f483fd00ee0e7a047ca8d162e1bcc02a8a6513ae27643a4880d0d7e004458685f3179a2b4c42a837715de18745878c8b047a258c05e89af12de035402d884504b501562598a4b011e29d40208087161a2c641e18b17149612cc3a486f300f6203435f8a8d0022059c0b285c90e7a1c2c38386a7161e33ac39a885507f601544718081016d023e58b8c1f0a3e1afc5468ad30e6a2cb41f783fb08d22bbc13482d8810f2bc458b408399ca1f0c3da8af505da0c6c047401380162c440ea8b0d11222c5c6dd8013010e147c1fd81ab01520c043a48af11db2020c27a8a9d13ba13342e78b0f0146) (ReplayFast.packedGroup 6 0x2c7428f80b316221b7442a8a9515a6008400f83df101a1afc2c4822f047a2474344401f80062c4c58b8f3b00b2007c011802b137e3ca42d08ed9004a0cc40b98dbb005a001c6bd80031a7e0b2c1ff80b3162234ac5f282c50da22e3472d805719720a9c393807f003a3a640ed82ef184e222458e81eb1d5e00ec5038c3d013d0166577822a8043000c01583ff01662c445898b170041015e001802b07fe02cc5888b13162e1b74409805705562c5a02bc8950006007458e8005162e0bd42518615135a215456986ed030e0ddc4b5402d8a3e00ac1ff837b0059014e5898b1710261bcc1788b0d06ea0dfc65884cd163a24bc1818b370c1a2a2c02d84f90259013e58682f7092d01360fa8d0c805b000c5898b170de600b458b8b13101a2a341ad4047818a2d4c040402d9622000c589855d161a0bc401685a1003a172c46a8b1d161e02f4212849707b20bf4050403d9626204c2bb80f1183d00de043877b013900c629d8320805700ac0018b13162e00dc0018b13152a21542ae8b0d00560e8c00e8b1d0b42001458b8ceb161e00c40f1891d06d60da437e8b10806f00ec3bd81eb101a1bcc1ce403196262a5458789ad1026172c3768bdf00c60d72015c00300562c4c1f786068057000c589860708122c5c406801d163a2c6442185a10aba2c343d8802b006e128401e8b170006007458e8031163100f601e8497196209f201ec4a1161a02f40018b1315262c5c37988730812007458e8023004a007c2ae8007130e02a45c3827b0552163418780ab03de055c48b85c9014900e65898a9515de08c201bc01d163a000c58b8b19162200c6589806103ad00760188b1700162c6401c82e105ce0a6401b8af100220dd45868749198e0fa4486801c807300c458b800b16322bc401b874909d900de0188b0f00222f32018c5a10aba0dd458683bf001e00c45aa82f907fe0fe2018cb0f0aba0dd4586800f06822b540018b13006207ac34f810c80632c4c54a8b170dda1afc33c8481000221441fc8401047d00b658c849f0629008654a81b68027002c4b380410a3e2c340448af116320f0c0168b0f017a1d2408880e90026363c12a81e7060d004e0168b0f15e2259c5868b1919d6396c7238c1b197201040098dbb194e019c57a8d2b17ca04c43b68d7b00fe1d2475783950da22e341c28cd1173a3b6458886e900221c746728343140e30f43638037135e011442a8d411916008417583bb00620d4201bced9161a0f0c7578ceb1cb62bd46688343140e30f436380bd075a09c4174807b03ba05da018ca711386018444e402d80222f3200ec51f00fa028c07f84051395006e0448aa8802f08345b882168027002c4b3851f161a2c641e18b0d008209ec0448b19028e29e4070400b8022029c2438039162200b44b38dbb15e23b643a48305008a2c4c0058011161a224472280131cb63abc5e68761161e02f404583d900b2277474c8017008d004e0188d8f12ce011458980391a1e2c344488e4500263cec5888d2d15e23b643a48dbb008a0454589800b1af61b445c68cd1136607e43e18f2903aa35040088eaf0ec21f2c152836715ea049c6138037003600741b186d3010500de00887611d5e3ca46dd80451626002c01b87611d5e147c586827b028e2e740448cad041a2bd40398929140e30f41a883bb0f063a641df837511b6014c1c640379252281c61e8ce905fe054c1dd8ba505722a944494031808a2c4c0058b0d0072224472280131e76259c28f802d1b7604546bd8d0f0da22e340fc8b1103aa34b45788ed9178e1d2400880370062319c02b8e5b1d5e29545258a5b1d3202343b080e300be025a01cc02d0c3a00b40b28c1f008a2c4c0058967007207ac008802d124236ec5e38ae315ce1d246bd81151a822c3465381af0da22e3401e812300ca00b40088ca7007a18044b38dbb008a0454589800b1af635040d786d1171a07e401c81eb0ec22bc476c8bc70e922c342438f290476013c0268f3b1a563a640388b4b017a33ac72287c300ee29d4008806a80ef32e41b28067174a03cc2378193076901c60088b0f1799019603f826d13b2147c02b825b1a562b5413a8101161e32e44b881f71696019c2a5806480d701c43ab825a807b00b46dd8045022a2c4c0058d7b1a8206bc3688b8d03f22c34062863b161e32e43148b4b032204cc01e4065864a00443b08eaf15e23b645e38749008a2c4c0058e5b070a0d4c2438a071e5230f40268c2706a23a6403c403d807201145898b0f0516004401689210ec23abc5788ed912ce1d245868ad300ca3a641f0803d005a259c3a48af1161e00e40228b130516002c0f58305161a0f6402c810506ae2114113807705e603d201ec1db151621cc243810110aa281c7948973010a30f411d8c27174a02c201cc011179a00e44b38dbb008a0454589800b1af635040088ca7035e1b445c68d8f136607e43b08eaf15e23b643a48b0d161e32e43148313169602f467581911b8639143da81331d320cb40358a07187a1b6c7228ad3005a187400889211b762bc476c8749090e04040e2835112de301c1be83ba807300b44b38dbb008a0454589800b1af635040088ca7035e1b445c687611d5e2bc476c8bc70e922c3472d807f090e1ca41368bcd1e5227645878cb90c522d2c0c880650e4e0e1474c8c270892281c61e83510776))) (q (q (ReplayFast.packedGroup 6 0x1c6bd8b1715e23b646dd807f0da20f845c68c2703b600a2001c749000200445e68001162e002c0038b0f161a02f458c8b1715e20af41e18c29172a0694173803317420eb41ee825311a2106c1164001800a007458e800103d600ec0018b1916262a54004818510e6261c007813719622c440f640058a3e001400c8375163a005c006801516262c5c00d8229003e128c02083ff026e2c441788009030a157458683c5133626741268b0f10260084589881316221ffc1148041163a062c1208031156a26c462885810bd21e04372402183b22b545638ad104be16043bd802108d5001600f8017001a00545898b17003608a41ff801906ea2c7409b800500120b245d68483054100861a3892c803f005c588801b0082003400a8b130012061453a806880370014000855d161a0e2c11a40198436000200bc009000232c410d4005802e010400682f1000207ac0868b1d001201d40a5801516260614002855d162e2c341ff8ad30436245c0a2814706fe13345888229125e009c3ff86e50a061d143a0801903b22b9412082c713620a1a00ccb0f07b235c200bc00d05e200040f5810d163a002403a80050aba2c341ff8ad30a3e086c48b814706fe1334588892f004e0064000821b06fe0e041ff81eb001a0bc40868b1d0aba245c00a8b130012061458b8b0d07b20e5c5878813151a005a00cc3ad003600240c2800d002a2c4c58b88130a760e3c00c401b961e02640834019963a128c57285eb11ad0056178800900022c5c38b8b1d03d60432006caf1162d00261ff800d163a002400081eb0076000c5898b19152a2c5c43986f3130e003c09b81ed001e2c340048007162209ec0008003162607ac01d8b1900ba2c3c0f4855d06fe147c1c589410b19003e10d800080130024178800d163a00042ae8b170fd20054020800f0435005600a8009162e0bc40068b1d0aba1fa458988130de62a340008b0d03d6147c1c5821b122e0e041bf8019002f2b4c497858d18a20ab406940158aba0bc40f28001000a2c345a983b9078e00540068b1d161a0f0c58c82f1162e15743f480090002003c10d401583d6070c28f838b043614dc3c883811652079c0378277005e0052007cb13162e003c18784f300a62c42007cb170c1a029c589881300020aec16e85c316222c4c1ff8a8d01de2c74658837f07022c5c3798b0d0c4a182c361804d058223fc266400985e2157458b8b0d161e02f457883d3092e09341e381e50aba00040e18b0f00120f6458680bd002e012c002800e802f07ac000400f96520e4c08d805105b604e4266400d81de00060008b1300050006569801b00022c5c4068b0d001a1afc00b8b110b4209ec00f8b0f009e2a34011800d0aba000417880171622168400f8b0f009e2a3409d8b0d049a077c6758b19092e32c41ec80bd04f62c5c57786bf0042003c00d880d064e29bc0ff8be103521a8c42686f105ea08bc1ad8d2704f20674218402380da2ef437987690379007e58b800d0036007a00bc00d00362c5c00b801f8c3e313401e4017801e006c0008b0f161a0bc42ae83d9017a2c5c15886dd0d7e20341cd825907310036007801b00022c5c406855d161a1bcc35f800d005a2c4400f800f179a005c5788b16803f008c0158b0f132e26641d3839b003e024200bc00f0aba003400082f1035a2c3c1ec82fd026e00b45888a75162e2bbc3798021101a0014586824d006e0c0c00b800f014e003200bc04900aa188c12580c904d6037422f80d9063e05140128016806f003c006801b099a0c3c0538b1715de1202016c00d162e2bbc007801b161a1684053803f00b605fc01584cd061e1202015c001161a008c31c400d800215745868b19001a2c5c379800f003620340158023026e24944d68031157a2854156402b961a2c640008b0f19d62bc458b400d9622168416f800d196200dc3f540258ed201a414f872e80472c5c161861f00020bc42ae86f3001e006c4068b0d1ac6257c011855d0ef60242011c02300022c342d084968047198c1bb83170a3606fc1d2826304ca16f459a81c90376031424c81e10ce10086007800105e22c5c406855d161a0dd41408b0f0c3e358c331802106ea157456a829280430b0c1bb8129062d003e2ae8b1d06ea003c56a8292801f2c7400082f106ea2c342ae8281161e358c58b86bf001e071c111401b80020bc42ae8b17161a006c100800080372c741ba8281161e187c6b1801b0e5a003c56981c70445003e1ba855d162e2c34007810d06822b54123401b962e20345868669008e19f2000c01d163a2c5c406855d161a000c54a800100761dec379885515a60e8c4af8bcd161e286c55789e5042204dc3ce4001803a2c743b08e991d5e000c69f8bcd19720dbc0038d7b1b7609cc03f83e1000a363c301829d171a2c3458780bd152a21545698b1715de1afc72d880d0aba2c642d0831900723b645038f29085a30f41ff851f003624441cd8a1b0b920084001891100b62c6400e8b1d000e2c34000891d10de0a8c588827b015205fc03682d68043307c55781fb045e139c25185d5107a15a46a781a3177a2c4469582a703663cec4fc86d713b62b0437f89af0381006e28f83ff162e2c3436e8185120e2c442ee804300020a6400d401f962e20343bd810903f61c04381899518d500160028b1700062c4c01583ff003a) (ReplayFast.packedGroup 3 0x396c0058e4710f22e346688d8f13662c3c5868b13163222440098ba50daa11245038c3d034602b41948ce903023cec1dd830b0f0634ac05d8af48007001c6bd8b1700022bc400980111b762c340f5800300122c4c6a08115000a00245898003162e00045788011161a002c5e68b19161e02f40068b1102aa00d43a48306800b3ca41f7851f1e76097c0058bcd10aa08d458c8b0f197204fc0a383c3112202f419a827f1a5614342898751174a03cc1b38004801b2c340008011179a2c3c05e8b1700162c641e189c310aa2a2c57886e914e21aa403082e9113a1434645400980020112002c00100221d84757801d1d32)) (q (ReplayFast.packedGroup 2 0x2f32002cb170002002c58c4003800201140018b0d000a2244589400580022c5c0058b188007003442a800100221d8458b8b0d00162c641e18af1179a2c3c05e80030ea208f44d781370e920eba001cf29162e00045788ed9003a3a647578045022a001c6bd8dbb1a82000c0088bcd19720cd403f83e1184e) (ReplayFast.packedGroup 0 0x58b8967000200445868003000a2c5c5788ceb161e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000808000008000001000000000000020084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000808000008000001000000000000020084000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000808000008000001000000000000020084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 156, 183, 207, 215, 231, 235, 251] 0x800088000808000008000001000000000000020084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
