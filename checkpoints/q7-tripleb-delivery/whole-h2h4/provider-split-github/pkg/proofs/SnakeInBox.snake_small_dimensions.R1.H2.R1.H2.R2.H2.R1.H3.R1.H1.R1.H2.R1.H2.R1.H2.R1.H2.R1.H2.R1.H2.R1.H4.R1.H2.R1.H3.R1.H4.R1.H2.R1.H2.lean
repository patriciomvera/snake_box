import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1822844e899) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xc3d802fe)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d639471863)) (.fork (leaf 0x1762744d88b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0xdfdb836e)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ce2bc53827) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0xd2d9e33a)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de39c638a7)) (.fork (leaf 0x14227c4b81f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1622bc56891) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x12a824)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f636c6989b)) (.fork (leaf 0x340580a012223846010) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19416825)) (.fork (leaf 0x1722dc53897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xcb58f240)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1422744a81d) (leaf 0x13683c))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1de39c678c7)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x1288a0)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1722644b889) (leaf 0x133836))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762bc568ab) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12581a)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xbc5712e0)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xa21342580d) (leaf 0x6a054)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x12c8a8)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23646a899)) (.fork (leaf 0x16224447889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14e29451883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xc758730c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x17627c4d81b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1de3ac578ab)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0xe2dbe37a)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45a839) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1622a452889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xd65a5348)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11b806)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x1488e0))) (.fork (.fork (leaf 0x13623445883) (leaf 0x12b826)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xcf597242)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13783e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1d239c728e3)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x2022043e841) (leaf 0xe7dc838e)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023846c8d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62b45588b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xdcdb2362)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4e891) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc59893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0xf75e725a)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c22844e891) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11f88e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1de39c578a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba372)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e2644b893) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba16c2684b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15229c52889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd4da2246)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17e2844f81f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb5563234)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x15226444809) (leaf 0xeddd4254)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f84e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xcd593242)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13a2544681d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1be36c678cb)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0xe6dc6250)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2ec5589b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762b4558a3) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xdbdb035e)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11d80a)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a224446889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63ac6586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x120890)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2744d895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ba354668c5)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5388f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0xe3dc037e)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1722d44c839) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1d22c454889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xd85a9248)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb956b236)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5602c)) (.fork (leaf 0x1822c456891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19623c45883) (leaf 0xf15db256)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2744a893) (leaf 0x131832))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xd159b244)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239c53867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xb155b2b4)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1468dc))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xe9dcc252)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0xdedb624c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1822844f899) (leaf 0x13c848))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11e88c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x1722d459895) (leaf 0x14b866))) (.fork (.fork (leaf 0x15e2444788b) (leaf 0xf95eb25a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4788b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1422744c821) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xc4d82302)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b4558a5) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0xe05b9370)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744a815) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xda19426845)) (.fork (leaf 0x1822e45b8a9) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x123896)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1be2844f88f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xb4561234)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622bc56831) (leaf 0x1478de))) (.fork (.fork (leaf 0x15224444809) (leaf 0xecdd2254)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 17 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2dc59897) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x121812)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1a233c668cb)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1458da))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe65c5250)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644a889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2ec5989b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x142854))) (.fork (.fork (leaf 0x102175) (leaf 0xdb5af24a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xbd5732e4)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x72064)) (.fork (leaf 0x16e2d459893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0xf45e1258)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 12 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b23544c859)) (.fork (leaf 0x14224446889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d638c6586b)) (.fork (leaf 0x15629c51883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xc8589310)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1722dc5a8b3)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148689288))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0xe35bf37c)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20238440861)) (.fork (leaf 0x1722d454839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d22a452889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x124898)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xb8569236)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x13623c45883) (leaf 0xf05d9256)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 18 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x10a16f) (leaf 0x122894)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c638a7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1de3ac738e3)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x2023f47d8f5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d693524))) (.fork (.fork (leaf 0x20220430841) (leaf 0x1298a2)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d88b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762cc5583b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0xdd5b3364)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc157b2f4)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x11620c05803)) (.fork (leaf 0x10f1b3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0xf85e925a)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1822844e821) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xc6d8623e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45a8ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x146685508))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0xe25bd24e)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722a453889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd5da4246)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17e27c4d897) (leaf 0x139842))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb6565234)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c457891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xee5d53a8)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 17 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a626c49883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ca2d452825) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xce595242)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1b235c6a8d3)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0xe75c738c)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2ec5583b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762b45588b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xdc5b1360)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xbf57723a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1762d459833) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x12d82a)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a228448889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xca58d240)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea39462865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1ea3946a8c5)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c45788f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x102a03) (leaf 0xe45c1380)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x17e2f45d83b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xd95ab248)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xba56d236)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x5a034)) (.fork (leaf 0x1e22c456891) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf25dd256)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140850))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd1d9c336)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14227c4b88f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xb255d2b8)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1622bc568a9) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x14624c41803) (leaf 0xeadce252)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1762744d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x10aa13) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0xdf5b736c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1822844f891) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xc357f23c)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12222408809)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x12e8ac)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x19222424809)) (.fork (leaf 0x1ea2d459895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1c22844e899) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xc4581300)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15a2ac5288d) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x20230440841)) (.fork (leaf 0x1722dc5a839) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x123816)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de39c53867)) (.fork (leaf 0x17e2844f88f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11a804)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14785e))) (.fork (.fork (leaf 0x13224444809) (leaf 0x12a8a4)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f636c6985b)) (.fork (leaf 0x13625449883) (leaf 0x130830))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xcbd9031e)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17a2844e88d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e2bc5582f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0xe5dc4250)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1b22644b889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62f45d83b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2b45588b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12589a)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xbcd722e2)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0x6b056)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0xf3de0258)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23646a899)) (.fork (leaf 0x1a224447889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16629451883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3a472865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1f63ac5d8ab)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0xe35bf24e)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722a452889) (leaf 0x141852))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x124818)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xb7d68236)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x85)) (.fork (leaf 0x1822c4568a9) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19623445883) (leaf 0x12b8a6)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x108a0f) (leaf 0x122814)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1378be))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1da3ac728e3)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2022043c841) (leaf 0x129822)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d893) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762cc5589b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023c4688b1)) (.fork (leaf 0x1762bc558a3) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xdd5b324a)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1822844f89d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0xf7de825a)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23646b899)) (.fork (leaf 0x19e27c4780f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x1722d452895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14227448821) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xc658523e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x12781e)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x132834))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd55a3246)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xb5d64234)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc54831) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19226444809) (leaf 0xee5d5254)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16626c49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x620bc1682b)) (.fork (leaf 0x16e29c4b837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2b452825) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xcdd94242)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0xe75c7250)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xdc5b124a)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a473869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11d88a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xde17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0xf5de4258)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16228448889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xc9d8c240)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1da394628a5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1da394668c5)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622bc5382f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0xe45c124e)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45a839) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d22e454889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xd8daa248)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb9d6c236)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5702e)) (.fork (leaf 0x1822c456831) (leaf 0x149862))) (.fork (.fork (leaf 0x19626c45883) (leaf 0xf1ddc256)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xd1d9c244)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14227c4d897) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xb1d5c2b6)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xea5cd252)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10415f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762ac4d83b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x143856))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0xdf5b724c)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1c22844f899) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x12e82c)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 13 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b859)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb615429813) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a895) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1822844e891) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11f80e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d639c71863)) (.fork (leaf 0x17627c4d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622b44682d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0xe0dba24c)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xea1942a845)) (.fork (leaf 0x1822e45b899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da394668ad)) (.fork (leaf 0x1101a7) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd45a1246)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xb4d62234)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c4578a9) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19224444809) (leaf 0xed5d3254)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f636c6585b)) (.fork (leaf 0x13625c49883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde19c17827)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x121892)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da3ac668cb)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0xe65c5388)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1722644a889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c4778b1)) (.fork (leaf 0x15e2b45582b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xdbdb024a)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xbdd742e6)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x79072)) (.fork (leaf 0x16e2d459833) (leaf 0x14a864))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0xf4de2258)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be3746d85b)) (.fork (leaf 0x16224446889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d638c5586b)) (.fork (leaf 0x16629c51883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x120810)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239462865)) (.fork (leaf 0x1422744d895) (leaf 0x114621440))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec5b8b3)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148689510))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0xe3dc024e)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45a899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722c454889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xd7da8248)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e25c4781f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xb8d6a236)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x87)) (.fork (leaf 0x1622b454831) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x15623c45883) (leaf 0xf0dda256)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x10c16f) (leaf 0xd0d9a244)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c63867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xb0d5a2b2)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14685c))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xe95cb252)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d639c728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x134838))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x12681c)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227c4e821) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11e80c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x1722d4598a5) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x13e2444788b) (leaf 0xf8dea25a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c4c859)) (.fork (leaf 0x14224447889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1c22844e821) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xc758723e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822f45a89d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144858))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0xe2dbe24e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xba16c2a853)) (.fork (leaf 0x1822e45a899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1d22a453889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd5da4346)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xb6d66234)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c457891) (leaf 0x148860))) (.fork (.fork (leaf 0x11e23445883) (leaf 0xeedd63aa)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xced96242)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1de3a473867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be36c6b8d3)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x10d1fb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe7dc8250)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xdcdb224a)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4e899) (leaf 0x128649276))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xcad8e240)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca31452865)) (.fork (leaf 0x1ba2844e895) (leaf 0x115623444))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1be35c678c7)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622bc4782f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x104a07) (leaf 0x128820)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xd9dac248)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d239c72869)) (.fork (leaf 0x17e27c4781f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xbbd702de)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5b036)) (.fork (leaf 0x1622b448831) (leaf 0x159eac292))) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x12c828)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722dc5a899) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xd259d338)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce38c53867)) (.fork (leaf 0x17e2844f897) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb2d5e2ba)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c4578ad) (leaf 0x15069928c))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xeb5cf252)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62744d893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0xdfdb824c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1c22844f891) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xc357f2fc)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x1322240c809)) (.fork (leaf 0x16a2cc52895) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0xfadee25c)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4d40bb828088db1e243c589f288d712bc53e84ac88d304dc140446793b21634546858a88cb04dc20a828103761d62231c845109a2784102823e88c306ec140445f83ee0a0222ec77b154a1de21fcc3f913c1116e0ca826688971c64491443593b21a2c2b78434888f0d1c4f344458daa1d6a21ac9d907e224f42c6442f838a06fc12d442d8fd606643f84129824e0474092812904b626443168001085714f4133442993b614ec2d744278566147c2b58518884b278c37c87ea8847057c51e8158883f1fcc55187f0883b03ec4ed441b8c9e176c36044198c9a105220bc77d15421e0220ac78d0f0e0a02209c73312aa1de2208c29706de0d0a1edc7fb07b5103e12c823f081b083c108825a87f30f4c3e583db8ffe0a021ecc9db0b722a242d943d7930a0d2a1eac7a70f52099a13ac27513c61fec3fa43d393c21f1c0dd87ca86bb0d743084207840e080c12d43d183960dea1e7c20d0416096a1e6ce7f1d1d0dce1b98cd887970dcc66b43c986e633521e3c37319a50f161b98cd085d70bac5f543c385d62fa21e0c2eb17cd0efe1758be4877b0bac5f1430d861a2f721ddc30d17b50ee61868bd8876f0c345eb43b5861a2f52189c313177d0ece1898bbc87630c4c5dd43ad86262ee21d5c313176d0ea60058bae874f0cbc5ae43a3865e2d6a1d0c32f16b10e761978b5687330c1459d4317862e2caa1c1c31716510c6618c8b1c866f0c6458d42fd961a0cdc17e8afe87030cdc57d404593a201121bec6fb11910dee128823e86f314d42db437789fa13fc4f943758dba236c3894373999a00046674371978214ac5e143658c7618f431f864105021e843d189f286c703dc4ed40af93aa150c0574355808600fa1a0c9d90b2629942c8433d96662cd419dc44513b90c7622d89e286272ecc1598bb4861b2f445e9854286072f045118bc285e72fb45f780c9819203544ec856713b50bae5ef82b917c10b8e5d08b9f143a2dda042c0851715002e0058b9b17160b9c0058327065e2e6c1718b4d16ba2dbc005832f060a2e6c1718b9d17062e145bb8b6b16b60cec5a542e796c228645b142e397162d0c5068b4480170cf4175832f16be0c9c5a8831d16820c5c598831305ce0bcc181830d05c6002c7468e8b1581002e0058ace85c70b8c56e430d861a2b9a181c30315e90bce1798b0485cf0b9c58a431386262c8a175c32f064e0c1418b831916e62dd45b18b5d169a2d3c5a28b3d16562c741a082fd05d62bf457f8af915da024c5754341961a132c584433d865e0c9c1828b8717122ddc19c8b6f16ba2d3c19dcb3b1666282c59a433996ee2d845098b62866f0cdc574828315d50cde1758aec865f2d4c15b8b54864f0c1418e8b3e860b0c9c197830505fa0bac5878b1116122bf457f8af915da0244575432f86322c7a193c31716590c7618e831906262c8218ec317165d0c6658b800316310c5e59282b1164d0c4e173830516250b9e17982e716050bce18182f315e50c0e186830315c90c3618683131d163a2455f431380162b32186c2e315b50c1617382fd16010b9e17982e715e10bce18182f315c50c0e18183051d123a1c55e430580162b2a181c2e315b10bf617382eb15dd0b9e17982e715c10bce17982fd1d0e3a1455d42fd80162b22179c2e315ad0bae1738adf05d60bcc7418e81156d0bce0058ac485d70b8c56942e785ce0bac7428e8315710bae0058ac685cf2b54171c9d515a1002e4e88ac280130024531800a85c30024530800a85a3002452f800a859f002452e800a859b002452a800a800f0024521800a800b00145018006857300145008006856f00144ff8006800700144fe8006800300044fd8002856700044fc8002856300044fb8002850700044fa80028503275c4e989ee84ff27544e889ec84cf274c4eb89ea84b727444ea89e884af002c4e78008849b2724005423b937e002a11cc9b7001508de4da800a84672664005422992e6002a10dc971001508664b7800a842f25a4005420192ce002a0ffc873001507e6438800a83ef1c4400341e38e1e001a0f0c70d000d073e385800683771c2400341ab8e0e001a0cfc705000d06663818006832f1c0400341958d96000a0c9c6c9000506463638002831f1b0c001418d8ab6001a0c5c559000d06262ab800682ff155400341778aa6001a0b8c551000d05be2a780068287153400341418a96001a09fc549000d04f628a800282771444001413988de001a09bc46d000d04d62358006826711a4003412b88ca001a08fc463000d045e2308006822b117c0034111885a000a086c425000503d620f800681e7107400340f18836001a077c419000d03ae20b800681cf105400340e58826001a05ac411000d02ce2078006815b103400340a187b6000a04fc3d70005026e1ea8002812f0f4c001409387a2000a048c3cf0005023e00383cd0009023600383cb0009022e00383c90009021e00383c70009020e00383c50009020600383c3000901f600183c1000101ee00183bf000101e600183bd0001015e00183bb0001015600183b90001014e00183b7000101461d58008807b0e9c004403b86f20022018c33b001100a61408008803b063c004401b8166001200cc0570009005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x16362c689d88f4322ac4f2476b85c2270a308c7f113c510c63f589e2801300244e6441f8c2227721fac8a113c90d161a289e68763107c4f143af856210c21d0c009075d0c664ec8565127a1642173c9e5128e1874284402b80560fd44ec4061876201845d48b9f09ee2e82030c76b07422e2c17383a117161dac030831916fa2d941ce850b067a0e0c19b86ff07022bdc5028af885cf2ddc5bd82e7063101865b0806116c51e660bd816083b7363c2ed8d9081d303a44ec41d583aa076c12d406d80e201b412d47978d0e110c259425f84be20bc120478193b6033c05283628b8b308c2e28c2485230a4412d438980120e241d7437993b616f41bc477b92ae1dd64938aa7123d1bfe37f8b0a87430e845c946c98d92394a3b8c6c91ca11dae1d08b94867b0cf459b450b8a162d1a3b4c9e10dc2211c3e345b18b62276a3abc9dd0c7e18523aac9e104be1b843e747539c5e256471841fd9a7a07f469f464398ee190c63c475193ba18f429186188e7f363c4008d908e7b32cc35b8cb08e77321463b8c79147d1ce669e878f1a7d1cce11e8a11048d1af620a86bd050103fe07f89da8e23090c524823c8e1f257c302891e8e1b1ff43fc89f28e1727940d78359054d1c261258269048d1c1e19180bd05dd1c1639383e90eb51c0e2b5857104cd1c060b381568977059c0ab8497824e049412d427184de09c41eec45909c10ea64ed853f0b5d0e8e116880113c10e662bf858104cd0ce64f2828d05f20a9a197c28307b90c9e2bd857504cd0c4e0f881e904790c3638c89350ec50c164ee8619150a1852181c5210c210bae29b863d0c6102163d787ad04cd002e181870105d60c3418b8bcf06260e8c1cc800b060a0c9c1978baf173e2ec45b08339010a2d8c5d084971669021659d8b4f010a2d8c5d084bb168902165ae8b4b16b62dc45c18085172d0e661cc8b6b07520b8c5bf43a387520b8c1d18b831732002c5d8470185e62fe2181cc0d18161c045fd830317f91c0618b8bcb07760f0c1d9c2f317ed0c5e1d9870107422e6418b83a317091c065d683a117262e2c5d58ba1143e2e7a1d0c31717022dfc19c831985fa2d9a18bc2fd07322db217ec3a10e021c0c18b83190dfe0bf2381c33d16711c062858b488dff2c1c2058b088dd332fc0038cc08dcf33e40028cfa8dcb341c38e8d088da3370c28a8dc48d97389449f8e268d93279c727835b1c991b1e73782e11ce10e9e73b80091cf10e8e1cc8b71074e142c1938b4c87330e8c363833d07311b1e2858b4a8d8b278c67586fd19d91b0e29486108147028c08180fe8d7f276c083802d0839142e5a1831d168914165cf8ba10a16141414040fb87ca12ba07bc725106e0f9c3ad401b93b603dc00d80fa8b6b14d42da46bd8db61d8a35dc35b06991ae631f863d0829068e00081c703451ace3cc89f28d471de43c183ff0ce60a043c989f28ce71e4433941a38346066a34fc43d0c3519de30b89dc85ab382416a8e0a8ce71e5c140466d926e2492333c47507ca0f72332c47308ea099a330c719126a249232ec42904cd196e4ed85b30c9a03d4140465793ca229c54e88a88ca7192c327846c8ca31f144f0460f8c1e2772326c9db0b5e05042d9464b8ca6195c20a462593b61ac429c85ae86b70d6c30e89e486930d244f346218d56138230fc87d10fe099a2c7c58f13b118764c189dc8c1713942fe860989e20a02303c07304de0902302c72b0e62099a300c29f053a096a2ffc2f505fe27c22fec4e5022a13822fdc7c713c1142645189e488bf278c3fa845f0fd5141e283850913e5140e46e88d911ae236c14085010a0627ca2fcce0911be382a2d7c5af13b517d60c085f38172108a2eec439095d17662ee85d913e517b638f82668bb7203c40482808bab289407e45d38c9627ca2e8c8e111ce27ca2e5c7ef13c51726442888304cd171e390875a8b8730a461f45bf889a18ca2dcca6d09d516ae3fa8a790fdd16863e789e08b3f1bec4b1845c8b370a1c2884191832206543ad44c18fea29ec3f944658982119425642d785ae27c22cac9db0202289c20e4589919a2a8446844d589aa27622c3c53b1191155e3ce85568acf38e41678e3a8ac728e40ab445f823e117a2b0c179094d157e37c88c88ab70a341a645599c12382c47688ef0501155e27a88748aab0a0436d87ce8aa7278c42e841e8aa30a1c4f2454f8482293c11e454d8aca24922a5cd611aed15266e782cd1ba1149672c85248a8f21944f1454594a20d2a2a0c28d06891346268813f119d130e2618e628a4b130c73042218442278228bc8d911ae27ca28ac86b13c5144e391875a8a230d641a644fd89ce29ac27444dd93b21a2c27e41b18362137227fc63d0c6d13f62b7817089bb1b944f2417193b2163c0b8858c89a313444ec44c18266130226ac18902ee162a24fc499093e139a260c4c1050104fe09f89d889a721bc20484bc89a3062c0bf858a899b213441b823e893b118c24e846a898311840f08758866717a428c422393221302058c333016108861108a470445118609984608997276c191841c899338241698e0a898f1d6c5528758898b202c4f944c39cba0b4472f413f827e05042c544c18a7e18b225fc78b12821d7225ec4e114fa138a255c47f095d04460888266894f04740aa4463906e118a080c10113b5127634889dc88df) (ReplayFast.packedGroup 6 0xcba2bbc5770ae6099a061c0c304b525063bc877d032e196a360c56d0ad2099a09cc13702721b0248ac3e9065d1fb64f0843b1302278437087ec921710fc27784b289ff14dc27f490385021054378878291ff27943d087ad0dba23f6293828091f71eb40e7850891f3149c30948e990f221ec13348e38dae1b32470c6850ade19fa46fc44d0c7e231e31b8a8b0c651876034861c918b236c45dc8dd050117564ed85d508390a462b7893712550a3e1478290916f06840cd48b58042019c05d87b88b37166c4f348b18246048412d48af834a066a052c0a50f7d0a6e14d829904b5040e081810704fd18760bc8167017205821b0c61d06c22792455c02301ae1ee2400c487075d1fc60ee81df04b51916236864508291fbe37a86cc8fdb278441785fa8fd737ac6ff47e99bd637ea1e3cddf1b760f1a3f2cd951b4d1f8e6b58d848fc335ac6bf47df9a8635623aacd191a591ba668c8d328dcb1ba4372473d98fa324237fcc7d192d1b9e1da8c668d97314463346c998a231b21cfc39f187d0bce1798c1a8d8f300460d46c585e63052346cc011829155e2ab87f11b51155e20d87ef1b2d106e20d87ed1b01106e20d87eb1ad9106e1e287e91ab50f161db873d1a890ede1c186e71a5d0e0e20d8383076e0f14671441b8d8a346a1c1c41b07061f94654441b88361f8c649441b877a1f8463f43bd876a1f7c63443b5876a1d5462943b5873e1bfc620439f86aa0ef4615435585e60ed460b43338562004c1e7835485e70eac1798c02803f003c0068283006a10bc00f42cd90820b342ab42798d4609e2003c68d000e106a13ec57310f60acc29d85210665012e13e804a84f70e7c13d42fd85fa200219ec2fd171e0cf43658ba687570bf41d586c71721159e2b386c88ff3159c3fc47f38fe61fe2454ce071c2d229e7028e16914b381c70a48a39c0a3852450cde51bed227e6f28df4913736cc1e548819b16368a43acd8d1b4121ce6c58da090e335846bc486f9a72353a436cd3b1a9d21ae69d8d5090cf0f046924373993a0dca42bcc9f06e520f663a8c88904b31cc644481798ea322a409cc4718b9002e0058c369023002c61a4801971e0eaa17ec80105fa2da2400cb6516f90e9e73383a6878739941d343bb9cce39aa1d9ce651cd501860308c1e8703018460e400b80c2002c610431787023012030c80107660f0c1dd8061062e2f32400c38118111ff61c08c06874f39a41d344c39cb6130a364ce4b0d911fe672486c88ee3391c3b847f59c8a1dc22b3ce230acd1fce71085668d67387c35946d19c3a1aca285ce1b0a150f2e6e083ca879336fc1e445499b7a15243688dc88a9315246ea47f19b261fbe6be87ed9ad21fae6ab87e99a821cf669586e78d8a345a1e0cce907810efe67383be877333941dc46e599c20eda362c3c50dca1b9c66f86c519dd1b9e3738cfc8dcb1b946854373995e0dca1d6ccad07590e76655839c8dd3329c1c143c58fca0f143748ca50e7a32d2374c6e919851f9664787e398f61f8663287df989e1d5661e86ff984e0ef660983b585e62ffa1d5cba506790bce36582f3077a0ed45e28ba307550bce1798bf08d972e34363cb6516f10cde57c8336879b2bdc19b43a7879a0e9c3638e74874f0e9c73e43cd879a1b2c3638e728d970e9c73d45678ace38dc3658e2c8acf159c72046b38d6638d43658e2a8d67159c71f450b8a1638cc3658e288a17159c71e43cb87961b446e643cb8a9237621e4c3c90da2372a1e4c5491bad0f1e1e386d11b8d0f1e2a48dd287830f041e386c519ed0f1e3738d0487831b9468943bf877e0f043628cf487831b9c68143bf8dca34421dcc3b9077e1b1467943bf8dce34021dcc6e51a1d0ede1db83b90d8a33c21dcc6e719fd0ede3728d0c86e70dcc1db873d19790ede3748cca875b0f2c1d6873d19750eb63748cc8873b0f241ce873d19710e763748cc687070f1c1c1873d196d0e0e3748cc487030e041e0806117920ee21c0c2f317e90cf619e83bf076e0eb45e3433d85e62fca19bc39d0a160cf41c1833707021bfa296c52d13b91a8e43389e28ccf18ec31f86410c7a1a8c378828107fe1df433986b28b6b1c0c3028267080a199a04ac2b3019e029404a455b84aa1d5228ac9db0b7a16d2225c93d08950a2e28a881704850166159828b0132025201fc2b100b2013c01f450793ce0d642ad450391ae236428385028fbb0acc06680a70129177623e85dc86eb24c44a58924800b00141ba44118822279a3edcba109ee2e7a30cc4b114e612da30bc157145e056a1a6c9dd0c3229d430b434793ce0d3451e8346885b10b44f145b38b66276a1a5c34b13cd0d0e1a189e68fab0d344f346158c2a2772309c61313b91f4e30c89dc8d83001c36045b78b6e276a10ec21d13c11b3600086cc859f0b3c4ba4713914a27921d2c0050e250b8617083a488e30adc23847cd8f9a27823e7c7f313c51f2e3f689e28f931fd44f147c78f9227820cdc00103351f163e589e08843000c21042a7854e27923dfc2b30129087e10f89e0844b08944f0455d857215723dec2b1007d1ee6141801e81fb03f44ed41bd800a06f2157c2af13c90a9615289e485570aac4f242a985522792156c2ad13c903e607c89da81db03b44ec4519856614623dbc8a713c91eb645489e48b2316444ec458b8b1627622c9c59313b1))) (q (ReplayFast.packedGroup 6 0xe7a1aac371066e0d521d5c371066e0eaa171c371066e0b8a1dac371066e0ed463648138016204a3f9c7530fe5159e3a985668ff31d4c3fc46b38ea61aca368c7530da122861e688a0913f0f3444f43c996060f221e5cb031b6a0f2a59cc3cd1bc12cde1e68de2966b11f424082668dc7212c3b541b18dc606c44f04b338d0e2c8a598c0cd01a2096a0afc15d1436057a597c4750af62512596c92d126627ca595c08707fa182a32ac6590caa0a02594c9dd0bc22c9e31f8304964b0a0446286f1119d2c8e35585790cfd292637b8a4895331f1c54c87c4964310244b18778963f071c0e6825a963b11442e54b1b81821c0258ccba109ee2e7a58bcb6108f62d8a58ac0d3162705e40ae4b118bf23842587c9d907ca2c36348858c96170cdc1b883550b860e7c2e28c1087ef216441543e187ee0f841974b0983fa34c468a8d1c96031d4c7018a6f11521fe436884c30fea14945804b078c5e2a543164b058e2a1c6c13345e78bce277210dc63f089a18c2100c2010436234257fc7191249204649a892880170dc44088b05181e28cc57f800a960b0e040054a3394c22fea1e6cddb110e37721b8cbc1079a2f045e18a3306e22772519c09d13b10f364f2852d17850cde19b83f3079905ae0b58a3313c12c0e6dc884d1b6d2c0673683a695ff0c5c0304987930e278257ec48908a60eba0d5c3e90e0a06ac3ae4afb8b8a2ff257cc16d144e107a57bc06914152bd6062802095e7034c06a892093d701744f548f391ee23cc469448d84ce0c9c2468403065d0cae195831b12512bc636786ed0d992a7654e88d095df09541244aed891212341334aeb83c2065c3e549fb93f6276a18cc9d90b82159418c4ae984ce172429e842695cf265c3ea402180421ee2572c0b501e2138a571c51f0b19024e049809109c12b8627380b309c12b7e4f2828111fe1b740f1876295bb13c41f6899514e329c42584adb89e613d44f94ad98f3e24bc3b14ad793c21b8c22185fa94e729cc2d048f9959629c447c4ad585020ffc3054ad393b6257c204832712812b46277844d09cd19de4f289dd0106022c29388ff031a19da567c31b05dd2b3634883f108d523e64ee863d11f12b2e4ee863d0a4e19da564c6fb11a9119e4ec89470a52119a563c4f30d1e12da562c94b0432234a561c68f0d2e11b2560c1a5156d2afe4af84090ef12af63ae81ab0eb52aee1f983f10f7203144ec4ab98d321a440ac80b913b105de20f81770c292ade0db819a955324d44f24aa793ca069c49a8508954b00943dc4aa188b212f254ec19f119113ee1a8834e89f313ec27c89f2940b105450282809523105414086dd0ec52a3622c863895070dbc1a74a1985e227c2508c179143116f62de8280823f10c450887c9023e0a02540c459086129fe70188a913de29be7088e13099237e46fe45bf9bfa38321afc35f05c10cf64ee86131502185217ec4150d7216fa171c2fd05c60cf2534c21913e5289e0b38a2713b9298e61185d718492986611810b1849297e3c689c494bb278c1ed85ab07621bcc227828094ab276c29a88d1031616da2d5c5ab13c528c651889da945b276c1d4853f145929466268c548b6306040ac41438c66050c316418993b614cc31b81890b61293e2d081330bf5292636a86cc823707640e9825a8233046408d825a948f1df454f877e94870ffc3be4a4182ce02e40ac4a399ace35ba519ccdb036233720b5ccdb0dc633720b2c16b02ca27c2518c53f12ae0ea4516c0b50b6d289631d8a249453149c46e83f4929f18f44a74a278a522762512c64113e5288e6c38d9c943f115c133465b810e0204072865a943b060450cc0d302a922d601b88b4837306e40cd4a1381ce02b427149fd80d2096411f81cd038e125a4e7c9d913fa273a508c9e30dde1f240f08782894f05ec2534a0d882a0a0437787829417095411f4a058dba1d7a501c52104cd28062c680eb0b2527fe381892086330c644feca810b1d27ee4ab83a893f3380470849f784de1cca4fac6fb12aa1e0a1d1c3a304fd27be3f986d109861fd41d98525078527b607280f309c527ae0b385f493d31bd436b887d0d99277e31f828093af18fc23849d5830627c24e9c1d903a6125a4e8c243149608fa4e7c58b0b2205b40648422938b271454f89ca93930fbc4e449cd927a1d724e5c40112be1dfa4e4c93d138f1d7454c875e938b10044af877c938710ec1d749c18812167a234c9e308b21844216846909cd26fe20a82810dba0c324dec63f08a218ca4ddc001092d26e61f6875d12ca03cc53884b4936f1b743cf875e82ff14240bf87a0936b0554516815a93670fbc3ae80f50b1d26c61f1832e935f14cc31e8634935b06340b78634934f13ac53c84e4933b24d44cdc6e113331d6c07787628aab27841fc83db088215524cac3ed09e212d24c3c3db05021b6c3e6498593ca24d443b8768930713bc22784e692eb0bec383497393c21b844c085fa92e30fc44a3875a92df11541d7430f861e0bba4b6c84507e225ae2218691095d25a62b2857d0e0227624b3c53f08b226443164361930a0d844f0496581e603bc258496189de10f4259476993ca231447f406793c226043b4406380c6019c12d495d92ca0c8c3bc495981e2162a2bbc2670aee0cba4a7c5370c6925264ad80088c93047430e4645882a1924322494587ce) (q (ReplayFast.packedGroup 6 0x27843fd8b3694cb03542b0465b8cb6271250ac53d0a31242e50a8a6512152fce3208630878f328c34c8ca080c30f1c0308a37183101860308c30946f308c6128c11146e303a001ce090006382a5f8c48112892fbe1c68a0b840a282a5f6c9e50a521b845f5c3f5156214225f4c6f5080a099a5f3c45915c106d60da819a97cb1c8c43b8957126a24aa389c9e50e262a6c3d64487890e122c1334be3821204144f84be188720eba5efc9f30c8225e430a4bdd93c610c455687ca951f24a4547891e97b70e54069816097b32ff436389d9185a30bc5308c0f0d192f5e03481670ac7158c0ac4bd584de046c2a74ae383822b8a5e9c98d001105de0bb828097a3276c19385ae979f276c20483a8979b1a9c23b84e697971adc0bc8632975711dc33f44c5900a131237ec6fd13c52ea629f895711912e8e22c8b8f0a06145c42a84e4971f1a8427984ea966f1b7c3e347c993c60f6c14086f30f912b8e128824692e31b5c4b843a993b61ac41d44a3f82562e8a50ac43f09de12d24ffc865154122860ab8a1502b920f649b89fe902f20f440b8c7718f231bc51f8c60913f0e3c30083428aaf1cdc490412b896204ac257454981e60394274402b8042276414187b904ce00ac57143cb971e279a1e0c3cb07810ee61e5889e873b0e741dc4381870230c21e3c06118650f0659b88a086e32cdc6f943378a9236546d6416b878e05ac19b83710aad0efe1df816b0782349a5d2c3bf1a452ce61df8d208a93152459c43c99b620f225c0c07517491a6634c89dc96df187c5d548e9802a2ea2376c6ed11d12d8603c8b60966711dc5994ac183a6080c5604b2b80f62dba524c08316551c5638a8a4882db059c0b68a270b1923e647c89dc95730a245604aa98d0e2ae20d3c1a1034e06945548762954f069455349fd947a27f24f4c72113d125a62bc89688c930e4432448018bd610ec40048ab83a222aa288c9e710ee221c28889e4866700341994b2f8e4e2cba574c07d15d12d4e0198b8095eb0a645a944898f661222001c2db00052a6654c89e08893019457a44338bca10cc22483ae8ad317a428f85690a310d6e1c9835b06912f262f380c90cea0552022c33b00891b1e3fe86c6978f1adc353842296ab17945aa4bc58d6e05ec5834bc38e6e1cd41334bc1927a2af25dfc6e1126a1d6a5dec9e70c020d125ddc077047d2ee64f3838f06892ede1f68760898313044f14bb59b5e0f225d9c4090b5d2ec64438344975f03445d6c0370f712eae13383270a72178c5cd4ba985362ada5d3c93d07e21d6a4a0c6b70302276c4af8327080e25025d2c07704b52e8e55e8280871709b41c58246973b27641f28a7e9737148428c4b2f88062cba5ccc8db0de623325cbca9d05012dbe02b87a70df22dba5c9c9db17262afa5cac9e707220d225c9c6f515a52e4635b89b4971f0d143de8af8971b0aa4157809d127e1632541c11d15052e26574826695f30a4c14a825a952b277454a841e8d2b277434a8529152a2be25b1cb6313c90f7e1ef832e96ab10ec5aa4b8784de0922574c07900aa178c5744b8580d601bc12d4b838dc225c21e6c3cd113d2e0602d80bb00412dfe1aa839f0b862984607422f845e278c39f89e0852321dc4aa829096fb17e47064b7b9b322de659c8dab0a9116f62e085bc96eb17c42f7826696e7062c140422f9b1e08bc6c8497b92f61daa5b8c45913c523a647486d30d992dbe30f86d90d99293669e8a4d1a7d1f963f283c68f6b1ed44f14b6d93e20c54084841c8e4b1cd41cc45ed8e4a17b23bec4090ef92d1e4ed80d3168d2dae2bf8885123d104e37d8412950f18cc543863086c30d844ee4b698aea255c442892686fb25541be4b6788fe10dc2f28b5496cb0304062825a96c714a449b850896c30f544e14a95952a183a5afcc610c8631ac6404b0d93b20fc45864b5d9c221b42051c0a313b52d6e4ee86910ea12d66570814308d12d5e3d887b304cd2d563d98457075d2d4e1058a19834206fc55b42f785ee286239dcc870e7631846354b5182ba283c0aa4b4f80de1ee25a6c3e5065d0b5e41b83f109610b567048e0b05aa0b5a295cc770caa31e204ec09d0a562762001c2d904fe23b40014b4b9b5e38041e48b49966e37c25a3c32306c52d1621f828094132164218421f93c20894504821e96871a9c3164a8991a62a244664b418d0e277259fc687088612ba001c00305012cf637c86cc8b3f21642cf48e38e3e238a588c93515bd20e641c882f043925be37985ca8a5b2764076809d813a14b44f24111871a0f42050c0a1032a04420f0c763133207841404489891225ba178c2f1061d1826277860889cb139453b84e8960710242724a7f93b214a449b858c8a83279c1ac854094e7081c50542e793ca1b5c17349ef9082212c4f947c793c229cc3e3475393de1d4c53f49ef93ca1d4c70188a9162227ba18bc3711822276c4ec8bfd14c20c5c60c8c2c91371d4c4f743cd9606226a1e3c3cd16060f1a285c7530a15152658185488ffb0dc43fe46e582d61b921c1c37102d60cdc1c18d32877305ac1dc43bf82d60efa433c16b10cd0e061b8838096770dc418b42f3866e0dc4179406186e201821dbc37102d60cdc1db46e786e20cdc37343bd86e20cdc1de441b866e05ac1b8841a878b0cdc1b8816b078a3562362c33706e21b121cfc371066e) (ReplayFast.packedGroup 6 0x19e12c89351302019c2ad843b186e1f0267ec267100311544004cc393ca1b8449a89810a112fd64ed8cc3081221945fa4cfb930e29d42aa499d933a279267cc52711590f1e3aa83c699ef1b5459e4cf58d261daa679c5e30bca099a54cc7ff153130f63028cac9727279c1028c3c8d8727744c086c2803b055400e815691db1bcc47644e393b6102453e886509c611cc5c944e3889e138a678c86508b2139a677c3eb09e218622dac267050616d2673ccd119cd33b64ec83f1127a05c264fc2af05560d8464f48ed91da232a2d5c6f30b5533ae0398a1c99c31b843284b1d93c61ffc58e45f18be23382674c6b716a1334e2948a94894f01cc2534ad39516334a312c6a313b60c9c20486b109a61894226860515a5339e6698ad481cf039c259430393020c0a672c84d106608fa29cc5750a7229424cec99d1309338e37d8ca099c3115c5f04cdf88a2231266ec407065d1fbe36c87ee92e7110c4b94cdb908a1b843ad4cd9813a1efa66bc9350e3224aa434c869001133564c1828099a7021c046858895ab2b4456a4cd18106022c2c4473d93ca1b7c39e4ccf8db21bdc3664ccd966e0fe20cfc6d90bf502c60cf8cba809302c40244a6d8d561872275c08d011618242758a6d15a1332e3048a4907fa332653c84ea998f1bdc3bf43df87f60e641ef82668b13231446985890de214dc1404cc38c0a330a662c99106f916ce05980f10b651af64e383ed0d79330e4ed840910ca17f45c94cc18d2e1a3c4f94cb399660a0227dc36909f5309e0b1817302b915ee391857b184d32fe05984ac995f32bc1334cbd8c7e18f44c34cbb8efe29b43c14c8b969e1032534ca6913c52fde4f186fb17ed32260b1817502b9251620289448f2b1e541404c5f82c605d40ac4a698df62fda0ffc1ff14d1311e4f3835106ce1f5261cc63f0c7a28943c9828097ef278c4328b7f88b226445ee49cb81e6272a58bcdf91bfa2fda3fac7f50a492c2e61c8b1716fd05ae6448b17187205aa3a9cc8b0ea52c066458b00913730e458b8b0a8fbf322c44d43c799121f7a1c1cc39162e0f1c1c14871991221c22a5cc890a950bce58b82f28dcf2c5c61c86e6877b2c5c61c83bc8837322461c8b17078e106a362cb170d890e7e58b8c39073d0b8e58b82e28b8730e42e143b598722c5c1da48139872204a005cc390016311c62f44c39916130a292cc8b0a4932e66448d5c988b30e46224c439872310a65bcc891abd25ce422897299671bc46598902996b247448c867e996729b43bf4cb190ca0ffc5064caf8b9214f44644cad90ca10143bc4653932221dc37d88d28833194c20c846c9477279c3ea8a3b068932ae4c98bdc897311dc30484b899530f4c63f4bd193b61aac2018bd0942f08fc50b8246994f09bc039823c994b14d446e80d693bf18f44ef401f804a007a651c0990f7d32864c88ba880e300940384c9f813a107a55fc865157d3276036823c992f26a4242867e8c3b11dc432898315a90f164f289e706a21f5401d82ae876f30e46448b17076e1f7c52683c48233046430e4c938d961bfe37f839c9923102c1b14c8f926e30a2470c6a70bc22382526ca4d1a51322e4f18e551326395a644cd531912354c4f187ab1aa932264f082091aa91cee638873a990f27743c3878d082a10f4641cc7f0afb12cc53384b6817f15f405f89da98ff107c2378614814b02640524c3b93c21b6c61f4c399872179c61d4c7d93ce0d64102834498f701a412c823e98eb279c1c682050a8131ce02a840718a530ce4f38c3306851cbe5a48e008e531ca4397826698db24f42a64c698af21dea39ec9e511b61e8219cc9e5035e0ce2061c0cb01851b9639e86e4832f065c0f18a88989f0e546274c6782f601cc4da4199833207dc5444c6593c61bcc54481f70b55318e137805f04812bde1c88af6955f278c2e58aaf0f9531761338b570d99314e3028a4698a320dc4268246989f01cc5084355962e2e2c58c835487572c5c1d54c49881221943c24c41967234d261fc9e1108a110c3284c3d86b20a342a08a3b0fa930de390872704cd30d64f289350f4130ce52b8348986317a42f5826687572c641d54c2b88b21fda614c92715562492450c95710ee249232fc6990cbe2282122c247143609123eec29b0fb92a8e21e860e8a3315fc28c40d7919e2a8c46840cf819e035c20649678d62259a613c40709062512610c09d1529307e1ce8c811929307629f88d482ef1d5c0bb4c1b81320a9a00cc21d00320892054c0a900b10e761e3839c82d70f1c0b546e5878e1b921d6c3c70759215e1e3885686e70f1c1b943b7878e0eda1e2c3c70789305e4f28359050e0aba60ac9551251304e0bc815480e301c401987b8981b278c4cb837c98170d4c1ab8be285c30d5c1704a0f871e283a604c6b10a7e11345834c07806e2aea602c3f113b1300e23b86870cfd294643f8b9a8f87321439d864314a11f0609987c30f82078232ac65513b92dce4f1899108ae2f72507cb15141e2842260c9e30dde1fec260464d93b61024355864c8f3734f43cd8d3e8b2728045b9859298031cbc203877897ff232455888ca97f31ac429f863897ef383470785f91bd21fa2001ce091c1623bc001409d813a27721fcc3f913c11f264f183db0f9211441d84bf588aa13825a2c6990d6e05721fccb4507f10ea620183a8966f)))) (q (q (ReplayFast.packedGroup 6 0x18421fcc7c707f126b635285791b9d215e0e9885691a30b4c60b47c78db61f1a1ddc8d1153a26b414043a787760e9a2e5c611153e172a6e7c687192d1f064d4848f0f812576205895c815304840544dcd86c228ea6e5c6a50bc226ba6e4c8651ab52f6e0ba8bda9b8f11ec34c857c9643125c68c49c190ca27022d0c9810b412a6637d886516411bfe37f8642949f105465945a188822a620f0ca4f03c21682665c0831995371642f86a711be370e20a890307fe105a1e4cd99079137065c085609b7f18242be46838d0612ca5c3c05f170d35264ed86ab1a91048e5d28d34807f048c01f49af8a6618f44d74a7b8562180231bca7b0c6d36f60368b868fa310fc3ff87d09b7714842844db9892e059c0b0434d8bc2277c1a646c98d9234fa6dbc6d91679186e2f089df0c3536d61b08344878714fc54e43b387660f0a592c53f196d2b4e5698b2481af329442e80d71996260c4624db390ba356a2d9c5b3050126be31b8a7b135d36c65af839c9b5f21141f38b3e9b5b110422884709b57046c0cd4da985860afc1a14a5994b20d126d3c88718f9368e0e08b869b43007c57a84969b2f21f43f7465b8cb6276a6cac2e30d1935d669a8d2b9a96310a65ccd7b0fc12c4e1028251142d21fe1078211170234aa3cdc04f0f7917be05c8b128a3b277c309451990fe17bc28e852f0a311d562f08c028a57344465c879b0eaa14ac3724d0588121ac44ff450b9bde37f470986d10ace0eec1d38d050a16383470784c91bce1fa26b9cd1514e932de4c886fb17fd326e6c48d9c97a3263c4344a758dd21ce46884949931e25224a2ca750f9917c623e85f092831034388455d8a4e157242bc20f156d0f7e240805307bd1f7602b805312811c6e09280130fb91bb602b805317a114c644285e90a6111d638d8475128901ee02b807b0dd90efe42b83be86e70dcc1df486790ae219a261c37310cd0eee26183ba8767130c1d94871996e21c2622ccb71ae9310e65b8d7287030e04622406180c231121d6cc9b075930be6178c428f3301743cc4b8d94422e3252bca5713cd35966b289e6913f227c4f3448d97861232667c879199d1fbe3d387ee98e7014c6394c0d86de30325b0c05316c123a600888e895830a1405e82fb159d029614a80a4915721ec45545398bc614e24b9c97313c1197e2f3865e85130a245604c2180f201542e4445f8316117a152cc210549007e062801e9b2702d41674d538b92354a6c6c9db10ca1024624864d0bfa1052152c2a513c91e660b387989b1714f45a14d85840a09544e84b4388b22d0a0d9c1b3033501c60e6807086070c0c4ee4d818a7a33126bfc12102462c7a4e1c45713852cae353861c81772cac1cc4071817601c2472c8e51c1535064c886a51a8135de1088d769afb1a946bcc5e10cfd35de2068af9014935b664086fe939735ec6c146df87b6231436f8280938b272c4e280ef096d332e0438cca9ad708141bd4d6993ca24d437085089acb0d641e78a3a9ac7264429b80d7031a18c26b0c53d0bc618c26afcaf90689357642c89f4987b1bec61e4d5b88b2264456884e715c2231406b88d30a6e1bcc304447f88fe120c1334d59960e138429e8d57813e099a3e0c85d0f81332622784708c171824664860a8f0b1e34200878492df26444ef83db12dd355643b89e506b20f3c5d84d53986e33dc1334d5195f228ea2e1c5c30d91181e0e086069a9f08145714d49880616ba6a2c3911a89149636885249a8f21dc4f24d45823a319a5d4c9910df2220c5d446df8de61b7c1d24d43932211643588d418a7e2c1a18bc31718852f665ec8c429973352465c40ed813203b23cccb650f3134fe3218c809a7b276c6088a61076d34ee30486650969189622986248ee31ac426945258ace142c2618771077614941d347378e6e1cd45b74a2193ca0abc51082a8803f01bc00f45fb86c20d642fd4d39882a1dfa4cec9e513022672654c36106b232a2699c8df1a5f253c1404a7794ee0baa5efcbdf13b934b656d857c914321dc61446f1926a2282058c6f10162234a695cb6502ad029605b80a491fb23f432b4d2793ce04741c88c32964b023c043808d164934961b88e009a47058c0b04a5795f231f2455c5e311550a961558a570549068e57c81a28f2b34f469f879b0f29348637b8b209a370ffc27240e781ce12ba57ecbfd13b2276c6088a6115f9346603487009a2f34c468840b183c602c264ccc99075916e656a86090b7130b66168c429a27248c559891e9a23351c65c437786ee231257ec68d0b8507d62f28afc837b07d40de46bd908a1af2687c925152624a2686c93510ee204454989249a031c646804d0b8a6e2374293863d0ab934262e18c569a0f170c36544eb889a13aa682c7710a4919764ed83270cb932566a38cb91add30d63708c34972f2314467439d992a0e724fccb7717162c64373481190ee20423efca55172d0b6e4518b4913f21f7a16cc2d905b609fa330c8770cc11af620a86bc9a070fb43ae4d0190ee34044aa8a93102134064aa866099f30f6c5068281082a2a7c36d83a485a327cc1688be2915714f45cd405b8066016c45548ef8dc224d467c464b91de2792298c51b0a621462052c12101491066325841891df26044c248cb8a6e23bc4654cff878e1f823e0c82f0e4620aa2adc97f12f227ca21dc40d0479) (q (ReplayFast.packedGroup 6 0xf9c55e860909611d5e3ab89dc805f00bc20e46bf93b6060435f451f8a3e2c326dbc39503ae329a6bcc9e104aa010c10e49bf882a1c6468189be836b06740da4d6394ce1d7a087c105021e0d023abc43d0ead2fc6393839917e130f64aa8c3c91cf239c56d47c18f4a1f02491c95510ee2a3a38dc71b124528ae2d380f9945603e26a9c887051a255457f4d3f93c626442288bdc89671a1c25884b307da10f44624a1d892e2e1450e4cfd944a17844634cef86c228ea669c9f10bfe0c3a2c2c58513c5186630c84b709620cec426821c99570e4c1a24587910a255c2c34c8f900e20344f94bad90ee2eb2640c569068531ee36b8b3c98e301a46c24c39906e2b7261ac9631891306e4b18bfe97db0ed41ce4b179b362de2212c85d08492ad660d89e48b33166416749218d4e2c1a292cdf91bde37f458b8e130a491c3638689e68327276c191803903251e763708513926a144a38dcab512410d9638d879d06c92f6e05c80bf13b62eb64ab8c288be7059c2f94bab84b610bc5c1cb3117590fd64ed80b907e91f0e62a8c710f852c964b18b2496ff27743488cd296c7216439686fb0ef12d560648c8e922b099c5768914952f1c74391854e93ab1a8c42e8242939330d44f243b587561ff460c8c2d18ae0ed469f89dc8b2f0fc44a38596932f09545c347d1908a1f424bdcb050fdd25163c68bb68973021c1f684b88dff0ef437f490b84e609ac5f145dd908a1772323c6470c8920c668a8c388fdb27843d787ec8c23278c42e86108fcf06ac140435f8e3225541af47c993c61bec655435f8df621943bc4307860e0d7a3c0c20513cd1cce418897a8b0b1a8c13789828b0716142c1875a8e3728943cf83648a13123c284470d86de111a36cc84507e212b2210c5df084100ae01589dd0bc11b561ea8d52805700ac2b787590d4d0e26136836d071116ae21689de8b4f1adc2d34569932e278a284c6a71af113ee24788e088d32b8423443f597c603fa1a8c063047d05d60ba89d485ef110430d4193830a1e020b8c8791b6d00ae4f389a9005505965bf89e2824321145c1409593c60f6c2d58280805700ac14689e513ba26045aa402b83ae32040158323012a0be406982ee812b27940eb8c81005637dc2b7891313ba15a44c086d916c500ae0eb8c81127a15bc0c9897502e2277434281d71902064c4ba89e3127a00ac2b789191342244c48489a505ee059410780cf07ea2a5c14183e9081a1634090809482cb32040158193123226844898909134a0bdc51d835103ae1ccc136826903ae034c1788069023a05e40b241718d1611dc42283f119de242c0b8828112322af204ac09d01290fd636a8b3c82cb05940b042f793ba1a140eb897513c624f42b786a708b217843868205041e033c17b86a307ea1a8c10782050bc2116435384910916097c28443f580d2097c284840512290bde2f089e308b21a9c17b8211041e1a141fa8a9705060fa412d84fb0b190bde17b863b118d1c364ee85e103ae24f44fb87330d461f22284ca970daa1b344cc87e70286251227dc09d0e350fd636a86f50d990bde4f184591ac626441d88a5d0e1a1e8c4e4419393ca1b8449e89dd130214a44898508805727745ed8c810426075c63d891303ae320449e82130e6609b413486a313ee278c3d487a713ba1a145d5856f07ea1a9c2f0845913222f740dc86f305ee121c1ea819300560a0c699849709f52f6e23b896c8ad3277422186850d862e7461842f78a7a15a2015c6a703ae0c8c27080d30a4601a401582f105ee125c0b28bda975727944ee8529130224dc37089130a11164e2c987ac96ab27944a38bec956308a456d44c7908a0fc426347598d162eaa291c0d3072a0bba1fac9e703ae27740d883f5110e0a344f2898116c50fd61c683f4892b12545aa43f586460fd42918a4501a60bba291c523127a20bc0d8872307e21d6a291c3f50646148c52280d305dd148e1fa856f12ea278c4ee8685036224f4586884507e2148c28f858f0eb203d442283f10d0a1c146a383d50bba01a46c289458aaa0f6c4a24a97842620043c782b3081a018c01b802a8f1f0f5467e43f58362279449b89dd0a5226041fa8ab10a11169e2a185a706c518be3178631152d0a464d4829083e707cc38b878f0ec527de0eb89f693db11641ed86f313221fda4e3c9a9178620aa3e4c9e308b2264421886a70286362c0c987c88b23284c572859083270fbc4f68ae1138e064c2434dff87c2099a6fdc45508610a46396829086ef235c46c837689c3102c01c84e09bef0c043834df58d4e0f72472c8e51c1132761378c9c9a8f0fc449e8c370eb51b266258c550d922772640c39313cd0eb664083ac951724fc1848d471a1d233e4698a8b119d362e4c88d8a9aeb2ce46ba4df38106149c30d4df190ee2b4a6f5c67b0cfa247a6f2c3ed09e212c26d7c4811b5d378e34d86349b8b1c5c2f08dc49bc30fb42584ddf955a30fa6eecd4b10e1376e4fc8dd889d711ec2754dd98dca190c4ee46e793ba1b9c32186e49baf34146084a4180d22902516c451160d0ea61d489da8777276c29f8a2d0c5a0eec31a4dd588a218c2035c12700d626d261ccd290e720f1a1ddc11707751e463c88c389ba709bc03987109ba3096450b4b5f908a0f9c2634a9f824e049424b8b1f03352a7662a8b5e8f8f1c6435e461188b2) (ReplayFast.packedGroup 6 0x27726a7c68b1a9d39b636e8b3a827704ec4ec4e6b814a279443b8e6b1cce1bcc4aa88ce9cd702944f288db1ccd39a607287829ccf0d340398b2a885b116442e842c9a9f15bc64b4d1190ba2a022dcc14f02a621a472d85b91c7e02944f286f311b621dc6884be98d0e2ca2315c28113be114431c45b98b7202944f2814f02a621a472d8877198916e6313862b069a124403985b897c3314456e47fb96ce0e646e747cf9a9e182432645198bc227720e8c45913c207442dc8865080a2fa43fd83d50f9d050e353845902850d361a68869014a27940a9814f0922146403981d10d4e11642028be11c7e050c2f089dc97c3278467b83d516ea2f841334e658a6e237443b88cc9cc7276c01c8e6193b6029c72fc32906c535264ed85351a9139764ec83f10b1537ee3d98dfa869b02944f28e5f011e020c4348153029e397472d89e116820d3272fc8dd10ee1bec4aa88d31321397605289e50a4e2772546c6a71519396e4f3836f0a8906ce21b8c36833b06740d94e3d87ce336a2f6c2670bda38f25a3c40b0a8616a45a34d0d90ca27d2054c43f01512f8e38e8d0c865b0db4089c32d0741043e0878be313e2044c1a04e598a86281a72bc4f510aa139a6bbc7a1150a1eda688c95511a533262bf88aa90d301dc03a88690c02279a434c0a51a022792357c98b0d5e254c4344ca393ca13bc2788adb12ee2612052c0a513ce0a4c14a8b80984b255c65247598ade1d62222c84508892ece5d989da984310f42be4b0d928e14a45864b7193660a02588c2f9159d029605289e102a6053c63e46ed8b0211d22c6c2f906460bba017c9db020e00ba244c437091104ee1f8858c815313bc3ff8cc8814b27740a98b11184a053c4f189e716e2344403b81510d0e02942068dcd186602a42f48c21083e04ec60640a9984a053c4f38151162234444f180a51702000440080691b5e099a052c801056602a40528ca313b6150c4ab86ed0f1e17242af4d11984a01dc0a98b1113ce05440a789930686278c4ee840d1aee20041598ca313b6150c4ab86ed0da933a61b08650984b278c4c8806913ba1a1c22189e71622278c6128361152a20042f08151029e2d0c2a1813b19462e040008daf04cd30960a9814f0696178403b815302a2053c5a18543194610341a2434b93260d2a5e6c08d010e023c4f1899101292c460348b1096e3110c4ee4b1193b230944ee44698a6e11a2326c6a316e22f322d9c64d0b6529f602980550e5221643bc496d96222792454ca9b0eb9142e454850a8d8314a4360462d949a34420e8c8651be9032e06581d11549045e31a81170c591b664c98c328b8325b4348844314fa1b62233c9d907e2119a1c4c9db07fa17041ec431f82fa0c7c1c44921924233a45834dad8bce04744b34cb393be0f6c6d6828097a311042384b8391062f422cfc40b006a00cc2cf89da80cb237c4a782fd1965008e03280231705281e4ed80ff140e0402212c9e308b226442124e5591061cd44944e5385f2255c2a64e5194d22782724cc3d0b923922727c45910ba1a9c24784e69c9b15bc2b280c91826276a725c2410d460592724c9550c0a249254ec11d13ba312c54e454d861224fc2a689d897af099c37a8c5c818b03145eb4e4793c61bbc5ee45cb8b96278a722c125194539064de84149c7f264c2a24e3d96ae31ea649c9df13b91ef66308643192501364f384970a810106020804d0f7938ee0ef8b529c730d843ea4e3793ce125c52c4e3595361d82594c9dd087a2ca2719c1d50e0d38c63c6841694871e345214e2f840a0e346774e2d93ca14a449b88fa8e1b279c1ac82870e1938ae5b287009c53255448f49ff82aa27fa713c1c108253896160836293ff1adc4ff4df78a8614fc5a34d9b88a213143fb4cb996f232e46cd4df388b2024a6b1cb3b087a105267bc72b1b2d29664f38a59069131b62a180ab0c592eb62b28bac8d832764360858c984b11dc4b64997840a265a611c4370af92cee6b18762961702f4567489b91362c2c4ec49939326278a51ac47910ba13f22bbc267080615da4b7c6990d0e055a1c0c3811846018459d8bfd17f628d4612406780ce278248ac96f13c51bfe2f6891487f31bfc4ee43b593c221141fc439f873e0ed25c1c01117052fb61cf8bec8973020c25c49b393662762529c08f1be50d361a689dc90ff294c43f48ef930223ba1efc05707bd147e03e851e987b014c61e4bf180a62fc2323c28d110e255c636425784ae191a63dc87918f52f6e0638bda9517070c6fb4a2986022a2a4e1c7a9138526b651489e48b4316844f045258bc226b2285c50b0a491d56353875497a31e9c67b433192aa0cc22a2c9e70a8a0d0a31bc6370c6922d60ec88b490af1ad45e842998532215a2f8c7a90be120063d488008517213414543a38746363a711c11d184d0d762c089dd073230c421b835c9c430e340e58b129c3f1594336468389e61a0a66bc95519ad387669389e48d77179c1b083448ad315a435d4a8193c626445404803834a27941b08aa70a422772166c80310aa0b3270dc28d12e90a3e147897489bb276449e83f109b9147e4ec8703127a147a6abc13d1aad385e129824b17c538563a584150e8e04aa703c1b104390e8e6c8822f07450e1e1c3826d048d18863048281089e13a2245c40309161882702c0bd13b137be1338c370cca))) (q (q (ReplayFast.packedGroup 6 0x65438a43039cd21de2176c4410c7e1ffc23842df87e204aa0f0c5e10d4e237a0c6ca6113b5048661b89cc81d305fc0f0409983961b8448089191676063434c89dd1302072c16f82ed03ba244c4808919072e1e343c3812119b6110c34389d907e603a404e8d6901322e040ab85e70a3906360e586e11202246459d8303180627744c081cb0dc2244c480839708321e342f389810dc20ba42fb8d69115a31f40c685d313c5106630785270a4210545af89e306f70f543e843039806279c4ee898105da077c0ee8919072e107c30a86c3060627641bd878d0f0e11bc4f18d9708322c84332857c883326944d084189807110c4ee437b9232072c48086e11675081e249848502a9004e009800d040e0dea1d0c38d052e0d3a192c277064a0e824e7c3ef139d15ce2b98c02808b0064022821c986b06c40dc4c2b90ba0f72012c25b004a2eaa60ec8770cd930064c88c2a859f235c1674beb928e28125f1c4590f952f8638e81d7082a27d44f14bd98dae099a5e7c5db13c5095e12b8de308d925760e5838d05dd217e351885f048903fe4ed810112ba03fa2c6c1c301a616325e0c039099529c653884b49767264c2a24b5384de01cc10282489683252c497892a8cab023c32a434193b224dc1a04b3784260d12596c845120903e607c836296530a5c72d4afd93c22fda548c2590382318a2b1c0c70ac529ce4ed8c0f0b8a2aca52dc7c31931171e49a86d70b8d282642689d0888f0d2452d844692cf04ac462486d8af2255c495486b8df2317237bc6fb12c630021bfc9e30df62822185c16906fe0c2c170435184aa0d42376c9e7068a221c1468e288d9321ac4368a4d1a69136e08d8996887710ec5c582e317b21b2426d8afc89ff23a40dc89e310ee328226dcd0513c5135e2f886d488a71bec61a443b89ae1cb44b3831713ba0e7421d84d70d4e179c6e78955023a16042298dc489af10ec4b383170d922bf41d58b77073a1a9c54889db13b2179c4ee8a3d14e61c744aa86ed023a237c229851910ca278a229c9550d4e13fc298845309ae136c13386f70ef129ce02f8b5314e6394221dc967062e1b2457e83ab16ee2a444ed89d908762ca44ee443b80be09bc45a8497002a0e4421d4b2992ce0c5c3648afd07562ddc1ce89db13b2179c59486a700021fec4f14b29916a125a4b3c11d0bce259c4f14a5392c62f3a346c3ab0d19191634384431302294a2e9c9e113021b841ed8c3e84af1e2c3c482570ba61912548c00f002e125a4a0c63d0d722a42038c071128110ee08d88b508752c8e240847d16dd2b5620a8a919a062a422cdc2050b352b464f286dd11b61ef24a2c10b0b7522a64a2878d07da22a254ec50309650e766468a9d07392ace60c8c2c947f2c7c12c83508f7b35dc4f246c993ba312c364811d0f790a8670485f90542279250cc9e7040a2e524f7c1c9033505f608e85ee82e705cc0be89f093672fac4f2490587e22f02466c72313b224f446646eb90b21bd4218452b8dd214aa246c0570d62123442e8df28da71bac3698c5c91f731bc642462d9a521ce468b452b8c5a14aa478c9e7023a396a1eec6b107b9233641b83f119da26cc51f48898292278a434c07700ea0a6a3e7c95f17651efe34d867e8f6f075c5f147a191f22ca414047818c12074215fc2bf1c490b064438543058223323acc95718391bbe56885b9918a233a2ccc9ef1bc9146638c8dc2894b236c46e8ad4869b0ffc7184299889e139c09b87ca83331bcc0cc8197000907463438c2082a7078c59d41498922053c0a980a513ca21a41a6814900ee01cc14c86a713c217c40e88e6705662cdc4f3840d1b690d7672f89da8533054c0a489e10f5621a40a78c8108b2399c4328e46829321a40a9814f1c7e052473386ef08b221944aa8aeb0e321e0a0a4c0730291054636b8b3a829301a473581510292124414c885d1bea102c1ae84a51cc10d765c080011cdd0a6614c851902a621a43538e6b02a20524248878106ba28645718b8104e2102c5a08b231cc10d7628c814f02a621a471f82990f0201d42dc84910d4e39ac1a681510292166405289e5126a14640a7815310d238fc1ae86a70b72116431986dd0eb2279436e81e30f421edc30689dc8eb31c6459d45998c16102c4ee89bd16661d64730811a894b14944ee429989221a9c22c8e570a32053c0a988691c7e16e4319835d069a02944f28663134226944f3820513ba2ca41a286410c7628941b08b2d05321c743ac80870f7d0a664d089a502a626a40a7886913ba146471f85b90d4e116431989e7040a0d141b0863b014a27942488e570c822cb42cc8365144a198c5948e6b069a05440a484a508162cec0d886dd05320a045c08ccb1cc11efe47888fe8eb31824140864d17c1166628c85b9029e054c4348e3f1686150c1ae8e6b069a02940a88af50f9e2e0466c88fa86bb39ac2dc814f02a621a471f8519069a02944f28151029212441ae80a513ca21f4737435d80ea01cc559887d0d4e11645a189e70a8a18cc72b8543040a0dac4ee8345137a190431d835d13422694482890f13e61294205875915ea1f3c5718b8111e21a8c7308aeb0b311d661b28b3b0dba22246c9828086bb1a1c10286a70eb22ccc3aa89d913b6281c1ae8c0b013a1c243df811a894b269c138860b15c626dc25286dd15b139be28c86a70ff6) (ReplayFast.packedGroup 6 0x2b4e37d895511a605bc1be469f93be1a7a30dcd9712aa0814128868713c61bec0a48865022235ac38c81c7039a0c0c4fa849719ea279443b8ad30ca616e4687888f1116186a67ac9e313221bec4aa83591762233c662816f03c60a0469f845119ea338233cc0b10c3919d62f386750cf21bb26cbc1c1072222246b54d9582f205240b04d938bd215fc6e74d7783ae0e3470d4ad793c221140d88ddf15ad0b0e16482c301f104d609a83048e0f075c383490b93ce08142a2834506ce0d5c70b890a950708141ac8a8297d306c40d78b3a8d3f1a7c140478990821e243ae461b887a186a5ecc3610ed112ce3de83611c0d12c643b893515a21a1c68884b103a22fa4259809105021ef42988bd89ad320dc391871e9aa3279c1ac8d509217242c12148b7838e22da6a6c2bd182d352e32284430d0e285418287910dbd04662b7871d1afe046269bc0ab1b5203e269ac1af06b2006261fcc3f00872784132804305952c260918b088c5334743144d3196321b1a68bc2c305920d8a2c7c67313e902b605a80ad0b1d33fe5e186d305011c563d3871499eb2f3c3e540b3816633d2621c0b5015a162a41fc83f17bd2dae40086d491d714c4140443593b214a421a48e599fe1f92314cb29188516667048e0b11ca15644758598827704ec4ec46278c52189c5ff43f796ae0fda09dc52902751ebe4aa8b6a810b27944c087af010a187c6dd45978a52165a688c0b31bc12ad614a8ab491c72d9c4714cf5815a12da296c52d0fa533864f081af06b208925cdc0b318fd21ee43d8b9a859727840d7835904390b1616282cb01f1303e431885319f9204e4f28af9055d1f6e41b8935137d03ee02a805701f51b164098c0f13b62e2c5bb8b190d8a1f6a5cbc28d052e2e5c4f24b93840a09446d14b5f871a2e4a584cd2b16122d7a18cc3ef063131361b5836713e107960d781e49847224c6f34b6392aa2d8a5f4c68718450c5612582531c2e27c418a841c96e320e462687c2965b27645968b708d83102c3604a1597d22772471c26716ae1be4471498b84ce0e6450a400992a6262c0044cd987222f5a66bc7f1158132fe4f1886515010fde41b83f6990b1adc353815497c72f8c4f1450b86e238042854be790ba123c3538be698f7289c0ab4c6f805622d44ec4c6386522f0262dc947133e25f441a8cf498b3268c4a98bd28b6301742d84b0386c229622d9c4090b662c0a214c633150e10a43184afb839637423edcb8b0fb62bea62bc30112b931166ee8a4d10e129ce1d58a7317f9204e6078812988734ac5af8a4d949a34c261fc02304b530f60eb83230a4530be35b86ab02a92bee6848afb0d8d2fc61c7828d05dd18be31985a70c5d0ce604e852913ca0d6419c413b93b2251c09d4a37910e0a1c6c043ab875630b46178a370d192f5e039818102a903e607c89da8cdb277460f8642823330cc1a189e5110e19b2031c1c100c6276c5f889e280c70e440e58bd713ca25546bf81c700c6073438e8c03023227621a4c3610691300e7268c1c97af07342068b1f17ae29a25f8c71d15312f8e42c811e97af27840d783591af12f064ed80390302006a428cb8b16321b12416cc2d14660b8a415c851105a20aa5d2cd0714661b2a307c699144e183a360c0390b5d1a2e4ec89470d8103ee59a868b01f5291642e84e088cf1a4423346c187d21b023c8c79113bd0dfe4f187b306fd0ab64ee844313022dfa154c2ad148a0aa21d6cc6b075925ee4bd826685c70b8c6168c2f146e3652409c8ad183230bc5398bfd1b29171640989e0831b1b1c6848bfd0b8a06345fd48138dc226046ef897286e7204c1b94b8397ba27824a0c63f12810bce45682f296bf35346214b539a9a3112438cd4d10e12ce66a58c448d932e943644b29974a34da588cb390d910e061c08c5880170e04005406180c23162585c06118b5226e030800a8d97226c36546c79136315a1d5c3ab0d8d1ff61d587fc85c70b8c363407993b6015403e807912ae1972033c25500cd1b4e36982668ff717843fd49158c7a24522b9c5e90ae529de3518be294b70e445a942998532278a142c285162115de3948bd687f3121c2bb439f873e0fe238ac8830e29147628e89e088b7116c4f14a539782276a450c95511411bae3d886ea885b10b44f1464d84de19322a6cd1113c5111e14a8e44838b21dc66b4023838a008a1efc2f90a9902de02a83de80b302dc02c42ed88a20bb2185c44713cd098e131830a9457278c42e8dfa8d5f269435749cd8e422e0a4e1c055187923ee02b8bf08a3f01e428f41718f4e05c232ac5e5138517f6041865489bf137c1af45b38bfa16ca38fc85d16ae20aa38bc71f0f6231ea1fbc71707ed1b064ec86850d810dce40b83728ac7059c2b1437394b60dca3e7c7cf13b522b617187fc90f30a5c585483998c2190c47d44fb935213ea120c24104e2278a3f7c02b1c091f7e0d886508fa329dc03240a792aa204202cc0a700b10ef61de8dd88f7f276416f84dd120a0a023c1c1d718c51d7e23689f312a21e0a38ac72b16791b0e0568cbe8853276c35b8543145509de4ed84290a7616dc05a87de823f0c0c08f4113830e09dc0894681872231c22fbc75f0eba06c441c42578d52095a2e9ca5313b514764c08ce088df2ca44f3445b88b22174218410d821a116a20cc5e10d021efa0cac8790fde)) (q (ReplayFast.packedGroup 6 0x12cc3d64781891e37d207ac0f50b1500b601681008eef2ad44f2476d8bc2279c10283910d0e2d9c64b8d930ff61604000887d092e1b4c58187a0875b318432183ac8ecf1a1c47d86a701351d1e12882051ad62754713467988fa2d82089c36d022518de6f489e51c86279c6b88d891b3a2ed45a486791bda2de431b8d988e7b18242be44f7867613da065c3f108c61d72019c0330195019635380648adb15b45a6462d9a2a34a439c8d7484af3474316411793ca1b842f088770e7a1ef445988b911b2095c08b40e98e821d1c3de408593ca1fb44f086e1130220bc49a861f010a03a23a9c6a908d91cf64f289810e7a231447e43e1927a0f843f34733932630ca392c5eb186d16b623b808b0b591ba64ab83c28d132ce45268b528cff31dc63c85fd0cb2293a33ccb0107261d4a33bc02d0b29048e69481230c8105be3bf88d3119205bc70a44cd8722133227bc57d09ee022233ac9df085117f663c85fd18ed193604080830f29190639c8d2a8c6f35ec6c1462f9a2a35cc3748b5289b30c5426c82ea85b72ed472182da8c3b26a434489330e65186e4d28bd28bd31d9c3b68d12859f252c49682ce8b53342c1404593881a296205dc725017516165e78ce087ef0c6c14b83f68a57193c5e8451192aa194a26ec5e108a218fc317434f86d20d3a1bfc99108ae0dfa244cb570911026e04f809b0cfd0fde05e8c56819f0a1c067831b05f22572196c9e513b215bc49b85291c5a164a08cc6e50a55044653489e308ee044435385e1132226f418a89e1040a1a1c0a481190bc21a9c1fb411989ba361450481191a2227941408877065913762f086a7132226f418a89550e3232c2196c93515a104661ac80ad0bc21a9c10282891c6e076438c84dc822327842f08477015a0dbc1028687023a14440a4811102f202b405586a70816353c6e789d90b4a36a407c4111899a2794581832d029205e41b782051ad604444aa81190b0a2762196c435126a192433b832d13a219022c2c205081610246bf8d36899b0a1c54140ad94d202b2258c40b0a8616a407e44898866099a20fc0c9017a04ea0f3cd0315362eda09ac837141102b64f3839113ce02b40f389e313c211f421b85eb0d4e1a1c1fb89550ca604d44498899083d079e4f380ad0bd6278c4f086a709122d9c0f384b1099915a660c882c899b0c544c889bd082a1bec4aa8719197512c6353877703ae13720f3c9e30912264435380ad0bd60c544de84150df6255438c8cbb13c602b42448b6713c21a1c23e85eb0c36052438c8205086e079c6388a0901661efa244c9e5015a11f44f189e10d0e12242588b5f13c112c64f28359040a16144aa8719023a27645d8893d1a1d12262f589e7040a1a1c0a48437056212246388a091aa211ac0ec8c0686a3301c23540ad815a279a196c84d04aa34442f443159322253a056c5e1015a27846da89e3062a1c644aa8877126a08144f186fb1a021a9c343832d051a0d643ea8a3b1326253c4de88d30cf2105444b8e2116750c5623b8135862a21dc680871912aa081437d8687029215a414e829f05d20d4443284cd060612c433a8903087a04d22b4cd01040a1a1c353814902220c5449a887715a210d431b861d0c9a1904717856907fe34ca33ac08b0a6e2e5a326c181017a081457b8e3b03ba36e2320c719190e17a44fa828b1a0518de56985691b450c5649a887715a208146808477062a36dc6128a6c862b24d456882050d4e1a1c205814918e227445048d110c6e10d434380b9126a081408e81791a7e17a40b1834906da0da418a4637932226f469745e995a2320c21e8768815b02b44f389e513c208142f48c3706b219d22d6c08d0f01157e5128636815b279c34386a713c2278c6da89e5015a0cb438c8955040a0d641468a3b0a0e264c4de894f19610cb623b8cb50292279c0eb84771aee365c63884631a221efa056c9e51b6a278c4f086a7015a255438c89e70abe2794196871912aa278c4f08db5015a1a1c2c284810b9237aa2afc991137a253c65881e793c227941ac82050e321a9c26e81e713a62ec20f3c6a713c21c6426e81e713c626444a789550df6102c6878ca1119e331449789390a8603e42af81810c3a33c435788e68b0b27941ac82050e32255437d811d0c921b645d88ad31a1e385465d455f92aa37aa26ec20513c6264434384771b2e31c40a48a090a9e3444351864d0d5e34cc22c86f3118e1f2c575864103761d8c56c893915b50cb64f389e113c636d405686a70d0e102c10284dd0a62161452581d303b222c423b86d918e2052405c81791a4e27445048d3f065a0da44b08d1102c6157a2c2c205081611dc08e8c71029202e40bc86d90a9e08fc5048d3f1a4e09b42c28d1102c60da42af44dd93c2278c6da80ad06b2081420585ad1496074c0ec88b10db22ec40a480b902f2274469f8163065a13722d6c9e106b208144f18db5015a102c08e8149017205e436c8bb10a9e08fc69f826d02c613722afc281062a1bcc2c344dd9a4e0da418a85a9165e16b42af8266815b1a9c34389d90a3e137449e856f015a279c6dd89e706b208144ec856f127a354c51d4dbb932226f41408e49186e08146cb8149141224126dac5e113c61a9c1fbc4851352364c6e7809f07ed2ede0728bb69a0703946814da38106022c3b44d3f823a365267ac8630011) (ReplayFast.packedGroup 6 0xf4450580d5019a307402189e48b1f248429b81db0bb6288c6708bb513ca379c1e084a18e5e17e42c74063872205e433480628937278c24d84a119e1017653489e3138600ac4f589d90cd62784710805c8cd7278c30e8ae916ad07d63d981f48caf2bb46ff405d93c200ac32b805d13c919a6066812516a115ce2488b7b0ae517b66ea828087d3245c48688c881eb1c5c38183e881df03bc07a43e9928e05b445583e90bd908ae3a883050c7e28320dec1bd044f089c11589f08ccf2ba406880cd079e24f43918359036206943828b31092e2d5c1588bb1167a2e222ecc9d9101a2f3c40385d9139d163e451858e8ae734942b9405d805627ac4ec893700ba0e4438c8a0b040a27f40e38cd90c2e0354598816d05620f9430f89551249165e6f485968caf01744f083911416081402189fd019a336227dc6a9129100ae27d89d913ce192401589e30bc2362c4d489e30ece10aa32ac02313c20f3c61f4653850e279a327c1331b85187637d8cbe8c3737a426087e1079a2c5c2cb45eb94662aca264cde913ca360c26c8bb509921cbc6f688a716f612446c883b3101e000e246800316b917566b08b568acf12442b345b3891a0eca2cdc2e31466095a27dc02b09f5165e6f684c885b721cc51183cd05b5163e24885739c22159e2b383b28adb2d7424645678da21232264cde913ca137453786d1091a0ecc2b388a70a3a13246fc455f9a521ce443743379b320cda295c7e91c1d0dc61b88e028a3b2d2445244dd9692380a26ccd891b3d13066c388808967226c41244959136205a005c00b102d124672187f2891f390c3fc448d9c861fd21d7c33b075d112e5b689da80b7016c4f043e18ae20f82224c5b313b5111e32b84b2885711e46b4441990d6099a20bc5c91315104e2ea87ec832b06544f1440f8bd619e21f1c59b13cd0e6e69a89e0872f0b8c698430d8d52186a17bc6910b2d0bce63189da80ab1aac2b9405380a6015424642a9890215b2101c203116d0a3e15489e484bf1bac4f140c18182111a011c00d004502de39880b682472c2409141e587561b1a015c02b13cd07862ad84f90a55065643287c882e3255457f41178c9e156a058c30301620a02015c02b14d104464af8c488013218c4d286ad001102ee4c884d8805700ac34089e0805702ec4f0802b13ca278c38c895500ca044432489d8822325542b78b5f08950196432834d0bc2264403240bb87362784102825513c601a46c28a0b04861a8c0888412805700ac0ca81171066121430e89e30f4a26a422186870bc233242f880bb04be271c20c81e510b6213c5ef4117822e279c324819513c633242f8828f005606540348171038207820b8c9e30be233242f0887712aa33dc3028d0f04ce05c449980b7134a352a147c935186e38f426b419593c6065412f81950e3a279c4f0820515ed097e6648b671785065608b89e713c219244f383910329095e1798c2c8483255c2bc8926847307ac45741e184b233244f383910d4e278c0888e4b04821be4243417190ee2554687893303ca05c44c885e11a260e6432a84570cd20bac67a89bd19fa303c2c7419580d2278c01589e70222178422c86a7118e078410282551b0a27540ca878083cb21dc496894b1a1d0786357887712aa219468789330ccd06564f3820504aa2e1c4aa87b682ff05fc56f413b8612079208bc9d9005615bc4aa87191839033e68a82568087278410281c7008628fa04cca43141900ae01589e680bf10f4182402b80be1924015405f93b21a142b7813a805700ac1c689e680b71ffc22085a10a3a1eac504402b94d2278c4f0809903ae033c353805b13c6278404c80cf0d4e11640eb802b05ee279c5f3885d091e138402f87fb13b21cd4224876c80b702b44f3849500b5033e0eb899713cd02664f189e702221bec432895508b9017e342856f0a1201a45f7402b80be26a41cb82f713c600ac35388650132278c43289910bc2050c5a181e11186146204cc0ad1541017e53489e080b709541028a0b048e1244138402b93c626444d4839700be13044f3805b03ae0c8c548826f007227dc3f78c6f0056097c26e821113b20a3c48c899c80b70e5c2f089e30982279c088805f132226a402d86e1032a026408b84c113c6279c1cb8111019e19ac34d866f1156195448489a10ca6314c46c8752822f0c544de87830dbe1c642f087830df6105c3bf86a310c6214c4a8825f022d026604c84c0822f1d8c3b0823907c633f419284570855016e4f186fb13ce044402f81cb00b6103c43282b316e625543028778819f278c4d484c1072e17844f381110df6017c08b839713c62bec43280ce822f1b8418689e3032a279c43b86fb072e0444335866f11561954582897b0d1626c449a89550efe268404c8ac1022d0c363c1830d0bc226444de83150f061b7c370871d0abe291c431885312a2230c192894310862662186c82f0d46097c186482f96e6105c22e8b05121a22aa3c1c991062a3902260c4c113cd157e4c88315137a2f82260c9a9072e278412a878300be278c505811110ca104a17bcc7113cd033e71083f70426033c48089e113b2246c489898109821a142948a0105ee0cb2192c5e10abd061e1b58187064920b65ab89e904cd1fb607e841d0a861adc58347e793122fca3d0c9d907de256224ac85d0f0102ee24a80ba8967))))) (q (q (q (ReplayFast.packedGroup 6 0x23640ab40d18b622f1c5708d32804727941ac802316a232140c082330f661ec43da8b570e0615045d88556804727841ac893d00161a043918ae913c6264422c800d0bce0bac068828300462d5c2128255085a18445768b890912081438f83af050220d41f780e481a3049c09289e106b224f4340872315d2278c4c8845915f2125c1e78001034a087c00b87030cae1c6c5e781d503722aba049c0d301aa1c6a00bc43703e9003e57089e513c6264422c88df1a66231437987bd03762aba006c00d002e003400589e10d022aac4d1899f126a01a4007401793ca01a44f0835913c600ac1c9816702fa264422c80b913d6002c340885d0e0217cc5e385e7160e2f2c29e82330f6a20845ab8ae10506277c25d86f3034a2abc404821e801f278c38b802b0726059c0be899108b202e44f5885d0e022f1c2f38b07118e14f41b28aed04662b8440c8b5713be024c36e8764801b01a401589e1001a047450783930ac205e433489d901a239346aa893d02e100364ec800b13c21a04555899f13c611644c88ae9002e0034141800f01a2008c5ab84250aa610b449e8aed04ce12246798255075e0bac14083ef01e6086400540f393ca0d6410280e588b221742fb82210f4603cc07281f9101a055c276404d926e2ba44f1845910ba00ac30b8b51190a060411987b30f622d5c381809302d9005e4ec8ae913c6264422c800b005627843408aab10ba24f400b89e506b201344ec801713ca03540668a2f13c20f3c11589e1019a0f3c1ac839300161a044f18823103a153433386fd1af22cc457c8daa809b06fc026800104160a4c0d28aed1956179c11b86b703022f2c1198ae119262d5c40c81aa846f278c22c899105d6087c4f0868113b22ba4576893d1556268c4cf823b0f662d5c40c87030dfe0f842ec840b046d08ee10f89d9127a268c4cf89e313c2154c12a85d9043a0ebc381404d95d2278c4c88459001600ac3408aab0726217424b8b51124232140c0853704661ec45ab881910420f8414c88c10f661ed438188bd009a30a211bc21b155e37dc45e88c1124908ce4f1845910ba08ca0dfc9e106b22ba44f1899108b2002c3408aab04ca06bc11d800104160a4c0df8ce1195606e42f38a2b155e0bac3818236847727841ac89e308b20e4c005802b0d02217424b865516a2321414a81811956082411942378cae176a119c42515da0772115c9e106b2276449e89e313221164005802b0d02268c4cf82650caa06bc6708293037e06e46558aaf0bce0bac2ec40178016278434083930086005400b821913b221dc49e80d301aa05c210cc68113b22ba44f1871715da14a449e899108b20e4c42e882309b610b40ee8c85178e179c34c80f505d610cc14087a1188613920eec9e3132211a4583404393b214a44f18717127a264401584970c2e03d415887b30bca2cc40218b5082af1a8435a89f282670f3431b40ab8d6608ca031c1d512e9010e0c086b713b2278c22c885d00c5002e4f188650e32270c4fa800b0cd62764324823a8017278c38c886513ea00ac1c88069001602e452086490e021adc2f38782801700ac034839113c61c6443289f51386276400580d308b229a430e89910d7227841098a0b03ba077c1748497009a2ee45a8861713ca2f2c513887705ce33ca005c04313b224f468a802b191a278c4e08c1118960e0400584c30722369438c886513ea1e2c3c3834d12aa1bec4e18d7b1c320b8c22c8a690c3a264435c89e11ace084c3e58255046e278c4e188650056010c4ec82e308b21bec4c887cb14d2359c38c89f50d72386468a8c8d1382304462583810016130c03483911b4a0d344aa8d7b124617e460e80c904561adc5e58b070bce14dc10c81571b86076c6fc8511026602ac611860e846f27946f48359046e179c63e8bb114b237e456981db0bb602ac15082248477278c22c861d13221ae42ea423793221164432834d1a660bac11d899108b221941a68d3305d61a8435a8dc3098a04cc11b833c84771a8435a8dc30bb61c6c2628133044a1a4c19e81b10fa608ec2c1422b8192264422c8865069a108c5e4869904560bac32742e3927a01a41c8895513c61bec38c886502f204742b08a65180619a40688aff13ca10342e48d550db211545c1406380c62d642c8856b15d908ce24785b284330e4c01580690c2e1a646428bd713c2081463d8b0309362a52021c04314d102ae69488391932157c620854b10e60f344518491076612343688e110e5e2ed451187391a55010e021872d13c2278c432802b08b201744e186fb12aa27d454c861d13222d8c1bf866b16ae0c0c57587b10f6a2abc20585c913b2178c29e89df195e07e456481670c7235845e5823304321a8408e80ab0e1a05f44f980f913ca0e4c499832a82472b94509858a80c716ac5e5405d9346256c42b404393c209946b3805d171622b44f188651a5235ec0158c8d1b4a0e4403482050e32282c1e88c4b13fa3864030861702ce27645fd82e30f860dcc62a8c990abe152c0318db108b2048c1c8806913c208144fe805d0b1e00ac1c8806913c208144fe861702ce276434c8a0b01aa033402189e5160629fc25486948b1f32142c7802b072201a44f0820513fa185c0b389d91606126c34a458f93ca0d6452c4123824637e426086fb12aa264418187cb0b1e278410280690722) (q (ReplayFast.packedGroup 6 0x8141c6891706260ba41a2836105ce09045bf44ab88ee02b43054387840a0e340eb8709109a0ba41c3834506a613221d3c3f10d22279449a897106262b343ae8665168224ac21e896514e2254c4c2897d19450d461cc87548687296414b887906ae0d0c17a8c4c83cf278410289dd002e0e340eb8ca7049631d44f289350d0e11dc2f087550b5a1a9c444891d121a111409a86a303ce356c5818acb15bd092e63a887713c9005e00b89e2831b10dc6df4183886e12aa0a1cc37086e2b3200ec281087a11aa00bc3910a160d444f0820502860e4428589e5186607d400b8e4d13b226d4098401793ba143c0a18c8d1a2a31845bb87fd13ba190c25984c313c208141c8850b13ca0d6452c8df91866264c0fa8de91c32359c06a8cd912de00740aa8b8b0d6e060c58c8d430b3630445858b71067a32640c68b111b62152c68e862909c6005c1258459160e04f442e842b08f2015c6ac424b9b4a27441e6824b04a60b544518491074e12343688e110e5e2ed426c8d6f14ea1b9462584888a1f350c4ed435193c2279463e888712aa1dd200bc39118fa0a5410281f5026a0ac421b801702360d42286cb0d13b1142e38c8955102113de43b85a50b46309430544ed8536396a189c3f1159a171c120c4370e05050e4f189e1040a09040a189d9127a15bc38c871a8483276c189893504810c4e4f2835918d20e445d8414393c2081468089e506b213b44ee89e1040a34044f281430e1a02b447d80bf0af215fc2158391111205e469f8d2713a205a40b1836d06d2092c189844a89db0e445d889550ee90c5e02784f70f35050e68a8b770ffa312c0fd89dd00c220e443389910c86178463089e11a0227941ac8de914c208143438e191ace11dc2d686af0d4e11643aa8d431b16050c47088c7072222242c08c1108562ff418b863b026a29646d2868d18aa166456e8df90b86341c1d681db1ada2c44314854b1af60b6a120c877048113ae3f18cb889b3272c26c44e39af613020b5cd6f1b0613641e483c10fc20cdc0b541e78106021c0f3860a89b7075c38484c98bfe1c1a263cb1917162ddc62a859b0d8912f642e898285d30a7414f82e909772e0423144a9853a0a7c5c08444894b2ed443a83c1114615ca250cdf90bf216fa24dc8d711b2055c25244938b8e099a132c26513c1123e351826f023d12265bb8b8b067a2e92058cad31b02181405844698d6e13aa22ac4f11a35112630e89e281e70e341468a3a800737e46f489e5176a1cbc453800301e5041e6bd80cf01ea36944118be2805b041c0164439939a10e426b444583ae0e542a7443f8172070401b8077154903d66f484c1079a37e407a443996ea362a07acd6f01e910ce3908444884b21144ec83f108d610e421f870313b224f46768b2c876304541d843ef871e0a342c641fb80c212520d5cba1173e141428681aa804f07ec01343e18b921dea117c1d707a103d66c1822f193603d21e8c07304de153a1dbc44f09f90ed627985d0875f1f8c1e4438181261822117cdf91b1e08bc39f8a3909910dfe52a827707aa02521b9c073172508ce37a87f682772ddc1194027804e04ea119cb8b04650cf65bb885082d705ac285433188161972001cd8f1b2208bc248881500060eca195c7e50fd62df2171cded06e2086c24883b30bf215b2154cdf909410a865bd822b1bda02ac6fe852b0e72239214cc54708910a4e1408621089e11ec5c884bc84cb0f6c1da425588f61d1a11dc6e1128e131a11cc93d098d08de1c88b1284672c641db422b8bf23842110c4e317e9087e4ed895f0c4a1dc210dc5f90a390866277857c8417101c15441f580ea01dc52b41bf93ce081437641bb839635aa0d5c50f0ba1066e3fe8a72800b00144f3417d820e060433b416d971622b46eb85688133219404c403182020d8c01883308247060473140f5976a1cbc079c87516f60f346f688a71bfa384c2b340e58c520b6a068c2b71812086c0818e58812721743d289ec809b1f943f5402b926e2eb200cc6b510c23162007c21b118900362f583aa80173864368400594d20014324802b000a02e400c800d13ca002c01589e10d0221dc49a800513d6278c05c816708b22644011804d0bce28f400786b71481003e4f1845910ba003a006c9e1040a0014324802b000a02e40068018809b124c5768043978e14f4583401987223462006c00513c6350c005899108b2278412a802b024e28f405c89e100d2274c45a8b2115de003457c8238801b00ac0938a3d13c20d6405c806913a622d45908aef15f206940ce819b03da00640818412800b27840158005023a05e44ec800d00161a04391893d01260e445a8402393c61ec4212401786b2357a002c39100d200ac006800b13c21a0439189d9127a024c57489e30046003400589e10d021c8c4ec893d012601344f184591322179c175802b024e04944ec893d00162784340872315d2003442e88770e2e2bcc57680d113c200344f1800b0d0227645748005050610aa002c9e106b200344f1800b0d02217439189d915d21c5c102893d10ee2bcc22c89910bce0bac093812515f2010c0d2821f002e20f407a87030cae07545e38d33179e06e4575800481a32b44068887713b224f4568868110ba1c8c574871715da081462d852908b21a6407a87b308660ebc12a882b0502111c26d812311ae) (ReplayFast.packedGroup 6 0x5f6432841515aa2cec53386dd140a18241ff84e908f627fa0afc4ef02bd05de4ec851f0b69057e21e88df0d6e32146e3815c80b31d5c34c896f08d2057a00bc39113c6005c4e08058827b264429f86a50c5503a61b08c3a80b327744ed80e900b2005c4f180ad06bd016600b80e913c605f409e89db13ba31d44f08daf00b21c644ed81aa80b331d44f084430d0e17842f88433011e020c560805902ee077c1b08592835731d44f085f113ba17846d7884508861714146868708660bec560805903be10341a2836115ae1d5c64f84150d7a0b4c47a8cf90d86291a09ec0e913ca04f40d541c592c61bec6528535110e2ecc60d41bf9af60b6a0d5c9db13c627740be80e9002e1c644aa81ab13ca17142378064835702b41af417d93c6005c38c8a9902fa005c38c89e313ba03a434389db0df625543d781ab015a23ec523845d037e1a1c22188450daa0f542ee840f0e861d2c3eb8d0f1b4e1f320dfc9e106b231f410286ed110e1b64494867b02dd06ae1438c7d13c236bc26b418993b62ddc3fe8c11001a312c62a417d81d234044f2416b9896170a09ec579038903a60b5813d13b227740748c750b8227820b5c391027a27640748719127a05ac09e89d90b8227720b5c9e118fa221c60a413d81d204f463a89e114d104f600b871913ba03a41c889e302fa0d6463e81f5143206fc4438287136a264c05f8ad306fa1adc09e89550df633d4625892911a624e40d5816b1a8a304c110416b8e7234a46468d1516ee1ff40fd84c310de018438c8955151e2ff41d587c3193231046ee8c551bf235ec70c8c611b62190c6718d1d019e276c608868914c22f5c4ff84e302762e2c53483ff02d505f64f08a6882d7359c0ed816a82db02e40be4139970a06044da4085906e27944f0808507ce1e72074c0e913ca276411d89e10482029a07ecb7718aa131c675819a81d313244f082050722279400b89dd0e3224d407e80a710ee2b444f18865138227d41a689db0bde0d0c34c831301d21d0446e8d631b7d03f64f28935002e1c642648d670722379c64687391a52277468a8b770ffa318432184b3098621bc2a589e309a605b426989e30992005c4ee89e1040a0e4414b85451902279458180c7126a1c644328459031234144ed887712aa1bec6d4835f13ea0d34164876910ae1f2c20580fd10160b0c0858ac30d6e04e4371846c82db37e42888b2510ee17e456888dd13b630446c0850519d629840b6833d16162dc46848865138632646d8834d085618b406781db1b4a312c2718d6f19360f345da848911461cbc37288311af61f8c15044f78a7e28b44c242fd8a722d9c2bd882c83131164432871919d601cc4ed8c85157e2cbc4af84090efa1bd4679818905f9134e4f280a78e32029a1bdc6e113021484293837b050113264ee84a913c510ce4ec83f10a3e24f42198266897327346d78687108a110c25c85ad11d61e3a254c9e50dc226044228443126a21dc4e68ad1136626b42908d3b07da0f9c1bd8984802f29a400b4131872207d41ac8205136a04c45ca446781923362225ccc916690eb646e88ee874f276438188cc863f2d144b042e1879a35bc15484d91769058e1c689f10bfe058a0d9c35306d20c2a0b9c1731a4627c20b1c25302d20b8202ac38d018e309c18f8205142201d403b86010692136a00bc9e313ba278400b81b302c60e9c1c68205082231d44f28877126a015456881e7068602f418f8c4f1422309c03a8077113e18041b489e309b613dc5f243a798ea279443b893500aa2cbc1d3842b0aea2f921d3cc7513ca0e34102841110ee30944ee81e7018e309c18f8c67126a2b444ab8b2f03ae1c241d6829f053a0ba42548b810d4630bc1a78473074e113c26943a7874e0a021d6c34506920d5c66943a787da0ff42e3865c869f2b7466a405596660154392886c86930d4c1a74163802e0e340d989db0686278463a89e5040a10444ee8877126a2b440b1883718720c4c2d689e3015a0a0447d85310855058e1c6820518ea276c1a183a713ba278c102838d03ae1c244ed80d3068631d40b18135070e2224613416393b6034c0bc831f071a10444f2893510ee2b4456e83130b5a02b46ca87690502231447d816902c60d2467785310f7a0da436b844b04ce00dc53d43a793ba279449a887715a2276416b850d0d2214a4174834519de0b9c6d1818d0e050d0e23d847714210c4e5088b1500ea01dc34c8bbd12c22f6217bc3ed1372259471a42d793b20c4c286424b93b21c0c28641e788ce27620d9c01713c209044f189dd1a86005c4f08c7513ca24d44f18205071a27744ed845904960d0c5fe86910a5206cc41b872308f20b5c4828313159a182417b818b0f5a0d24301899305d506ce4ee89e1002e092c05e8c75071a079c6448ae9070e2b340d983a68687277400b89e118ea279449a89e308b2092c1a188370e4611e461c8ad1003226444ef8d6108560f9c3ae8a7109de18244c28d0b12fa08a4651434393ba2c646b38d150c862ddc3fe8c610966276c608800d16162dc44338a610d1a34241d68b110a9631ac00b80bd13c6278463a8de713ca075c102838d1b4a329c3848b8b13f235b468e862909c60f340f38c8d19121b9c6b98d6f09b22ed41a18df90bf21cbc28e822b015612846f684eb189604ea120cc7513ca27744ec85290a1a))) (q (ReplayFast.packedGroup 6 0x279448d850c809b013402c8c7515f901364f189dd009a279406a82fd13b5035602c8017072633ac02c80d518ea2bf206ac9dd009a11e461c883700b2005c1c989e513c621742e280d508de03f44ed89e51202244c6128ad1069e29ac31040fd80b2005c1c989e513ba278c2e280d508de01344f2847918720d3206ac04d13c627944ee8b6708b21c5c4c889e508f230e441b8877126a1c8c56889df1ac2099c1f38a710eba13bc27a86090ed2342c0a0897712fa08a40ab8b06810b10f4309405589c60b82026c059018e005c1c989dd009a129c66c89db0d6202144f1895f00a9021602c804d018e33644ee80170726129c4ed86b113ca278c2e28205045e2c9414b8b031902246c48c89090cb613da02acc7513c2276c480891b122614fc4c88ac9160e16dc228818b0f8d013602c804d18ea27845fb404d810a279400b8059123611d44848913123224046d280c7191a0e4c4ee8a611912035462580fd13c62194164804d15a21bec0838055070e22a44c88e650b720a4c0af876f02a233ca083c9e50bf21bec6fc8d1516ee1ff45c58b190b362c2c24a84c30f86326458889dd002e246448982c91ace152c4328de712120e4c54c8a430c5a27d4608867f09c60cf41e685c31146307c0678d6f09b22ed43978e11015612846f684eb10621b941de848917fa318434889911cca0d0c0ef40d593ca27742e289e2810b276c4f18d04809b34545bb87fd17162c642cd8b0b092a130c3e18c991622359c2a58865040a379c4f28da5002e0e4c4ee8411052e2c0c1108c611b6215146bd86431a0a18a41b58c110982136c24483cd1486033c372823b106213643f084eb176a37b41b8821b045602ac2fc8da31c1a076c0264059810a01644ec89dd0e32005c1c9810713ca04644ee8059010a041c4f289d9127a1a4438c80170726336406a8d5302e231f4441842513c104664ed864718fa17044f0410783ce1434072c46713b5021602c89d9002e0e4c4ee85c113c2021441b847905ae0b7c07289e4810b01644ec89dd0b82359c6468d1516ee1ff45fd83ab161612542618b8b072e1cec64c8b110a96278449e87191c32005c1c9820513c62194042835903ea31f46198a59110e354c4c989070192393456986fb02aa36c44ff86b708b218a41ff8107110e27642e082d705461624426849f044a18fc2778bcf08e1041e00e8135020d02164f1805913b227742e089e1040a36946b38c8d1a2a2ddc3fe8bfb07562c2c24a84c317160e5c39d8c991622152c49e871907e21e243488e19002e0e4c4f28de70a1a0b5c4888907019202144ec89e50a5208143488a5916060b9c54a843702ed021637d84d10bf237e442588650e321164288817d0936020423d81db026a18b40df401d87e21a44482801c80b3016400b839318ce277403989b50302276c6a189e280b302140e281310232016441b847913ba005c1c989e3010a34144ed81c5040a0d645d8899116ce268c4cf88650e32208c0fa82531369071653489e08233021400b839301ca278453440e586b2081452c408593ba016400b89a3133e278c4f289350232277402c89e513c607144ee80170726016441b84790e3202141028b031872278c05c80e5130907164ed82fc82331c5c450895508f22d9c2888cb71aae2e8a072c31f097901664f1811913c6039437d8955191a34545bb87fd17162c642cd8b0b092a130c05c80170726298402c8da510ca1ce470c89dd0c8634144c884591822062419e873b19322c440e28359040a07d40988bb113fe25bc6308db1119e2b4c62583ff1a0e34743728b291ae618bc6ee8d7b14d21f2c6b381f701ea0a044ef889911262a8a0e2ca6913c104664ed8d0481cb016400b8393050e31f44f08a6880b3278c4328719002e0e4c4ee89e5126a171410289550df621dc568811900b237e46bd8c8d1a2a2ddc3fe8b8b1632166c5858495098629844f289550cc202fc4ee89e30952359c2fc8877126a379c6d287191c32005c1c98d05132211646688c11031205f419e873b010232640ed8c4b1622170c2a5866d01c904664ed84090f0a0a4c0e28b031b4501666468d1516ee1ff45c58b190b362c2c24a84c313ca255433080bf13ba278c2548d67126a21dc56885c5040a379c6d288650e32005c1c98b030626368c6258c611072350c263864308b232646088db102fa2c442448d1d0c520a8402c854b0dca0464271840519e60f3436b82db16761dbc69442df906e276434883f103062aac4828ba7127a233416f89b9074e244418342c993ca24d44c082c886f7264436e8b9901ee14f44714307920e063c268828084a71adc00b839313ba02e40c0896f08b22c1c72b84e70a6e14f427986090de62bc42e888f31bdd05a61298169060d0d3643b893515a2208c4b9820517b6268c4cf8829106e0e4c60985ef04621a644b08985118a0a04542835b12ee1ef42238993067612bc6968743059e050410043139cb621a42b042db9af6278c6f38e191a2a0b246b38d6f09b2360c5da85f91b46147424883b3091a1b4470884dd1bda13ac5bd83c70c9a076a164c8450dc22efc4cd8cc313922cec1f381e306f50b0e3438b2b08ee077c736423b96ee35bc6b88d67106208ec3728bfd0d950a86040808d05250906228863f150d08861a983670741077e3c384150c1230820d5c40b0c41) (q (ReplayFast.packedGroup 6 0x11641028709018e01dc01b8baf01c6132c209817506a62b9a01ac9e513c6277400b89e7024e2d9c06f80350c020a0c38b8b6e806b279c00b811d024a049c0ea89e313ca037c09a89dd16ce278449a88370a72044c141803500de2aec2494113879e096c00084ff02262dba09ac9dd16ce005c2f384590d6228d44d78723165e14e430481318c3e1b4a06fc9e313ba005c4f3811d13ca049c4ed8323126a037c44382970c020dec01b89910219037e4f089e713c6005c4ee89db147a049409381d5018e27941918935106e1cb4719813717821afc0c0803914a6042c07180df169e0f3c12d819d04fe0adc685813510ee2b44098413793b6005c4f28323126a04744ee85e708f230e442e8459132221dc568810d05d606aa09ac47b090a17d2089c1b101ed04364ee80170bce11e461c84590ce903f64ef8d6081d32ddc5c58b190d95030e60889db1632122202acd6700a902f64aa88ce816f13c4272408f88f230e441b87230039022e0838a04802f005c4f3408784ae3424646866d17da2fec530816a80db10f427789d6809b0fb456e85c70cc9005e043806d13ba013400b808b13c6023c1c98c7d09722782045c087002e0e4c02689dd00da221c14389e3011e022c4f082050db22b4a052c5e10c7a14dc546408b8972278a043c9e513ba278c2e2820500da005c1c9808b13ca27744f185c5040a01b42938017110e021c14b88dd0e260d6c4c98ad28117022c041834506c22612043c9e51a020132036c06d014a31d44f08bf680db277400b8393009a02944f180b713ca1714102841100da27044ed80ad06bd01b605b80a5002e0e4c4f289dd13c61714102804d03ae11dc074826f18a2021c4f289dd009a02dc05280170726278c2e28205082202f413e81e703ae03a41378c5108ee1a1c443829f053a32746de806d104e207c411871705ee03f4140819913260c2c10a879b0c02030c141859f0f7204341334087802e0e4c4ee8cef009a044c043808d1309044e4f2868713422694480891912262a740a087bd05ee0f9c36b896d186210f463f81d0821b0fcc0c140fd83a204dc1d840bd81d201344f289dd13c617141028017072602940eb8477016e10440d9868713b6064c20f81850646044c01c86fb017a294c49a83630a8603f414e8bb31226242446440fd84de314464e8dbd104e385c602814081d301344f289dd13c6171410280170726029423b80b7082216b407486ab19960a0407e89dd002e221c4808ad081fb33bc4c240e98b5a27942e28205072611dc34389db01d2279434389db072624d42d685c5040a11dc4438ad109561824140824d0afa30e46f2833b086e2134425884102a903a667789a913422694489898509e237942be884d10820cec21b8154817b279449a891315a102de4f280a5009a005c4ee89a1134a246448480e9026a043410289dd009a279421a8017014a2424489891912022a4c4d485e107260a5c581854513c6285407e899306d60b0c20a8a5f016e291c59d89db08161b5c05e831b00e6242c258841314a2287a09ac135123224042f0866f08961b5c59d878313c504d64f18b250a221bec4ed8503015a074469c410d93ca27742e289e281d302940eb80171226240402689dd0d0e0e4c23b85ad1112118c6f28ad1050102964ee804d13c605dc05280e902be05bc0268017040a1c341c98c33132631f444389a513422a4c4ee86870b5a0434026888913ba03a40268017014a08140af870d015a16b40b7839318660da41b6899318fa0a5444389e3134a26844d48687026a27446f282810de60b340a1817102f21aac54483b5134d05e616686f3015a264c4d289a11c2e19c405c8179134e281c27985d10581043644489db0d56255c13b8b2f13c604d46f282810de60b34632819715121744341810d08a505de38c89550b5a02620b8c26f030a00e418b8bd482871a1c6f289d90a3e050c3df416f809a19f400b415f809a34044f2415593ca24d456880ad11f60554305869d0a2e1ef422386d71405055650b89550f6d03a6026801713c62774074804d0cfa005a074c9a1134a03a208ac0390172322c65340e993c2110c422868701ce0f6c3cb8609059a1a0c61d86f30db617442ad879f0749029602689dd0bc2005c34383930ce219f40af80a5110e31f44f08443108a1e5c07389e301d226f4640834b042632a2052c04d02be029400b867d0ce227742f08a930d0e0e4c08a8c7d06b2081414382951432264c0b889e3015a05bc09a8a930bc219c40b880ad11f6278c33e89a90d0e09c454b854f02360ac40aa89e30ce226944d085e11b161164166826719fa1b3c56c411582be005c026867d0ce227742f086870726278422188450f2e039c08a836102ee084c4f18cbd130e11444634177809a27746d7801707260d144f18a3709ad03a64f083db108a110c4c3828101d22cda0b7c2870e32354c4aa86fb02dd05c64ed8957077504564f08845088617840b889df050204dc08a87c50c66084c399417193c2211422183d318762ab44f1415f93ca21dc026801713ca24d4549817082ab37946994153923633b20a8cbfd08350506095813193720a0208cc43d08a212b409b85ca820f10f410c40fd93ca23fc14086dd02a503564cc817e80b30d9459d404d80b2035402689dd13b231d42e089e081ab01344ee8059002e) (ReplayFast.packedGroup 6 0x494093802f009a00d402a8de913c6279c4f08017023a010c4c889db14c22774017818100e62aa40928127009a003c6b38c8d1a2a2ddc3fe8c4b03f6130c030883919322c442a58c11001a0e7431484e31a3a190c6308e190bce116423c8c39020e156405189d314b6276c0c38036814737e4175808f03b62ff43468d070dca35cc6b784d90772228c24883b3091a1b44708872f079235ec6c1405593ce278400b8043005e049409380d10099010e4ed802f00e6279c4f0801713ba06045548125024e01344f189e5002e04744ee85e70176277423c81070fb500be01789d907e22774007851f17f6323400b89e7023a2ddc3fe8c4b00c220e464c8d151ace276c608800d073a18a468e864318c2030c3728d731ade13644f181fb09862c442a58e1913a600d46d28bb50086028c23182d7159a35ec21e84371b06186c090813b14c61052021c01713a6276449e89dd0d22047422c81250bce279416b846308f62e04000899110ee2b4412582eb031900d64ec893d13ba1a441f88017023a11642f3808f027e13544c88630805f276c05c8c8d13ba005c4f3811d16ee1ff462580611072326468a8d67182200341ce862913c234743218c6101861b946b98d6f09b2278c22c81fb09862c442a5800f1c32179c10289d3005e005c4f389db191a277408e8b770ffa312c0308839193234546b38c11001a0e743148d1d0c86318406186e51ae635bc26c89e308b22c645c581fb09862c442a584e3001e38642f384791872010c4c880d11bd20ee4175808f03b62ff469e87e30792165c19b8d7b0fc100be6d28709005e05a44c880a308c6153c11f8c5f1af609b46c182d5006e37e407a82eb094a24d46c78d91101e26fa017cd671ade13642718da5176a0f044e9811d0bce27946f38055005e118c6bd8d8313220bac2fc851d09220ecc24686d11c2213746f68b7b1b1e36444078034806f274c10289db01720a1c1948ab9188e125c70b80370825028e4f189e713c2081400b811d1322274c64689dd16ee1ff462580611072326468a8d6713b63044006839d0c5234743218c6101861b946b98d6f09b207ec2618b110a960494093800f1c3211ec03b8b8115f206941448d7b037237e46c180f51cca17e42528d8f1b22076c4038add10961444432849a805f276c19484d909c636945da83c10172051401780a3074635ec6c18b7b00c503464f189e7002e04744c889dd08f230e45b3883713a611644ed8125024e179c49a80d101c6005c0938125023a11644e989dd08f230e406889e1040a0ca455c80de81c70bac38b887706f6277c071899113ba11e461c845901f9038e5e58aa91bdd037e06f849681a327841028359132201dc1188b8115f2069414481b9044a2abc73285da8087277423c8c3913c6005c4f3811d16ce003c391883713a6278410289db14c202e46468b770ffa312c0308839193234546b38c11001a0e743148d1d0c86318406186e51ae635bc26c845903f6130c588854b09c6049c70c85e713ca379c49a83b900860ca406889d3040a276c05c8125024e051403b82351702279449a885d08f22d9c391883708b2276c194829b156e06dc0da802f014606c40d3827f03e603dc15b840b148a187c0bf8b8f09ca1ad43de897d12ee07fa068c0df092e0a6c0008ab7036a06c40d380f70c3e099c3de880303c62b9c068404393ba11e461c883708b2190c63080170bce0aa44c882eb03b6010c1d740df926a277423c8c3916ce1c8c41b80170bce0a0c01b8abb0a2629c42e38abd0eba099c086860913be263c4c488f90a5e25f44488ab10ab9018e1718596809b046c1e8404393ba345409d803517fa1a440834035926a26fa007c9dd001e147c4f389e113c600d44f28359051a276400b8125024e075408e8a3d08b2010c4ee851f13b21a445b38479011e0e9c0a980570855010e1028991009a24f41f88017024a049c0ea8a3d13ba096c5c08283088a118c24e86a3086e351c1338191008501664ee851f13b21a4423f83a6809b11644ee869107e2278400b85e70002069433281b90c320bac304804d109a3144112880914ed013649e89dd0d220fc423584371bdd010e0c78430806b27644a389dd0a1a1a441f88017024a049c0ea8a3d0bce2474486891b05ae215c425884108c611ec5c08001049610dc25b830516b628944db8608801f278c4f38017024a049c08e8a3d13ba003c14680631a86276a007c9e313ce005c092812703aa28f44f0803507a234144f38017147a049409381d5018e27944ed8323126a278c08e845913ba179c0078887053a18041748b81006e26445688baf0852104c4ef80dd00860132007c9e7002e28f4092812703aa031c4f289db126a278c08e803513c20f4422c82050e1227742f38c3d05fe0bd406f825b033a264443b8ad105d61824068800f109621042318c5108f6051435184e50a92139c05a8b47059e1f9c0ab400f802e179c4ee811d018e11644ed8125024e07540ce899113ca24d443b8ad101a20fb407189e510ee005c08e8991147a049409381d513b60c8c49a89dd0bce23a40d880590f7a013445c800e81c70134455853d123a0fa461a875a81a30bac4ef82811796034202cc1b113b611642908803154e1f54573897d06d60d9c0ba83f50a8631b452886310d6a247402c40df93b630f417a82ff0646)))) (q (q (ReplayFast.packedGroup 6 0x14043dd89f3131e0462007c01713ce179c4ee843d009a2764348811d0c7e1f4c04e8d15000634a46468b770ffa312c0308839193231045fd83ab073a033c68e86890e7207ec261886f1bba278c3ab836108a2010c6f4800f0c8631840928127147a27846b38d6f132226f4120863113b601546d286fb12aa00dc38c828d0fe2034c43287790816169c16e82a70362069425d8ba6806f386401b88310dca137c0744059882a21944fa4055809a278c4ee8b6700b21ec44f18451010201344ec893d13ba1a441f8883710b22d9c02c84650465013600189e3009a1c644aa8098809b27744f1804d0c7e02a2026c00f0086278c0268e19000632344ee801713ce04746b385e7132226f412089db031229846d880cf1ade137c00187391a52323468a8b770ffa005c4f38c4b03f6130c43789dd023a018441c8c991882377431684e3008637a426c83b91822023428289e30102076c3218c61147a2e2c06186e510621f8c01b83c91b4a165c0478151066d013600b89e713ba04744f18719024a049c51e85e7018e0bec14689e106b2114431f82b7040a05a43f889910a0e219417789bd048218c401e86b713b6150c18886fb01fe04140818227035a08941e28e168087013400189e30e32015402e89dd002e179c4f3811d00be1a644f1804313ba005c2f389e7023a017c34b868f13c611440078125024e28f4682806d13b6201466b851111be1ad428b405d8006277400b89e7023a278c2f3805f0d2e1a3c228871910ca01b4402880b0df6029c46f824d0ebd015620a886513e9013600789e713c627742e28359126a1c6400b85e713b20fc4348852900be39741028415137e2fac0788be91676186444e849916fd010e0398991008500de26c8bb509c60ee42758062801f27944f1801713ba179c38c8935001e260466d87c70eae128c176400f93ca24d4001871913c6277400b85e7009a005c4f389dd023a278c4f285e7001e01cc01b805f0d3217d44ed8991048100de001801713ce27744f189e50b8a003c0398205147a00da026c9d907e21a44294805f1cba10545f580b512aa291a007c00f1c32000c39c8d29191a34545bb87fd002e279c62581fb098621bc4ee811d00c220e464c8c411bba278c6b3862d09c6379c3218c61147a341426380c31b621b9406788311ade13641dc80550006005c4ee89e313ca116438c85e70fb6013402e806d0d1e1a5c262878b1ab901566d28bb509d6018a007c01713ce277408e89e313ca24d40928127147a179c06387f1001e01cc23189bf08a2017c34c85f502b2276c35b8222801f01544f1800313ce27744f28017147a049c09287f110ca323408e8b770ffa312c03088391932359c316800f0876033c6b784d91b4a2ed439c8d291a2a07ec261886f188237742718de707722ff43218c611716341458c8d3d13b630442758a61083637b41b8821b045602ac045808103b60caa045c9350e322b545338463140a11ec22a405f887a2c9a02ac01713ce27744f189e50bce0bf402689db0d32015403985f480ab277400b85e70006279c08e804d0d2e1a3c4f182fd13b61f6c228808d0e3220dc4548b6710b211e402e806d0c42131420584050f16253430f882d197636043ec831b0219003e49a8719002e279c0928127147a27742f386910fe2003c03980cb0d72017c20a400f802e27744f3869113c628f443283f1126a1c64007846308f61154045404d926a1c6441b87db1282017a021c2410bea276a01bc9350e3210544df828b13e900d635086b5098900764ec89db14c2304458c8b8b17fa32345bb8c4b0779003e38c893d07e227743ae878d00390036226806c8007000c4ee800f0b822762001c0170006279c4ee811d13c6003c6d784388007005c001811d13cd000e4ee89e31a86005c001811d13cd000e64689db16ee1ff4608800d16162dc464c801713ce0e7468a8d1d165212542618b11188a049451e89dd0c86318401a8e1914c2003c221884513a601544f1873f0006003c4f1873f00aa369400b89e713a632344ed8b770ffa30440068b0b16e232641ce8d151a3a2ca424a84c3162231146258125147a01344ee864318c200d470c80b914c200dc021818100e600e408a842301ba1652021cde91822277468a80c30b821b945fe8d730c5e04ec43a8132800737e4001800f0e7e369400b8c4b147a27743218c8d1a2a17e415685c517fa010c6ed813b1ae618bc6b88c9b094a35ec6c1400380060604039811515520fcc23540039bd2369400b8c4b1a2a276c5bb87fd182200341ce8d1d147a323400789dd018617043728bfd1ae618bc09d88751ae20f3464d80031af6360a01bc125147a1714144820507c62e044e8899306d6116401b4055801e278c4c889dd0886211400b85e708b211e417589950702024c659404d93ba003c25489e2806b276c19180b9002e279c093812503aa00d417d8bf0806b278c00784a913b9003e0078017147a279a007c9e7009a003c01a89dd13c2005c2928042809b00d44f18d048087274c1e84035801e27744ed89e313c2279c01a80170bce053c0a68147024e04944e9804d08ee153c35186a708b237d427080ad06ba26446364035801e27744f18723106e2d9c4d4835100fa2d9c4d4848506a2015c38f400f93c6003c00b8dad13cd00be29c8130801f278c00b89e713c2) (q (ReplayFast.packedGroup 6 0x277c21e8bdb004f2a5432f861280372794294893712aa1a445bf87ad087a10dc462870301de310c66340118206279c102800b004e26ac4f1801116ce008c5c4800313860a0c38189e70206006c1ac81af15d22f0c4c8804306ea221c5d88125024e125c21781b91046116a021c0110016278c5b3802300aa2e2408189e70036009c4cf83e50d2200641ac8003035e264423c825110461864670861109e6323a013c9e3001600445b380231712000c1f2870300aa040c00d8ae917861a444f38991003211e412882050e363384165893b12620cec2578ac7191e206c308401b8016278c5b3801115d22f0c4f280230e06255460e401193c61164005885d13ce040c00189d9003606bc1848043004e26ac555899f009a081402980490022276a026c003035e279c01a84490412014a013c1030016278c4f389d900362d9c013804c80a70d641438c1705760d1a013c45910ba264423c80030df629a41288455040a2abc670839b045a176c15c827f0382009a026c00310ba270c4aa872d0b9224a43a689f4806b21745b3899108f2270c4fa804d0df6172456284bd006a0032024c45910ba2d9c4c8847912ae014c358811314922ea42e48cf3078603d2008c0b908f2000c1028823087e2a0437e8011092e02642b08c8503b9010e4f1800b0206279c00d845910ba264423c80030df629a41288455006e08142c28aae8027264422c86fb155e00dc23c885d08aa255443b89c313ea01bc0fc80128037002c00d88230891007643b845910ba2d9c4c8801908f204d451a81130df20ddc3ac401b814e2792009c53d09362b22005c9e7001601cc4f189910206000c1288081040a0e4411b80a3021a090c38e86a313ea255437d8e270606004c37d839100e626444da818113b614fc2038bc508a2115c2e48ce30eb2231400e89e48027276400989e506b22ec400e88d315a6078c14084510231004e43b8e1f01ca3072005c9e713c6040c0018251040a0e44086800b035e0d6402181c115c6274400986a315f2007408a80991a86049424b8a9f028a052c0dc81ed03d6006c0b28363008a012405740438206000c005820504a20e4408689e308b226444aa86fb10ca010c00e804d056217946a882eb0a31013637d8955138626442e480b0808711644c88119000500761ac8391040a000c1f18e37058e0042005c103000609441c88205003a274423d8ae30d46279400589370d2221dc4f18131006e2b440838280803b002c4f289e30006255443280370e321464686843d0e922b32005cda51bce278c2548d670206000c05f8d7b16322e2c5bb87fd009a2c2c5fe80cb092a323464c83bf07220814128810d13ca07040098ae30d46274423d80b506aa27644ed8a6100861b240fe801d01be34ac06783cd01723044384838b126a21dc56885f908b2264432189550df604c40f881ef0266277c2098c610852312c60589f901d2179c0058a591bf102fe4f2893510ee2b444ec8003020608141288391021a278c22c89c306be255443281310e32198468680bf0e8a1d3c3a487bd11ba2314304843d096a11ac23d8473099e04a44b740b590ee255c3588d431b5a02d46ad413587ba100c5b741339a0a276c1c8811d0ac211ec03a80b50c4e3722098c00307fe095422a412393ca24d443b88370e46000c6ae87450e9e1e344b387bc82430afc72d411997ba1f2c4078ce0822b279c08e82050722026411f411389de0eda086c1cd1775040e4f08a6881a327945d486f91322255c221800307be2cf43ac81b105a60344152405595d220cc23f8055171103461b089e501a20a1c15d82ae81fb000c41988470722181a07bc9450b5d03ce29c88770e1e1814667832681bb1454535837881a326042a883d68017002c45186e501ba31dc63c85fd076619643ca80f28017037c32080d1079a228c06e83b3091a002c3978bb509b21ce464a406d92fa01b2078c6910a5203c207ac9df050214cc31c40d19af60342079cc95091a1364079408793ba10f402f85e7010d03ce5a5800a81e338b434f40e9873e0ef468f83828023004400a81a281c7276c06681228017384400540df9a3e2ca206ece190921034643884c0819f152c26040cb83ca1cea061c37f13c501be394806e805f1cdc01740bb8bc204f205ac4ed13cd02ae5ba841680db267c036405f80be2772052c991014902a607989e681470e441b94099943607d2049c9530619023e0b689da8117187c4ec85290d222e1449b800313b606041948b31175610741b183f30a86162c21385df0bae33fa043cb031529020e52c8b0306b20cb2040c125024e2c7c11b406f93c61b4c133828108a2097a012caf5004901b641d89330ed501962418b4c80c71a1c4f08443130219140318ccd1646039a031c9e11302067a030c9dd0886212441f400f934a003a02ec0c718ad00b601689da80b306a40de401380ea004a00bc9d90d22005a02ac3e512d501362cd819a806701bc019402593b602e40918b850049010e4ed8c11010d005e2b88b9c801f218c27d40038006005c08e89e680071c644ee8003001e278c4aa8064801f000c4ee801713ce047438c800f0106278c2f3899112aa1f4201bc537132223744aa88771591003e4f180030e32016400b85e713ba01344ec86910eae24f438c83f10f12278c007884505da08e44bf8979097e) (ReplayFast.packedGroup 6 0x1e00080030722278c0a480071ad61c74102825113a22a62003c0010af2255c1c889e302921a1c4f084430d4a178429f89910be200243d58aad0f4e0044240867d004a028459185c901561c745b489e519ca24fc0058007159228dc31a82d30c1a00f2008c00302920e444f087ab0e221a8c04989910a7e178435284430af21a1c6be89a1002215e43438d7d13c21e9c55687ab0be2264422180030e3a243c6728b3f01ce025c1ea80ab16de14c404e89e501761bcc3748759050e0b4c0e78ce9051d00460138dd30022007c4fa87910c69009e4c88ccb022611640b286f301e9002600089e112ae009c240867d004a255c000857913c617c42e48927127e264429f85e108861a1c00180090e56001c56480f30156085c4f2809d0ca60b4c155828f03620d8401d85fa804f278c00089e10be214fc35284430af2255c1c881490d0e000c013802b0062070407e8ca700c62cfc108820f13ca0fcc0168b3117560acc092803901f602444ec8a2901ee03b2016c02d000100c6000868713c627842218027005600442bc8d7d134226944c8853f0bc21a944ab80030df62c74016803118e6101c1058cdd0f2216ec4ec83f3021628a405c852c807b1f7c64f403b8c2a18ec03040398b920344133403193c61bec00085f113221784221839102921a1c00185c91a1e0df4564893f118a279414382d3193e06c438a80ab1712099c28d89d90566123c038402d8d4a15e420489fa8023039c07e80108057278401385790d0e35f44d285e10d4a110c4ab802b005a17c44c883910292000c37d872b0e6218145c482b30a62276405d827500e100b634389570af2278422186a50bc235f44d2802b121e264429f89fb0b6e1bec564877308bd00ae29f80b301ce16ec2e785cd00c1009e4c8853f0bc21a9466580a5179a18aa012c48108fa17246f5401f8df615e44ab83910292000c3d587a70e221a8c3bc84071862002a008c6fb1389002e3d583d5110a14ec43d8c0d1c39001e37d85870c0900064aa80110016278c4f389910206000c00380010f62220c39a86f9119214dc051899117c500064f3810300060044051800b13c6279c081800113ca0d645b3801f13b21c0c3488b8907ca000c0d78025110e2e345748bc308fe015400389910df6232c37d89e506b2000c0d7820504a2087419d8be3103612ba012c00b13c62d9c00f89d915d22f0c5c4847f0e060f941978691000e279c081801100062a3c1ba80a31346267c4c88d5d10b21bec56983fb11a6078c140843d025612dc40c85011b35007e4f38103000600440518103000600044f281af0016278c4f38359003e221c51083090eee2d9c2e48283079e0d1c01d870b013a22145e1802b13b602e41318007002206044c88b631aba1bec1fd840b013e232c01389ab133e268c47b8cab00d635943c885e7004a150c4ed800306c6040401e8a69021e00c4130833500960112013c0030e9a1c6a012c8ed0bd9007e0818003000227940d7800b13c6279c1ac83090056001c0088b670146276c05c89e5030226445b1872d10b21bec5698cc51aba0c0c65780bd0a86355c14181e3005a247c14089ab056e01ac16c8812800f002c011800b13c62d9c081801113ce00ac000800713b22ba45e1869113ca0a1c1ac8003035e276c0c0870317120a0c1f28065171a102c15d82bd056a0d8c06683cf068d001e4f2828706b2000c0d789db030202e4184801f144235345b182b5192100064aa800b13c62d9c01289d915d22f0c00b8b57171201ec43b8b3d0df21a440368529126e004401589db030226440818e55183a2d544d589a3000e27645b380171712000434889db0302279c013803901c6345c15f8b850a8a2f24093805f0115009e5b389d915d22f0c00b8b5717121be44c88859006e047a003ce6511a62ffc46b88970a0622442a18041140e009c14089df01e210f4228862308e2001c262404193b22d9c00b8b890df226445748b57178639945f1402793b203bc62183eb0841009600889e70206000c0518026803f276c01c8003003e02e413181811b422bd4071802505e6023c162835d0b2a04e45c283cf008209fc15e810502120e1402c40278056276c05c88770016278c4f38b67132200445b189550e5a216437d8d5d0606009c4aa800b0e5a278c37d8859060600dc43b8b671322014c03e805700dd014e01589db0172002c4f18b63081600440c08d17057e255439686fb10b20c0c6ae887716ce264408180531356267c4d1854511e21e442f380811aae2b2466f8630810300ac00589e313ce040c00889db030202e45b1840b057e345c02989ab0a8a000c1628b671156099c1418203092d009e2888d811be216244ef843d0102027c20c8891112a0e440134081985217a4447888b1356009a029c95500161cb44f186fb10b20c0c5b1887713ce2d9c4c881031a26081404f8d57068e099c6798ac906c2148446d88c513be0212015c9e30016279c5b380110206000c01585c901460122015c9e30016279c5b381030006014c4f1800b0056000c4f3810300222764051804280a727940d7805313b22ba45e18e530099014e001810313c6279c4f281af061201364f2853f12ae264467188d11591012642c86f680872d9c39b853910ee14fc4ab89e713222d8c37d8391159210042038c5d11b623144468891112a))) (q (q (ReplayFast.packedGroup 6 0x54504801113c2003c00289db000615e4009800b002227840048069002a2734001800513b6255c504800f0af2279c08e8017003214c46a4878e80331abc36c89e10aaa0f6c52e809506c225fc4bc86a314f221540548bb1047a1c74687892f03c1005e4e689db0af220041fe83d900f203ac61b83f880170024034801513a20964504801113c2000c00289db13ca21dc13e8981001624d4370805b00ce0f5439380d4802b278c00889e10f82000a009cdcb1a8228c42288cfa8023000c034800913ce361400289db0a49003e00180050d56276a001c00313c600146a189da8007001c4f3800f13c6000c0b38069000a276c08e89691636056c43f8c330d6e1bec3e788650e321f240888535089e1052007c011001e278a008c9e3002201a400289db13ce04744b480070ac627940048d850e461bc2008c5c513c9000e00280070012279c4f18003001f00146a189da80072784102806913b60474062800f1aa20054001400f93c201a408e8d850e4625a42b186f113c90026002871913c62a644ed4007801e00144ec89db0aca278c4ab8ae9127a001c00489e1139a278c4c889db0752116467983d5122a2fe2004c0690022001400489e2802336144f3400f8e3200144f18a9913b500364ed86ab053100264ed85650d62255c29f899115d2008c0048389075233cc5ab842d0c55002e43b83ac8013276c2b2895701b9001e18c89d88007279c4da8e2b066608340978c32800300041ca89e7000e000c00089dd00160fbc4ed89e30012350a005c0030002072c4f1800b00060004003800d01a6255439689dd16ce264414289e30df632b40118cae801b278c4ee800b000e00944c889db0092278c5b386fb000606bc00082f90b921d6402688970a7215da005c001000e0a340128003035e0d6417c8bf713c638840dd81cb04a2081403a8d05048a338402289db0052011c291827b064209e2004c11d000e009463a8000800f001c006800301460092003c00713c627740008011052e000c4f2802510ba11e400489d90d220ce449b800b13b21a4423c89e310ba2d9c4c88887002e2ba41338b5717861be43668c0100f63994230873c8013001c000800d13ba27940088887052e004c4ed832300060064007802504c6002406989e308b211e442e8991053e0a740e18251040a10fc5c0849704923214134826d15422c1c6d984e71cae12c44a584f305a100264ee89e5000e00444438001052e004c4ed80d313c60a7c14e80091b81004e23c89e310ba264429f8c2b0d62044c06b8b9907fa16742d440118006009400680a3000e00344f289e313ba2d9c0008003001e007401189db1516276400b8b88801b001c013802513ba000c00083390026000414b888713c627745b389e5126e255457480110a22003400d88910aed004e01289dd0006000401383390d22001c4f18b6713ca004c06980c9018e036c06c89db0682005c1e78b25005e021c2de401393ca001c4ee80270d2200045748013126e278c42c86fb0e5a2554181801f052221dc5b3802b13ca001c4ee80270d220094001800106722ba4009893713c6216437d872d12aa0c0c00f8b63081600dc43b8b671322047c03787b51c721bdc04387dd1a2d00ae5928511198a16e44ed88910a86017c0c0841901fe179c0ae80e1002d004e4f1872d13ba003c5b38012804f277400389e513b2009c008c9e300020a5c59289db16c61cb400780ad002200d2013c9e3000e216400089d9018e000c4aa86fb004e00ac4ed872d0ef2102c019818113ca009401681c905ca125c07c85450a86345c65b402d93ca21dc00080270006276401589db006606040638301000e278c5678d81005a11fc4dd8206805b278c00389dd02462764013802b13b627740c08073155100ae00389e313ba010c4f2402793ba001c4f2872d13c62d9c009800f8d2e01b2006c9e30df629f404f8b0e8017310c05b400793ba009400182510002072c10282450d4606ec23d8e2108aa001c348807700ea18044f2893712aa278c37d8877003e0d8435d8bb90faa017c24b85b903420b1c4f74007804a000c00081bb00ee01d430082510396081412289e3029227744ec8301018e01740288007061e0c8c384800a800f00040128003037627644aa89e5039621dc1288205048a1a8c23d8e2113ba278c37d800708aa0fdc37788cf196e003c2dc88d911ae188c02f800d100a3302005c9db0016350a012c9e117ed006e4ee89e50a521a4449b8877003e1cb400d8a00803f279443b89dd0a522dfc71687ad087a22ea008c001053e0a741c7800300662872007c6b5131a339a005c38d023a388c1a48162800f00042e9891d13b6000c0e5824710be348410f400193ba00044f1800716ce002c2bf858107321be45ab885d1501002e003800113521a1c284400996ce33245e189a91c9e02941a886090f6201ea003c9e713c60004343800302920e4400389db001209441028d6b021a2744388871d038e125c35189550df60c0c3bc89f5004a102c05686a70bc22644007800b030209cc135801112aa276c1c88149099a279460189d901720482008c315137a19cc1408aeb03c61e4c22b80110136268452c8da9064a0d4c1ab8543117e0fd40414011932208141c886870b9223542a18da901f2020a005c9910d4633c422c80a515d61822004c9e114d1) (ReplayFast.packedGroup 4 0x13c03f81e90111006e4ed89571a1e24bc63489a1002e15e400e89790d5e113c00f84f910aa045c5e8400d800600144ed89e7001600640048069002a27444ab8295001e15e4006823d0236006c0bd803f009e01fc044853f0d81006e0348015000a279c00889e10006002c4ed8019001a08f438e8957051a221c634867d001e005c2bc801b0039007e35789db12ae15e4227848b09fa2dac27c853b040216da00ec2810de63632006c003000a276c4f3800b00320a340048069002a221c634867d12ae00444f08d27067e003c00b836f023a1b640098aad141215e4351826f003a0014004800313b615e41378957011a003200ec28101861b6c141848b0ca20c7419d83ca8033279c0048069002a2744003811d003208f40e9801d02f61e6401f804f00fe07a4044401d800600144ed895700d2005400c823d0e3a00444f0800b13ce349c1b7800f002e047436c89cd0af2006c14086f30b0e121c6c6401b802227840058d27089e065200cc01113c2000c0058dcd000a001c4f38d2706d20024034801513a20974127836d06de003c00b811d0db2004c3d489cd13b6255c2bc86a304de292c00c80c705e205ca00cc01905021bcc2c38487186e363200cc9cd13b6255c2bc808d0882113c24583e11862197433e8663173613f2009c00900d2)) (q (ReplayFast.packedGroup 3 0x2d9410289e113c6084c007800513b6000c2bc800902ce01a408e81611002255c4e68017001a00442068013023a08144f08211081a2be4060812d07ad004e15980131a921b52009c0050006003c4f3800b040a27844f1801704260992008c1d913b6255c1418331004100364f089e50b42192a005c9e3000a276c6a1801113c2004c001800513b6255c2bc800b0a6235241ea400b93ce00444f080030016349c0048069002a27441b78005001e047436c80130f522ab44ed8019110e0a541468c690cfa00344bc801b13b631a44d0801712ae15e4351826f003e0a0413b86f3186e363200dc23d0e3a046c00d817b007e) (ReplayFast.packedGroup 0 0x4ee800100060e444f3400393c600144ed8d43000e279c005820f0422))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408800000a00000800000a000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408800000a00000800000a000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408800000a00000800000a000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 157, 159, 183, 205, 207, 231, 235, 242] 0x408800000a00000800000a000000000000000084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
