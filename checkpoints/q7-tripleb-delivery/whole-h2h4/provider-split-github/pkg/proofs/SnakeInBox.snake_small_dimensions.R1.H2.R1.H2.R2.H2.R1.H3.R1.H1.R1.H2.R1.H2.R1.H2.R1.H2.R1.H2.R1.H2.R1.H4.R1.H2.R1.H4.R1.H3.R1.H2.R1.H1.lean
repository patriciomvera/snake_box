import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21c434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea39462865)) (.fork (leaf 0x19224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22e44c889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc2d7e23c)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239464869)) (.fork (leaf 0x1a228448889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xb1d5c2b6)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023846e8d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x106605262))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227448821) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c244)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2744680d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1a233c668cb)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc33837) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc9d8c240)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c43786d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x20238460881)) (.fork (leaf 0x1e62d459893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb9d6c236)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2ec5983b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xd8daa248)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc5588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc32855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1322240c809)) (.fork (leaf 0x17e2e45b897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc658523e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x16e2d4598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2644a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5d64234)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x1722d454839) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xd55a3246)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 10 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43282d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12223c46889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1d239c728e3)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e43b859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c678af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcdd94242)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61d439833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5b036)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d88a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdc5b124a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21d439865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12620c09803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc4581300)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1e22c457891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1181e9)) (.fork (leaf 0x13625c49883) (leaf 0x139842))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11a804)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123816)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 5 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1b235c6a8d3)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xcbd9031e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x87)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbcd722e2)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021f43a83d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1d239434865)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12589a)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a2444688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1ea3946a8c5)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc7d8830e)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde19c2782f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x1762d4598a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb7d68236)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x124818)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1b42682d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14224446889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1ee3cc738e3)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021e43a839) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x140850))) (.fork (.fork (leaf 0xd219422825) (leaf 0x122814)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61dc39833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x73066)) (.fork (leaf 0x1722d452895) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722644a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc0d7a2f2)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239452865)) (.fork (leaf 0x18624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622a453889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdd5b324a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae35469853)) (.fork (leaf 0x1d21a432849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822f45a89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x101147) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762744d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc357f2fc)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21bc2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1822c457891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x340580a012223846010) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xb2d5e2ba)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45b899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd259d338)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b235462895)) (.fork (leaf 0xe21b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e2444788b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de3ac678cb)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13a2544681d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcad8e240)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca12422843) (leaf 0x85)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbbd702de)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x102a03) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd219c32863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd9dac248)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec35863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c53867)) (.fork (leaf 0x19626c45883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ba354668c5)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb214424809) (leaf 0x19222424809)) (.fork (leaf 0x1722dc53897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422744d88d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc758723e)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16a2744a893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6d66234)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x1722d44c839) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xd5da4346)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43282d) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a473869)) (.fork (leaf 0x16224447889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3cc728e3)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43a869) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de33c5786f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xced96242)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61dc39863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x6b056)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbfd782ee)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d2394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1171a7) (leaf 0x143856))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xdcdb224a)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15623445883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822fc5d8af) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x18620c21803)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11f80e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1de1bc35867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c457831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822e45a839) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd45a1246)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ee3cc6b8d3)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x121892)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1cc29833) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5702e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbdd742e6)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5589b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdbdb024a)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744688b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de39c678c7)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21dc39867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc53837) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x120810)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e470881)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2744c895) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8d6a236)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x133836))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd7da8248)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x1a224446889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb0d5a2b2)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021e434839) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844e891) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722844c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11e80c)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da394628a5)) (.fork (leaf 0x13224444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822f45d89d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12681c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21e434865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ca31452865)) (.fork (leaf 0x15226444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea15429815) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc357f23c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c63897)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622bc54831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239454869)) (.fork (leaf 0x1a22c448889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xb255d2b8)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3985b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc54839) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1822844e821) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd1d9c336)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21b435865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac668cb)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac738af)) (.fork (leaf 0x17a2844e88d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xca58d240)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2744a815) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba56d236)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5589b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd95ab248)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15626c45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63cc5d8b3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d432855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x15222414809)) (.fork (leaf 0x17e2e45b837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422744d895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc6d8623e)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2d459893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2644a893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb6565234)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45a899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd5da4246)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 10 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14224447889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1da3ac728e3)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43b839) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda19431845) (leaf 0xce595242)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc31833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6a054)) (.fork (leaf 0x1722d4598a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722644b889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbf57723a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdc5b1360)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 8 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469893)) (.fork (leaf 0x1d61b43584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xc4d82302)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1be35c69897)) (.fork (leaf 0xde1ac3382f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622bc48831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1a626c49883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb4561234)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45a899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63d479873)) (.fork (leaf 0x15629c51883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x123896)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 5 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x121812)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5602c)) (.fork (leaf 0x1e62dc59893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbd5732e4)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021f43685d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdb5af24a)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2444688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be35c678c7)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102175) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2dc53897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ba2744d895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc8589310)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023fc60881)) (.fork (leaf 0x1762d459893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16a2744c895) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb8569236)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x124898)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c69897)) (.fork (leaf 0xe21bc35867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c64869)) (.fork (leaf 0x16224446889) (leaf 0x138840))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1f63cc758e3)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a839) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422744c821) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea19422825) (leaf 0x122894)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39863) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xc157b2f4)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3b472865)) (.fork (leaf 0x18628c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822f45d8b5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a453889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xdd5b3364)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62744d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc3d802fe)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c457831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1161e9)) (.fork (leaf 0x13625449883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xb355f2bc)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc4c839) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd2d9e33a)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3284d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63ac6d8cb)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc33837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcb58f240)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbc5712e0)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021f43d875) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1cc32863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12581a)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce31c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1da394668c5)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ea1d432855) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x17a2844e89b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc758730c)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2d459833) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba16c2684b)) (.fork (leaf 0x1f22e45a839) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd65a5348)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3646b8d3)) (.fork (leaf 0xda1942682d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a224447889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac738e3)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e43a859) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc5a899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023c4778ed)) (.fork (leaf 0x1822844e899) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xcf597242)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61dc39853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x72064)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239462865)) (.fork (leaf 0x14624c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15229c52889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xdcdb2362)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12222408809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11f88e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1bc3584f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13a2644a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb5563234)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd4da2246)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c72869)) (.fork (leaf 0x11518f) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc6d8d3)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43b875) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcd593242)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5a034)) (.fork (leaf 0x1e62ec59893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13225c4a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3a472865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f44087d)) (.fork (leaf 0x1762cc5583b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdbdb035e)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c6b8c7)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe619431843) (leaf 0x120890)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x108a0f) (leaf 0x12c828))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c470881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125643484))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb956b236)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xd85a9248)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21bc3582f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c4578a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a472869)) (.fork (leaf 0x16228448889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb155b2b4)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x116a2b)) (.fork (leaf 0x1021e42c839) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822e45b899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844e891) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd159b244)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63746d85b)) (.fork (leaf 0x1e61ec39833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22844c889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11e88c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da39452865)) (.fork (leaf 0x15224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xdedb624c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8720ccc19914d9142e53787d90fb61a0434489fb13ee2a1436585098d92140a283c7cd163a1f42282c8df11c20b52281c7dd0fae0b7a280c8b1116e2a1227dc86509f513fe17b82f9059113f626f882f09f721a416f44f994e2129c27bc08103cd13d62f388e10b9913ce06f80e105ad13c63ff880305a913ae53881f1157607b2274c08114e1139e0908081095a079a26fca731056096c41744cd897e130617782eb059112fe15383b685e70bd417982c885b30b4c16c82d6897b0b8c037807305ae012c02c80da89773bf4786437b86f6355225cc37b1aa512de1bd8d50896b0dec6a744b386f6353218cc31918d512c618c8c68895f0c6463344a986323192251c31918c504960928c5c893b049462d4485824a316223bc12518ad11ce0928c5486770cec620446f867630fa236c33b1879118e19d8c3a88c30cec61c445f801630c222ec38b17c510be1c58be0883b0e2c5ef441787162f721efc13517810e161c28bb087b70e145d74387870e2e8a1c6c38717410da65c9838d06d22e121e9c38d17010a0e533828287a329e450d83cb8eaa24621dcc80114e90ede1af834c87131cec495876c86f735240008d4a832b0654536402f81a200bc06b437591c6239416a4371948a25d21aecbb917760cf62b18a6e867730d417e8c36824b31446298121824217bc538812514f10486536812114e1053e6368c6f029e29aa18ccc5f0612318209bcc2318422acc5fe400b8016304460f400b876e04dc1c58be506e62f5c1c48bc7070a2edc19e833b06ba0dc41ba831900163c2c7848b468017002c5aa431986322d8a1bac37516d90dc61b88b7a86bb0d745c5433b86762e6a19ec37b175104de1c58373026a0e141c38bf917f62f9c5f48be317a62f545e48bc317622e8c1dc8369067a2e0c5c28b7f16e604dc5b843b9972603345c643b787160dcc09a8c0d181e2ff41d78bf517c62f545e08bb915422eea1d7cbfd17ce2aac5f4438d871a2dbc1708b70871b0cf45b9438b97b20c045ed4373826a0e245e2413587160e341b98369067a2e545cb8b8f17062e145bf8b73026a2dc21c6c38717490e2e1c28bb287130e241c3837b174d0e261c28bb4870f2e740018b9e870b2eac1718bac86f70cec1b98b9886770d7419d8b8886bb0dc41ae8b7886e30dd41b88b6a86eb0dd41bd8f091e0e2d121bdc00b16a50dd618c8b6086e70cec1b48b8686770d7419d8b7686bb0dc41ae8b6886e30dc41b98f071e0a2d0a1b9c00b16a10dc618c8b5e86d30cec19e8b7486770d7419d8b6686bb0d741b48f051e062d021b4c00b169d0d7618c8b5c867b0cec5b2833d06ba3c0477f8b3c86bb002c5a5433d86322d6219dc33b067a3c0c7808b3e867b002c5a6433b96b60c665338b568017298c5a4400980122bc4005431580122bbc005431380122bb4005430f80122bac005430d80122b8c005400780122b3c0054005800a2a540034309800a2a4c0034301800a2a440034003800a2a3c003400180022a3400142fd80022a2c00142e380022a2400142e180022a1c00142df94d2299454042d794ce298c53f42d594ca29a453e42c994c6299c53d42c78016298400442c58016297c00442c38016297400442c180162964004429994aa002a14bca5100150a56516800a852726f400542919376002a147c9b900150a364db800a8517230400542898ed6001a143c769000d09fe3b3800684bb1d94003425b8ec6001a12cc72d0005095e395800284ab1ca400142538e42002a128c71f0015091e38d800a8477182400342378c0e001a118c605000d08be30180068453180400342098bfe001a103c5fd000d07f62fd800683e717e400341e58bee001a0f1c5cb000507862e3800283bf160400341db8afe001a0ebc57d000d074e2bd8006839f15e400341cd8aee001a0e5c575000d06f62b88006837315bc00341b78a96000a0d9c549000506c62a38002835f150400341938a7e001a0c8c53d000d062e29c8006830f14dc00341778a66001a0bac531000d05c628a800282cf144c00141498a22000a09cc50f000504de2858002826b14240014133800e141c0024131800e1414002412f800e140c002412d800e1404002412b800e13fc0024129800e13f40024127800613ec0004123800613e40004111800613dc000410f800613d40004109800613cc0004105800613c4000410189d2002207fc4bf001103f625e800881f712e400440f9896a002207ac4b3001103b6231800881d70e2400440e785320012064c2970009030e14a800481830a4c00240bf8522001205dc28d0009026e144800481330a1c002409784ba000204ac2590001024e1298008812304e4002408f826e0012046c1350009022e0998004811304c40024087825e0012042c09b000901e604c800480e3025c002406d812a0012035c093000901a6048800480cf023c0024063811a0012030c08b0009017e044800480bb01a4000405b80c6001202cc0610009015e02f800480ab0174002405380b60012025c059000900f602b8004805f0154002402780a60012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x5fc53545cd85fa17320f5c1eb14e107b60f68a7083d307a453841ef83de29c23a6c90b14ed1d164868a768e87243c53b472d862a294a395c85514e91ca60048a568cef1a045374671920a29da277c2e30a9911b600484ee883b19c433b89e8807300e4535438788da10746158137185a304460a8c01070e2f9c05b8be8883b304420e4609847e089215bce0b0c1238320bcc17914d50ac615882b705911c9e05980af05911c9637f85610b5d0db61b68893069d14e653681130346067a29ac53514ed0e6e1cd82c889a3002426884ee8097016c02585388e47268c390c97d164625d235ec6bd1721107620e8c188aeb15d4768471f8aea3b3a1aec35d17791aa63548bcc85570a9c15589ab12e91c76539873f115220aa38dca7306da1cfc41947179d5a269475742db9b720b6c6dd47139c1621ac706471189820d8c1a9470f8c9606ec16f870b800a0b5a380cd2f049234b2377cd0319ce337a373cdb90fbe36ea36fc95d12be27a2226c9b3089a29e236dc11f07d51b26139831e8d8f09cc539442f94ee1b0429e842e8d8b02d426c8224833b067453646c393f627dc54246c194ee28045028a7304e60efa35fc35115ae0d2a2c9c9ab0a5625d228bc86710c62a1222fca7704de0fcc1e1442f93da200453943e788a6050c210421b8456086a1efc18b035e1eba1d7c33110d629ca1c5c6190c360b521b9c3e714f10cee17085168633185430782d4826b1dcc4c487b8824b29bc3448b010d09031e53789ff0ba61a02005c6bf0d820c640928385189e0cec21783df001604d41b9838b186230cc1d780c717d2308c2c98bba818f2f045ea845f17ce30840638bc888bf2f8c5e88be117ee30246088c1a87bf0f7c5f8845f026e3012217c45f026e10bc6048c1d001630ca360c14f18f11afe63e8c8a88df053c63b438588de1afc20e8c1d070a10bc60546bf985e10746088c18883b0e146038c05075e0e1e1b48bec870b0da41ef8bf286d3107435f86c1070a0e1c35e83688d830d745df46bf8d522f3a35ecb8d00a22e3a35dcd3b000e34f235ccd75000a35da35bcd830eee361235ace3f07063902359cea3131a3a922bac5751d9a198c76545758aea29da358ceed062a3bba22ecef500123bda217c3df17ee1174354837317a50f7e21786b106ba0f7a358c6a917a11abe53a8d670eae35a20f3c1e714e11ab653b838f01151aae53681a700820662354cbc901062f2a353cc2118461a962e085bb05bd1a8e6d98dc71b9236e46dd8dad15ba3692350c8a5113e2a1234fc001054a09a412f469d92fa2c944bb469b8d0e29ba34cce8708023a2234bc7e705bd1a56090808303cd1a4e3b9898912f51a463c3878d06991a3e5378a010d050fe674383f91d111a3634586cb0a8519fe4148a728c6f19fc53741f394da18cc0f986368d171b3c369850285cf0ba417382d68cfb33cc67a86d714dd19ae4f38b2b13dd07c60f88a708cd325dc584897e8ccf286c46c89e68ccb234446982d48cc7283c5374657816a0dfc1a74655816a13741a74653823a079a295c7850f160b52028c52b00a229b2328ca7708520e641df442b87e60fd416b4425814a029c16440ff884a10ac54140fd800a03fc07e829a8c9f29cc4178b191061193610d8225159a1be2324c82b14e5191e2488397090d19164838a76851329d442f828910a91906743892f1d1118fe085853c8c6718cc536463594ee0fd408583c28c5f29dc1fa810b07891436121813f0a1918ae1f68ab907cd171667981fb19e9170e2e185c51509188e2ab85aa8a63207c298460b943629e428a8a70805700ac53545759d963b342ba8a0314e5182643c887305bd181e55b819a8c0b151c4f3460390b229d2300c8dd11b60b522ffcca7197917f64198a728a771d544d8853684b714ec12d85a88bf7075c0e785a88bf3100c54145f794da067c55c81988be3247458e89208bdf3adc1878eb88bdb2b1c10d45eb847e036a144c1cb051117a67438e89127624f416f458394ea1d5450d85828bcb092c06d45e385be1ce441945df954603522edc9eb162627c22e8c34f15be0d2a2e5cddd1be11726725830d1c99171e4d589808b4f3b5c2d345bd848603522dcc81310360d2a2b7c56f1dc1169e2b78ede8aff15fc53945a3942e284c54245a1923e29e213ac2750e8629da2cbca7912362ce448f453b83a614ec16f4595915e226c1a645838a8e215229dc53b04fe1eba2c0c6590b9915fe1918ad3064914ee0e9853a8afb26ac4bc457b92f62cec4bc4577861e15da2bcce8707ee3a222bbc42307de10ec23245759d96125c76645738fa62bd43e845718f622c843d7456f9db60c4c76e456d8cde19b416a45479032151a2b5ca3d14ad15a653c88d91232286c53a4565836e0b522b1ca7911b20f422a5c3f70a7915260e182188a8f205c16a419f833e29b22a2c1d704520b7a2a1c7d90fb62a1212dc1db0a060b7c12d87ae8a83285450c8a848a7f1d3c3e4453d87862b4c1e2453b84b60b7a144c28905bd07d667981f519e914e608f844b034114de3e58b210f9114d639f89fd120d13f627e8a728a6729e428283d08a63207416a452f935614b63b989788107020c53842a38486088a14ec2a3053a0b22045ca77077e0f1c04583f305ad1456536811f08960652289c11f07c5144632f850f940227a2286c2231592) (ReplayFast.packedGroup 6 0x29ac0bd8ab5030122e622684490f9122a628e833a914b184430682d48be317c453c489f872a0e4c16448998c2626ac4ba489585be140c3a587d2911b29dc3a187450e76175416f48899192232c16a48858e6a1efa0efca730abe1a140ef87649107125c24889ec8cc702ac331487f925624b416f439d873a0e3c1d18a7713fe27a2303ca6d0c0e06621cdc49713d10e661cc839a84cf099c3b340a9805a02a40a0875e90fb042c0bf487b8392071c164487584d61d9a08cc1190ec50eae1d683ab059121c60d181a705ad21b624884868d9329cc24b89ff14ee29cc260835f0d91198e11e822b027e0892315c62b14f1125e331849714ed219e5358035034e05f2430c9fd119e27a242fc2b905760b22413c8d511ae0b523fac8d50fe71d3c3df47f19cce39e225ace5b1c6e12d23f3ce111c451f8e6f28e008e5f37946fd47199b7e37521edc3db1b511c3e6ca8da88d7736546d746b78d761ada380ccf91a191af667c8d128d73333467146b3999a33a214ec29d197902960528c988d63320464c46af814a324a2facc81192512ce23b87011b8111de1ed86b91b550f6e2fa83db08ee12cc6af45f58d5e365a1edc4a307b61fd469244a388e61fcc687447388e61fc467d447388e61f9c672447388e61f8c6674473853a1af465f446180021d443e987990e5d0a760a784a31951053e052847319290296230814f190500a6007800d05c2012414e802880df0b8c0528075038201ba2f7c643036a1c3a2c0c60d11960bf42f385d30b01139638c85f48937139424d436986d2209a1c6c369182a0e343598c2888c30da423086b1182d15d62f78574900f17bc40347f98ff2201a42ece831d29216e7428e9290b33a0c74948579cc239ca42ace611ce1213e71784b8909b382470f484b9c0e387a424ce091c39211e7038e1c908737746f9483b9b6a372a41ccdb71b9520de6db8dcc906712bc6d0437b9a320dea418cd1b06f520be6778d04905b33c4683482b998a3362005c00b196920a60058cb2904f30542304369904e0da45f7482797d6300a22ecee508b912c6771845c893b3b94774446f9dc63ba21c2c38519390f4e1c28c9a80170e140058c9e870f0f4c6424385904e11bc258849d070e0e14626482787a63222410c3d3190d1176773845c8adf3b642b745759d9215d2403cec70ae91c7e762871e8ff73b0c38f45ef9d4217ba3fcce9f0bdd1aa674e86a88d6b3a6c35445d79d32175a25cce3d097112de71d84b68b9338e42e486b51c8917262e48e508e03369c35cc6af1b2512be6b284ae8953358c25444859ac2121235bcd5d08ed1abe25986b70d72356c3578d6a8d731ae46bc46b78d6e361a1bdcd2b06f5118e6948462882f349c20b46bb9a460f6a259c7f509661aec69087011a611aee35d8d3e8feb342c3f9ccf70fe333843f3cccb0fc732ec35ecca509473244239c14f18fd1186613838c829f1acc0a784a308e6311c6128460829f053c63846b398261ac65f58bfe86bb2dfc1ae44bb96fa0d7222ec4bb08ba1ac4779445d88ba3bea25dc4bb0d661ac477846b388ba3be22f7c5ef1d6a1acc75545ef8bde3afa354c6a91d661acc75446a98bde3af22ebc5d71d621acc75345d78bde3aea25cc4b90d6a392225cc5c91ca912de25b86b51c8d12de2e48e52896b12d435a8e42896b172472744af895e12d43578d72896b1ae46c044af8d6e363a254c4a9095e1abc6b844af8d7235fa254c6b71b19121624284a90d5e35ba254c6b91af9121635b8d8a88ef11dc24286af1ad9121635c8d7a88ef1adc6c4437b86f611dc3808d3888ef1aec6a344638972118c3808d3688c71aec6a24417896e105c3808d34882f1aec6a143db896a0f6c3808d3287b71aec6a043d387a612bc1c38c4b09090f4e0a78c74871b0e34254847708c631221c6c14f18e50d7620b86a906ba0f6c1c683d30d790ea62eb8a6e873b0ea453c839d119a29da3f0c8d70ba6197c2e6471b917a29d2081c2fd02aa046408146c780021e0c3a8872e8aa70d8c38d454d85c6154c2a643c793fe29dc5028a010d8e0f1a1c1c38310fa0d423e3c2fd072a041c081409d85c60274040806e8d8327fc360465394e2286c510865314f11f1605a81bf047e13740b082248c7f29dc1fa863e84bf0004134839304bd15ae45a88bd01460d4a004c0090ad5188e2c286228f87286c53c8a210a2629c21c4c005071113d617e84f48d13015c01e80da8d0f29bc3448afb0d0d04ee18483f5022a068c085813a8bbf177c06c453d8a7a29da31ec63d14d90f8e1f18a788d0b1a1453746838d0629ba3e0c68914dd18e631c8a6c8c7718ec536431f863e29ca3dfc0010e5d0c3e18789c08f7b242453b47bb924629e23d7c91d14f11ea61898a308f1b246453c44ed924229e218ac31509d91db64188a728ed7217c53a4769905a29ca2f9c12114d217ca3b3c00104bd1d964178a72861b0c3446143bf877e29da3b1c2fd02050c7618e8a7286430c845394323864629ca193c32714e50c961928a728ec30b8c037475f85c200a20cdc19b14d90a6e002829a8ebb0f1c53b43bd877a29da1e1c3c314ed0f061e08a76878b0f1453b475b87ca29e21f6c3ed14f10fae1f58a7887d30fa453c4759861204ea232c30f08c9065e0cb8a6c83030604535417b82f629aa032c00300c905f60be8a6a82ff))) (q (q (ReplayFast.packedGroup 6 0x184068410d821a0ea453b425989aa12fa0b8c17104b21592513ca1b0a8e27ca21ec6e71b85108e2538a7f13dd09fe1b182f1120907163dc819104fe0b7a0ddc1c514e106d6211843c82f7328465181b503760b5a044c179011205ea071c0e301ca2a0a512ce7710b21fe42b784bb1cfe3a3c35a87fb0b4e2924512496189822442484c4d910c122164138884915b228c4568a84920f29cc5008a048e2f09d451787be8bfb29cc2fe8768870f1c5c6478a6d14d631f40d58387192e32aa25dc4bb12c1213e25d89069043289c42744b59212289c25a45d78976175a2e4ca270b911ade38b8820890b0fc435b447387e212121aec71706ba11cc68944a987e212a2419c3f110650f4e38b83d295231c5c1c340a586ba1c5c05243858e2e0e1223bc71707e20d7423b43db86ba1c5c1f883da89670d7438b83f109663752357c35d0e2e1aba251c71706ba128a547c35d0e2e11cc686429d8e2e0d7414e414f8e2e0d740a741378e2e0d7409b482b801620aa3fcc4bb0ff115d625d8574900f12ec40346a989761aa235ac4bb0d69215e484885690ab242442a44b7944e12da25cca271c6212e2546c9091cb92a2e4848e5e951316142c482d48e8322b439642758e8209d4539424d8956111c1c0824d099e11b2543c5850b120dd2540c11d0ec5055e0a98157059129fe4ad8a7494fb29e453dc11f03dd08861108ab10445058e53982d5101e1ccc324416182c2058c1644a698cba29c411e8a4115620882533c6ef198e3342368c6d50da20b7a532c7511329298e3b48b150ec9203e406880f05a92986225811b0329297e05180d694bb065c561819e94b70a9415482c894b3291c44c4a5794e60d8c2bf4a5589ba12fa529c8c710fe1d1210fc23f0142087a528c8b51115293e536823d1487047c0ce4a418cba29c40e2823d044528fe16d8a3b9b5a28e66c88d98946b15bc3fd85a7144928c61c58974945f1dbc3ba82d4945b138c26c866a945724bc1ff8a78944726244bf48298e3622d42e8400b8e2e20a45158c8d12be288c0054a2b87a6002a4afc1ab18f5242672b88e71cb11c5e6218717188631140868a6a8e2f29dc1d48c4489771c5c53c8eaf1212277a1aec35d0a4212ea1f8c3f112be29ca513ce35115e38ca512ceeb08b9288e1c383849197232c5394a218142052c5094a1f829a2796224842093b327944ec878c943b02ac48849438296283a01fc03f00561d7a4a0c94312820b7a22dc45b089625e243ec1a310f91436050850c851f0a3c53b474788b6112c4bf47318e621d1c3df4a1786c60d5a509c049141d284652288cf13e50a063b389cb050226ac3e44a0f805a1d7a504ca7705be223439d82870f71281e57b85ac940b29cc3a085610c9117f657c85fc940729dc537812b025e1754446823b0d352786225842093bf26ac53649db8eaa24924eac7050e0e150a4e9c26b139518ee536804d14da116408f81570329176616a83190bb218ea4e8c709043a04fc53542298cee08a434249cb84fa1d9a4e2c98914ed270e018875e89131224243490f8a06243c16f49c189422a0a48ec4a7090d01be040806e92330fbc1f5476b847a2472004ca190011072e39589190ed6072c16f49bf9d1e3a442bc8e751cf526f615482a512f9125673d8e8a886710cc1c6c49506290da66f48dff1c2904de1b48137071926ee6cc8dac93733a1c4a18e88835732840d58ca2926329ac16b887100660602477c7dd11dd18ee1ba8930846f29b42f084ed046e18ea4dbc95b094e25424d9ca7906e62b541f549af9cd239ea4d4c46f09612696650864b1945267e471899493371e643244009934e00224cac7330f7d264622d8a6c931f0ad415782c892fb06fc0e082c892df08e410e47cd8f9a2c6c3e74969845604fc10e49679bc237a24b2cca10c86328a4b0ca791cee15e442c8e7f1d1e241a4afcd5704ea35624adca1b095a29e24abc26b05910fc66ab87411ab10c3e4c2830e87df0fc41f7495599e61b4467a453594ee233c4c485d50a6925464f68b3b13d5253e2008a82826b1cfc09a49478b9a0b5249bc22f0d350916122845708d924c616a85cf0b99249e12180d09247380c70c49219c3238aa48fc243123b056410c491b809a02a248cca750e921dac13f87d28a9308fc2a440ed81da2a0a48bc50305be1d243e9491186c60d32487c73b0f6924363aa89a10fa5242e1d782d692133ab422d8eae920f1fe435a856f0ff611bc2d384b087df0fbc541450d8456143246dc8db14f124161a88ad9069923de6688ce691df23bc58d852713561f3a478c7b3162a1ed2477c52713561f32475c55909dd23a628182df0e7604d246dc3ef08860faa46bca7509f60b7c3a4876a91ab155427748d384322afc10f451b8a360cea466c73f03231ec40c887b88bc729cc27e84fb0abe178a465c4fb05be1ce43b643e788520f9a464ca730e7e2834324443d887a1082461c617043629aa3f6c0b5047e034224bca11092e29ca0e7c677039e1a6a3f4c7ed0fd22a1238eca7710fe223236bca73141a1c7234bc6970da21b5446146978d9a1b5436b86d10d2e2a12461c7eb05bd113622684530f9123064ca898312fd19c616a88a50675198e0e481c710bd0a3e2ea89430ce10a2e145828f15090a4e0e18662851f0a3c1498978917f265445ec98512fd0e6e248839a8303) (ReplayFast.packedGroup 6 0xd2a5dac46515052ece44d88af06a91dae05a876a959f2b3c5d8cbe7016e2fa25d7ccd319ce2e32408c9b51b6119fe53988a70ac219fa3bcc8110ef12eb61b180a306a12eae3bd878105a92ea653b89890e852b3e60881368c9f29cc2fe8acf0c9d1e561aa8ab106a51e4e3c987950b552c7e30c85cc89db168458f84ec86cb0d6c1b24ba78a522e8a5d2ca7705ae09c40454ba38b1622a25d0c10d0f812e7e20b8cfd1a21023604682d697332e644f34b9d94ee042c1fa83bc972f041c1df406d863e01b4193485794e615845cd411d823a1f1a20bc857082d121642b848488c7215c231483190ae20c21bdc85706f511de42b847687b7215c1ed44b390ae12ca524ca7714d62e5c164810714912e6e5398a010c912e6658789f0972f29dc1648107172b29dc44f842b0a792e4e46c89a112fd2e4611e8218971f02cc023875e95e3123c18a4a2b93562bc2493ca01100227aa287c8090a1d209602789269047292c40989e683a71bfc37c41c583a6209441181c487fb0ff451582d68da31b4453747ef9b721fbc6dd4b8d99fe331c35c4b8b9d163a343208e650fe12e267438e89127a24ea5c3c10d077d232e096813111952b665398ad909f92e1638486768e7b29cc432873c83db01c40f64b83932226842894b8180fe2a6a2a6c5670a992dfe4c2899713012df632f866105a91bee37d870d0df128465088a7696f708fc4694b799036279a5bbc497092227ba5baca6d047a056428a4b738b7e147c2d448579a3e1c2468e438590ae0e145628c96870b0e146574ac59942328c6478ac5191924ee743893b1d1126464c889a114f12dc653789ff0ced2dbe2c488a896db29bc32e8a010ac2043437f867696d71354176891096d3137405585d096cf09c41de4467892e119c4f7499d84f21d9a3f5c75704fa1f22289ca79094e144a3e5c99d0fd61f2a3dec77d118a268c4c48980813f054404f474594ee1ef458b874496cb29b40a1819496c706a40d28a828aaf155c2774b618e3602d41a54b5f9bda2d767478e031cfe386459e8ae096b731f43588a6b195632b40d58c8d0be92d66055822b0bdb17b410e4b4586fe263c2e84b2194da0c6431947578eae29d258ac75514e9206e40d8a748e7b1cf42fe436586ca2a0a416c82d19d6337a545ca7713fe191242ac8931012222a25cca6f13fe073a0e6c5ad039a16aa257c4b9095d11ce25c8854882f105c23943d387a632ba42bc385196112be545885689532a2c73743f189520fc42578da294fb12a46cf49b58952367225bce2d096d12b62568a70932326d44c847098e1229ba532c12b16411f9e09187e691d704444754a63824e238c38b48858246221211bc23714f1077e0ef8a6e8d93280436449d3855e0bac4e94a13914e2d121e5c3cb14f12426271890892b729c450d895b14f921f643e8a6a813f027c5094a618ede29920aac15514c129761c989d293a31bfc4e8499f8ef6267a461c61311850a4e26c82928feb205c3fa46db94f2129c36d4499892e12621fdc04716290fe67438e8907f20fea49dc4071275250e5318a728867297453640a7814e250a004c8bb00110f961b78432819329e404d80c907c91ac635b86b096af01fc06b4a0b941629c25aac23f14e12d4e3c8878f05a92d4650d89f0969f1cfc4c487b0969b1c6c45a80b506a12d2e50089ec874f0e941d382c8969319744f44b47815a1d825a2c56116812d0e28f87b696831cfc5068834967f286c53c4b3d9c5612da59ac8e50a212c865908a76966301343af4b2f919e27f44f84b2b913e274c1644b2581560312590c87f0baa1ef2516c8d91459282e11f84ea8c7b282c3964193832605dc31e4b1d838624721cfc39f07420b2228cc51906752c6e1bf8356963302e43b04a99815a02c416440d981ae2a6406c48219042215258ac09f0282283a589c64114f12c460a7829d0bfe06ac6464337866e29d43898a729537035c54d80da951b38542e4ca8d1c4e17222dec04f0b790cde70583371c192c3661180e9184124867018921096d2b762bc85e914f11f9e33287370f7d12d66dc8add1b7511163f384b483332a0c22281a903312c1e30c88dd12e92c1644b888a96071dcc4c6897e892f125c5374afd94f20fd408b89b295f308fc06b43cb93420f2a57bc14702960b2257ac9a315e30c644ba48eb89e223aa577c0c305ad2bb66738cfc95d70dd43c787be95d317140fa8a8287c70f8c05d83ea95cf204440a82d494a729dc4ff8a528d3302c43af4425859210943af43fb87f62a0a2fcce871d121a642fc4abf99e61b4467a4a958a0a2a52086c10d14d524ee1fb840514f20b5c49d8abe95c738647478e2b1cfe12dc570ca8b1cd92b662ae82de95af29e422583e2925f29e422583ea87fb0ff44978a7895ab16442c782d4953f29cc1388a9e954b034455280d295a7020c3954ad1916a1caa567c5570e6e0b5254fca73064e2a7c19047af94f21eec58287ae8087010c2ef4acd8dfe15842d54acb8cba28044f94aa9955229b2561c65d14dd2b065008676957f000c16f4ab983fa18e255bc7530f7d2ace0208a5c955b27fc4f94aa3810623520f5ca7103de2a8c0f5419b94da066c54c819c955726c41e847798ef21efa554c041154f092c0ca4aa1918e2a5650d89f29527231c5134a4980ae014c0be456594d604340be43a981aa)) (q (ReplayFast.packedGroup 6 0x128e2518484984f101420382d6984b23143494c1f8a3e1eca60ec8c5183a26845858a22983b268434949419d0e25047444c1b8b9e177458f46d7838e0462345c68b0a11154e449877d111507161b38989141a1b5c2a98559175607125ffca770e7e262450686448e3323645238a1b15951c3e387871897ef1ccc55b4be790d2250a5edca450a1d2d265008b4897af33cc1ef8cf496ab06ec5aa821883bf077c16f444994fa11225dfc1210a65279603f82d68fd336e43f48dba807700ec535496d950a1c3425943c38eba0f0c24b8bfe923f02d448f45af8d9a2a122a4c0b50a91104e4238820862f16342a440ed831616ba01dc3b914ea00ec05a8a77119e27f4538896d081e104c2f68709177e152411f821913ca29bc2b08b71062e29b44b589eb021a08a4113822d01d90d6e1bc835b069d2efe5df8a7092db29d45eb8a47007629dc4fe88cf132225b455c4bd78cba29ba5d8c8af112e0d325d3c58d17b51fce294833a8e6f1cdc3f94b618d5228d2464c56111911ec6453873f0f611126224882110b12cfe1ef82d6957326243b9898094ff31f451245a18ffa1682224cda51b361a8c6d68c13087a37b42244a13860221c2325c73f0c91190e321864b05bd08c61188ab88ff71cdc3fa464d94fe129c4f845198a4a0e2c28c82d48893380c60c8e191bd21932204ccf319f900ee01d856114dd00ee22480b5081e104c01d87090bda29c201dc44900762e2c05a8b3f13ca06ec20783b912d62544209886514de08a433b810d062e29b45b0822d14ea03b620684090822103c47780ec862f0ee40dd8ba712a103b645383b91436178c27d8a791426111c1df80ed060a0c5c3fd4ba7881a10242088413081e278453c8a1b14e927961dc89e492d725ac4b889e89717280453749e58826103c20684110812279453c81bb12a2286c53a4b618bda29c259fc0b50892103c469823f14e11c1638387051509058e32f866102c5122624f848880772cfc0e18a70805700ac01d4b3f8892103c05a88d3047e29c21edc3db0e312c463be8615174d289e0bb85a89353162c28e85aa92df22d45b047e58fca0b7a432c22712dd1fee1bc83568d0f29e473a8e7b171519366ff8b3d1c2a2b842e48e7f1cd23a3c73d88071d1615bc35489a90a8b1fec2d34449881a10242088413081e2db452385450b12161457f8a870772193445384490cba29ba224ca75144e2a545368a7908921dcc60688ef077e29bc1cd856109f9193624b89fd077d15165b68a6f0a8a2c4453a45458a8a200453a45458dfe1974204840d0ac21a1c5008677114e193411585450e7220d44328a748c9b1bfc32e8561140208a459f8a750dfe197452388a71402103420484110826103c5138a6d14e202d432681c310c227a433383bf12d629e422488ef0bc60c5c182834c967f280432e896d14e92c4652388090efa226c5284a2797f22784588496d948e103420484110826103c4b686130c3618645368a2717ed2c4659f89f2944b2f5c5d88b10909f2f9c51244bb97ce12ea402cbe7109d1c66402871886bb2ec45eb835c9087201442145cb900a172a052cbb101490f6e5d88bd707b51abe5d886ae89472ec45eb84a2951f2ec45eb8a8e853b2ec45eb829c829f2ec40a74137976204da2ffcbd70bfd20ae5eb882a80172f5c0058cc519b515be5f3856e8b4f2f9c2d34c19900a376260bcbd7198530565eb8cc0982720146ed4c0f80fe07a2606c6131312291c46787730b8d302e1c589809193229c46445a18f0e1682604c5030f991a1e0928686980f0bf427f475f80a21f32346c7550f75142634685090a8500ee01d875e97b70dfc1a544fd845213f2557c4df17b50d561a68aaf06a9301626f854498070dfc05a834a8f97149c3e54029806200a25c3c07f01a51d8e08387628d0f1a143438497170d30060188b8e97ff043433b4bfb8e4e0d2a2d0c897149a163452844b3949a163437c423b83fa08ec2d040ed878603b41df80f9078511de5eb8805176211dc38c84b5096528d65f3880714692fe647388d917ef278453c494187fa0c044a04a8b8ba62a2a5facbd717621abc2ff895f05391c8e46c87228d7b1af420b4bef94d600dc5f74bf393fe2d225f8c05103292fbe535810717db10dc0bc4aef9312233c4bb409181220b5a02cc07900b22bba5f5c8cf14452fa64048b4a896b12d46d24be794ea2f9c53c8ed314523b525f3ced3095a3b52402cdcf17ce373c53a88051ba12f9e53982f11ba11bbe67686ee8ca70dfc11f87ed00920b244be865297cb10ac1d4837907020fba5f1cbdb17bd245609084ad122a26ca5f0ca4711b227ba5efc5af15e616ca591c0b706fe174249bc23b126d0f7e0fc8a70835f0f7c0d78b230f6d151633c87250b56062c2a24bdd8c2e05145364bdb8cee15143424119820e04625ecca730ffa225c3b24bd7996e06ec65c4a6799be33ac5334bd5821214a45dc4bd380ae0b5a5e8c4e309b227c25e7cae11cfd1e263c1878905a92f365268bcb8c261c8a5e4c70109090f9611683e4978f09cc1de476b89ba1daa5e2ccf303ee33d2520c0ab027e08ac5204aed83f2331c67a8cd115d92f0e11f80b511a52f0611f814d0456028426b8224977f053411f81bb09ba02d45618218977b0d4c56d835097770dfc05183528f7f0b5457387be977314ac3e64bb785f6) (ReplayFast.packedGroup 6 0x1ea4542476d8bc613ec3b64087810e023c0cd46278242189c0ca4ccb94e2092c6614cc9822a24ba662c11503412d4e5268b531115330e53884a71983047c0f34a7b94e2129c53d4cbf8a0a2ada5c0c0df170132f653c811507ea26ca5fdc37f17f5302e3b98989118a302a65dc8df14c12ce64f68b3913d11a0650685d30ac21bfc3404b5781be2d5a65cccfd08c5318e1c58c62827704ec16b4cb791ce25d2452c8a517cd32664da8c98996b1bd437b8974959b162456640ef81de0b5a62cc38b18b1072659e8a7d039238622d6c51f0b592ca600d8cb48cff2ca433f4cb5803200744984b859b8e210a246c773091925a605589688acb06042b28b84956b2ad42fa4cb39b4a1b9c3874c499756215a4bfc4c11891215e4bf857b0c2a0dd224ec8a710ad117624e845c99631bfc2594a99953229ba64ec503193932be3ee87cd02ea1eda614cc29184532b666f835c86cf00dc1b34be78a522dba2afc55f17cd32ae70a84b69953028c58d4ca7829a2d62652ca7d1b61327e70b84b683933264701409d8392027264ec5270f9d2a662b086ff0451251e28189170a4e1f32434c8a5128d1a3661185c3184115762ae8869106912c653c8a1b0d1911be23784b08b572a6430444098b561022566c8a70a3a2b32468c29f16351cde4688736993704dc2fa4c999b6232566e38bd4992737d43974c9185da31261af8354986f02043b04c1b86362c622ebce6b1cf63a4435a8575093a117461b85d71d163a342bc8e630fe1305e6c88c0498271d3c4cf4c0f9c0a3862602c6bb0dce311a5c6c3cd078513e60e484f895f70de454143df87be303c538476d95f61db227cca71049613e238fcb6d077d16ae66f8a710b561c7c5c64ad9825e04a456c4aeb98923282321cca10c86328a33aca730cea301228cc589020a146246ec10f02462baa418c8dd0cb2306a1f8c83107e10dee1bd83f0906720c4419456f86f620ca24ec56f093911be2b7846e9087304c4214c15982637ba5eacc131bd90f4e1e98c16870b0e1460b44639a2e118a5e0ccad18291b3e05086ce974f0c545354b55816e2e9a0b1cb0f02c517665be85d88c97192c53947ff8cba2d5239bc7ff0e6d0c5e05b8316964716345914ba383862f02534c10517a9232e09988ca94cb04bc53247e7821e1f9a475c10511d5298e0918a628e2f048c0938716910b043c44248c9837629a236bc38f028610a44f043a187421b5a119c4c304651dfe4648a72835f1dfc5d1418b831606ba4e9c39313a505560aa8a6c933f20344cf42838eae0a0a014c14b005131d601980e1034e0104032448598ea12125fbc60117ed31ae1768bac94bf070c63540e381c6297a021c0e100851b3e1158c6a8a471b3c49c87a88a37148c28d4b1f85da0d8c48246a58b52232c35247f791662a12186c7f7061913b653c85dd09da08bc58f4c8b84ee1d9a644c7cd121a014438d80d0990f321c600c2a91801071e0e381c914b52a3e5478484980305046004c3f987e3a1a615c8211c3230aa5c3c0e9170d321e17c8c8683df079c03181ee990f13fc1cf86d6990b33f435e4c8399be2eba640c5e70ac52d7e6fa8dfe900b33f441d8d170b96118c42389b5104236c442c8dc7100a304c5af441785da0eda1aec35d082d1b160e1823f0d89191653b89890e7e191263fc5870b160b5263dc14905a931e61b184c112091f862f387e08cfb1f7429387d48b5f33cc67a867d0b5d2fde5d58bf705a917fe2ff86b28caf0a7c32b4c77847e070c4694c75998e2a3a54bcb7d124d266e26c899a86d71ad41b5499b83862f0a0bfc79f133505f60bf8a9702f90e1e1c38c1496b72d6c60a4c7386ea2752638c42b136512ee57084ba98df239c1c889d498db21c42fb4c6b95ee18225f7ca6b0456051c5f74c698b1e2d4a1b3c367057d077e53784df02c608a40ef4c6794da323c0d5847695db0d7c1a94ab5982204da383ca3313161c1c3a0471f8bfe0014576817a8b4f308c0778c20891b233c511436b8aea175c2b7871f093a169c22e431594ee1d7455a83c0805302c40144233886a12341b58233062902a61d0839f131e02a208cc13d0231319601b843706ce296c15f4c29984203c46144c638c021c82630c55705a927565238b488a1329bc28489d50d09317e27184d9140227a23f7c7ef09091a5e679869719e92cfe6798cf503ef07dc59f4701890a2f1438046d7827a1b5a62ec24b01a10da61b485c88b57337c67e8b8d0b562afa62dc4050eb91c2e242870103f333cc67a8abf03f207dc3854c59949a1e1c5994c43895239fa4d2c22704491fbe61c87008fcb36e46dd87ef0fc916ae4d285fe81db03b42d54c1998fa29ac5368c8f0356310a5f6ca6b04562fb221ec43d1831315e6d68c4697db29ac01b8bec94430ad45104c5586120b5a629c37518a30c643904c4f9a2a118a1fece8707fa3a22626ccab18292cce4bc8b3312e9312e0a3811c989317bc6514c479b863062622ca010cc227a2621c5f50bfd31066f48dfe92f725ec585897e983b1dcc60e4c3f984e3a2261ec5ff19a530ee438819e987317fc35c4c378e3e169a61acdff13fb370c60c8de88c9727f432545a38b4627ca5d4c73f175130ce4fe89f29863344420b4c2f85ae0b6414d4c2d8bfe334c6734c2b967a21645708e7f1d1e1ad451a450f96fa143a614c0f31505)))) (q (q (ReplayFast.packedGroup 6 0x1c54004431385662eea147c39707cd055674b881b10260c7c5368a71165a206c74b87731a92055411e828f06262dd41958e9702b2137448f8047016a25f42f683a513c205bc535432b9d2e0ae415d897d0ed50c4e74b8a6d02aa29c418982b9057625f43b5431394de3a5c40d881309ba0d5474b881b100229cc5968a7911b20f2c4d084b1040e1dcc26e896f121a140c2ad8817103229c45368d490eaa05645f8844d0646114411e828f14d6355c189832b13ba28cc51e89c90a110cae55c8a770926353a191c1e318f50a3e74b8a6d02b213740ce819f0822112c028896f14f21d542264155965a351440988011032206c40b8a6f02aa29aa0c8c0510a29055632e838b148e29c45368d490ee6364474b81431a9617ec225823d02aa29c474b8a6d02861454028844b0716291c6a48a730322125c4678ab908ce27bc4d0846b08e207bc67e419194ee2ddc5b7837482ab05544678989157227fc4d089ef084613541d1891d0db6198c67e8d5500be1b5c1808323064222bc13a8191051e28220aaca711d2e29b40a1851500a2068c0d386e70ee636947108a7314ee10a41c78ba5060205544d087cd0a0620c45b782d482ab29cc53681a71d2e29dc21481a3071e2e947328a710896069464781ab07a60e2c66f84cf095612840aa8acf16b6335c5338d57065629cc53684ab0942355c26386d710be01cc3cf857f010a33ca3cfcde1191e29b40d583d3001620bc419883b0b9631f45488c97189a39dc19b8579094e37d47608847104221645678c19175e118c4da8db11b8e2f547018e19167a2b8473f8e8f16c2125473485c91c2a37fc6f48c471b5a366435e8cc70d710cae5b1832b0afe01cc42f80c0899f0e3c2258a7307d6355402f857f1aa6133c36b833908d917ee536838b1a9229cc53c88d913420f2c258875513423a5c53681430ee608f42fd83630f3d17ee37f82071d2e291c3b988d9134226043aa8a6d028619746ac80b7151207846ad87731d2e10442078595105224343d185030ab617ec3e04d5b96ca01443e685370a0622ec2ad850a9ab326843b98e9709ba073448687cd12de014420881949aaf0d841ac8b6280bf01ac02f81e89aab021403381e89aa70d841ac83ee9aa31c6c0518bbc9a9f29dc3aa89a114da069c74b81430ee624343e4850300a20c040ca8871184e10346a6c27106291e7e0558bbd0e361f2402881950822103c1a641cd8f46140c3cf81cc9a973a5c53681431a921dcc6a58e9714da050c2258a4e9a9729e43aa823d033a067c208840f00a225bc2264d499d2e048408f856312ba0f2a5b3cc2716ce0b5a485ce0d066e242a6a3c4dd143935164098e97054e2004539835f103613741aa4d438cba27fc4f748f382121a1c2f388f313b5350653b833d00ee2cc621583c2809b01340b68b309a7f043469d431f89ba0c7a69ec37f009e0ea20aac2fd02aa0b545448051115134ee53b838f07de14f2672c38f09ba0acc672431f8566300a03aca7306c601d418f4c1f82d214f2474c5030ee6307c4744d3984c626723dacaf30f6934de36b8a769a6b043429e4b6f8f020e2c5b74d33847e25f410c43c184d60f02698c19d007a065259bcb3712f1189e3138abd957a065a5ddc363177534be09081949a5b19744ff89ea9a5701d404e404d8592055c02681a08d3f239c467869f14ed34a65af8e1a9a4f26243344d2590ce0b5a43bc86f10ee2a12691c0ab163d34863898de099c729e467182d69a3f19b427a426184c22672137ca7705ae09bc0454d1d9a0a30c2664ca7905ae10ac6644ad395a6036a29fc8b50a7d346e70b85c8955b19745564d1984962e02560cac114dd345e13583be8d8f29b443882d7022a066a298c0510f910ac62c8858f0a0a0b5429886c6813f0ac404f4d158346044c0ce4d1394ee10a45cbcb9714ed344653b84290115343e15b844499b727fc4098aa090d31c3438a85168d0f179c434436b9cea39ac73d86871d220daa59bcb3712ed2cc60ab8b30938b29b409f8cda8ae309d413589c50ae1343605b834a9a170b24393804907512ea65d48a769a0f1ddc5774d05959e1adc64b8c4d190528d635a8a3499530d8c6544d038cb613ba67eca6d033a0f8c438482586fe02d4412455d914e15725a1c7dd16852a3e66f8a8e98bb020462e417d82fa29aa069c08301a533ee13888708c47229c3114cb39b2232ca51aca47146933e62b384ee82f705ec5354cf781060342678ca451026199a10dc1bb0cba086a411ca1b10451bee37d8a848c0f069c022860697e329b44b7823d17e21f2221aca79113e18aa1c6c435071933be1768b7899db1dcc4c684291725271e11f897d11a51ea636187a88be3271c4e785f099d30acc59147838f062b52672c429143d338e215827b07d92d2e2828b4a99c322bc1aa4bf789e22fda268c37d094a1342313c2490c4d27c64f489f10376256a274c4e903cd15b62b689e885a7172c42342d184f60b4c1684cdd84f61d6a66dcb63033933660a18c2b90e2068204fc09f05912e1e50085e28d4726d43514b398cba280459c40ef970e03ba5a5ca1b0cd503060ac84dd08410266060809889ef092c27b409981321d6a426c65d169506b60d68a828d4736643518db317aa20dc7018843109a30aa667c0c1013229e408f83e8999b092c28a449594f239dc2bc84948f53) (q (ReplayFast.packedGroup 6 0x20415c82bb06b20a0c65d80be839f047c11e844b07de27146068a76817f126424d828480d31bc436e80b7029a01a426b8a71047a070c112822d044e0c5c2c48585017e1ddc15d82a70566073c42f84ff010203ac18885850b121bd437b888911490c4653b8429072e122418589a1062212b425284a716c62a0c53a875519121f7c232860108021eea188ca6f0c8e29cc38c8a74861710fc2288a8281d70de45de80eb15f10bee1bc83591779073e2c2858914de0bf41d8810307422a240868a770e6a22244ff81cf14ca19dc28185990b361eda05fc06914e216142c486f50dee180405f83a1114a29da05fc06909ae29bc05f8b5504020a3c53b40bf8b12161430086f50dee02fc4528a7684030bec176877e817f01a426b80b714e2070c2c485850c02053418b8a75047a0894113822d14de1bc421483970dae2684210843f08a202fc27f82fb05da011c4e18a73114e00ec3b98275195e1db42768bf6817f0d2c2448afa80d3236453a84dd161229dc4118a7100d21f1405b814d047a08940e0885f0dae39d4663882b14de39947108ec10de21bdc50d8c330c0a16e43358b79018e0dfc1c0837914e6378452a834d1b4a37d46c883610eaa26843738b150f1a2a2456780510242179c35b8b65033e337c5ad8539070a10fc0d381a519ae299c6688ae9121617e4416883319ce2012034c0b709ba29c4537823d161229dc21488231c423b040d586f10dba1ba437b814d045608b411382010b12161453a8df51696286c4f48c330a8e29cc6f08b7916ee27ec4fb80c705fa33a452a8d910eaa19443bb885f017e1d5417e8a7714362ddc608823d1cca1ddc19c885f010231745a38af9005e014419e806906220c2c61f86ad1c1639d43948cc710562ff456786b7070a335441689b1133226b46478b5b0b86299c611883317ea320c63e8463195a1a8a394c78d0f921f3c0f088bb0a1502fe0408b47177a2d3419e807307020de4394899113621aac55782d704e20c9c05f80e7065e030c0b48bb48ca308f453b8429029a1b5c1a589a1162a1e343dd80510242179c29c819f034e05b40b48b8f0ca22d9c65d807f00e62d1a394c7290fa6142c08681e11a760f4265dc2c907321d8a584c8c70de21bdc4f7ca6f13fe27a453a48238de2163c2c88505104629d20c1c1a30216060a328ca7704d61942234c49708d227ba303cbdd13222c243034899949a22620a0ca6d0282092c0238538994f29e4253839115f9171e3c385c6993b29e44d084b0932b28bc4ca4c9391b226844ba4c81821e0414518c8d9134228c25f8c1bb17e131ee10382de87b30f640ca4c3394362d4458789e698330b3c16580d0981717246498e1697e3120c4f34be78a5214ea39bc7850e6d2f1e40088cf1865284653b82d708563532290c4970922284215ec521057a1eda007c011001e014439389c28e4b0bb4654457f94e6163444b86ff0ac215fc39240bf817e039c1de4baf8496013c0d04ba194ee10a431f4a438aaa2f7a3dcca6d0896290a3dac7b50f712dd6535810b034605f2514c5470ccd27860a189e0944b289453544ad895a29e45148a7496df014411f80d08d030e1463e8a908cf7196434041c5838a29ca33ac67b0ce92d9e5b38a768d0f0424343476d8eda29ca1aec29d06b92c561bf871b162a14da14ec29d1a092dae14e8d1c965b04ac64e4b2b824632fa28cc10f0a312b9645a8d5095b304145b74abb999a29b2303c60714d92abe68a8a6c8c230acc68345d78c222f9a2afc55f14e5127624e8a7286d7175c1b54a0982622b6238cc8010e3127a64f78b2d13d10bd617a8d2a8c1b183468f491b849233da46ec2b5123520364068cba8e0f27ec383481d903a23721c1c8af0705242e4858e0a93bb13541538c908c0b043c0938a1b0c09008e00e801902f5007e011801f02f5063e090818f0c7127263d28d90932729b409f8a4e903f207c46a46c1892e28043608a7315ca2f1a45ec993117912ee53b8e65097525be438817c914b268455c479f9342302a2d1c6c30b4517ee15782b512fa0abc4c78af7023916564678d268a9f153c67c457f81da2aba2b8ca77118e27fc38e44b7896e385470b84cf8e26378439744c786120ada238ca7f14d502360ce8d310119031e0638a6a874b23641ba88cf14f20b845958a7682ab0fdc69a40c7874a04240aa88171032200440d8b2d102629c418c82fd11ca0fb453785d90cbe3a5c1268773135629cc26e814d047e02d418f84711d2e204c5388155074a205c400881b1032042417e83ed14de197c18f80b5047e053426e85d9049a1dcc4d58a73148e27245e1821d10ca0704384822d10be25bc1aa894706b2156c0e780c7021a29dc2148d3a88e32ae44c08a77131a2ddc1c7863f098e1bfc2388081038208942758b19045a089c19e8073174a00bc38d8379128e34ec36a8ba088e329dc1c780b509ba217c4b78421128e0c045d2802b059209ac2388874898f29dc1c7863f063e02d40a684dd049a2f0c43281c110be25bc1aa89471aa60c0418a8ba504d600ac6994471879a1d72235c37f1a150fb64d58c8114f10e966a28155102e20645388813100229cc40d82d51d2e0c7c05a8e9709ba14a417087730a3a22941d289c687d329e41f68abb07d10e9615c896f0b2a14ec2b88a79074a0a02226c4dd194d0f4e42f8b6a8657) (ReplayFast.packedGroup 6 0x2a0a2dacceb1a010f663be8d2687af36943738c5683d315842da411587ae0f62089c113034607a2022c045034e0682031ca71023e34c453d8cc300c604520f3ca71023e330c0f384ad13cd12fe37f84be8ca30a1c3da4187830e1f4a2fcc71312cd17be5238aee8b7329bc32e869a84c7098c64545ab975616522cdca4b130e1c0c44e89f90e5916663c388988aef01444c886310329152e3a18b010e9913b66638cac89a327dc50a8950899b237c3a88716897f156c5ef44bd94da069c0c080270bed126e24b849113d11266213845308410cce539849306660c72233c50518651196213803b084109961328c8a86bb289466386b9159e2d6c6418a6f0d7a0d745eb8abf000a05ea0fec791067507960f281fc889f0b5451785d68893328c6508cf319ea2f5c36a85ee887f29dc2488c27084614f408582d6884729dc1388c5a83fb07f434d43b18efa2bba0b2c19702ca0652156cbd707610576536815d008e2aea0a8c151055a270a1f6c2ed10d90ec655f8a7100062f1416b43998482113c268427f900209fc539408f811e2f4a0f4ca6d033a2a740cf406180c201c40f4434d8f1e1e44287431185aa1d3c3df42ff82962d62144c8cf06210a1615b8003121504065378a010ac21a1207dc09301f604045414115811a045416b401b8b12006a11bc4dd0c121f140e0885f12c1006e00d8a70805f29dc13883f30785006e2c6858506ea29bc37b86f114ea08042c2833914ee10a40178a79071e006c4f48497036e2f5c66380690d023354608813716b6299c1448bfd161a29fc6418463060228046f0863f121613745368237135639947108ec1016e337c35c828500d232343408cd5026e2d6c533800b105a0fc410086f714ea1bc44f48a011bc2137453689ab005e29e42bc8e211b4a3b0473b80b7057620a437387731bea20ec4a38c7d0b9625944aa84a3108e0d7422442858d7a0bfc25f82ef09ba12fc26682eb05090bfe3408cd5026e2d6c533800b105a0fc453c85791b4a39dc6c886e7136a20ec6d885cb1b8e2f54424882110b236646d68c471bd238146948b3d15c239fc7478b61092a39a42e48e151bea37fa144ca6f0b0a1374100802f14f2006c37880b70dee053411583630f8a18240e0885f143a2da44b082f1005a1a641ce80cb164a01dc17f83031a22209c5f9423789ba33a2100c589005e29e426b8a710386129c0348a6d0dea1bdc2c282ed0c8e080453b41fb92fa1b3a017c06914da137437b86f114ea26c42c285890c0200bc50d8cef03f6205c2a386870bce04344ed828909ba01a4536858914ea1bdc3788585005e180450d8cef03f6151c1d18a71163a29bc2488236851327a44798a7708520e3c2a542378b0229da0fdca1b152a279c24b83a3163a29c2017c23714ea1d540348a6d136216142c486e90dea1ddc017871b0cfa07ea017c58d05760ae453a84dd0eaa01a453689b10b0a162437880b70dee053450d85050a6633bc53887af0bce2ef44be8609151200bc2a3836106b2089c3028a7711061c5c1cb8647062a1224252894e846f29d42c684dd00d229b44d885850b1202dc37486f50ba220a458a852703f71d5453689b11436141429982370f5e179c0fd4283972e0b22100c9ab0401006e05b814d003603ae15d802a8037006c0758283085205341cc858d09ba33a43b9806914da26ac2c2858900061bc436e80b70512000415c826b05d621d45448a6f0696108453a871b0bb20fb448b83cd0ab60f0a144c06914da26ac2c28589059229d45388285820e0e640a6897d15022efc65d428380d229b44d585850b121bd437b820081d729dc0348c0d14d900be2c285890505006e05b85850b12000c0348a6d005e163405b85850b121bc436e86f7050a29d400d402f94f226c4538823f010200bc53a871b0eaa03ac2f085e70a0a12c450d81fa850728bc5448547050507ee2a3828881d714cc53a401b85de005400984dd003a006c0a68a71047e09344be80810b561a2425e8a6f168e282c075822d044e0cf40fd8a770673209c188c9ff13d107ee2148577150607ec0928d3f0f810a161d184dd05de01a45368a71163a12446068a7685071d3c44242018cca2ae2034c06914e101ee039807b0ec1040e15d82b90206217a0dbc63f1421040e08d8cba81f30aec1fd40bf854e0302034c06914f21bdc05f8213038606fc0e08a6f10be1b5c53b80f9119e2fca07cc1c30de21bdc0db8589104e27ba05fc4dd017e1bc437b8a6f0b12161410080f900d229e405b858d049a053411e8225044e08b45378103023e112c37886f708521f1c1c786d710be2a1c04080eb07de24bc53a84ad08461284233880113fe2d8c541862f0eba29cc2bb8ccf097903e60348a79016e1634126814d047a0894113822d14de040c05f811f08961bc437b80f9073a29dc3b186d710be2a1c04089e701d612b448c420194ee27fc41389e914e9040e05f806914f2047c37b814d1036040c53b87c709ba1b5c5378a87169229cc0e7c2bb0981012e0d3804101c200cc0258064820702fc40d80f98dee29bc5f985890b0a209a05fc06914f21bc436e84d7074629bc05f82ed05f229cc2b08a010cee0434081885f040234da05fc06914f202dc26b814d062e093411e8225044e08b422583a3023e129c1f186db15ae0c7c58e80f9039e0de40758d0d177a))) (q (q (ReplayFast.packedGroup 6 0x16242c283fb05aa29d42a3850508ea135410086ed0e3e16142c485050de629d41fd854713e6125c16a875505da28bc4428a770c2629b453586d7056229c223aca6114e505c653a875507061e5c0b843fb8c3208021f3c5e715550f4e4cc89350961080638f85850b12080453a8a731002291c2828acb14dd0f163c28ab6869f05d451342018b0a16244d08a470a0a1dcc4ba820114d50ac6331891c845f10ac6138c9c82fb13640be41b394da09240908626830b0e844c7417d8dea05f45918a7314ea1c64537417d8eee0acc5238c9282e326843e940a98e5602a40e5416594ea1d5446f8a610ede29cc41481ca815306cc517409f82fa02a426a8a7502e202a453584d514ea027c0b2871b18d629cc38c8a6e82e3206c40988010a8e29cc09c89a1162a2eb20b2c17d14ea1d5438f872b036614ac53a87550e3e1cac0d980a902e20e5c535809f134205f426a896711b2291c0b28185045e0ac415983e6856306cc3e4813901f20b540008a631a260b22117ca6d0a2608bc52384d5016e2c7c5398acb14dd08be3e4813908c20b520d8c7bb040e0f4204fc171015205f41cb8a7512ce1c7c525858f0b2222d456a8783056214140008275013e1974537409f87f62a54480822f0852268413a8a750eaa125c4808b9708da027c0d8422f9a2629b407c82c8836317840e5417d91c20bf4054896714ea1c7c05b8a4702fa0f4c5398801159629ba0bec17d148e0bf4054896710be19b4088810902e229d43aa84d50e3e204c45a8887152a06c411789a10397061c0e5422f90be0e5c1f38a6a836319b430c85dd11c20e5c26a85cd14d608bc21489e10be105f638f8a7511c219b40b88a4707f602a40938111072e29b44d886870bce04341e889db07ee23e41e2842914d505c65238a7702cb231c53a871f13421dcc4c4898102ce18642a38aad14dd02a646c8a4701522f2c53640a9869e29ac4d08a4711b229d43b98b0712ea2e4c64085470dda06c45ee8a75148e26845838c810a8e236438f80a908f6120c23a8391079629bc38c8a7314e2092c34a878f02fa160a054c8d90e3e291c05489a112ea1bb453a8b071902151c4f98a6b19da2dd40c28755016e29c4125816514d6291c6768b7511b2038406f8171171629ca0b2c16500a2010429b871b16ae05c45c58a72869f307453b42839342291c46c8a750e3e2c1c6408547155a29ba0d8c8fb154105f638d8c6a82e32e9421f8c9c82cb035438d8ad281531bd40b28a4711b202dc0548171131202a20b8c9770eee05c4634837f069e2eac45783630362192a054c8d9148e059423e896714ea1c7c53b80a902ca29d405b877718d20dfc1a7836314e61c6453740a992ee06140be8ad500021d4c40e804f14d6263453b818504ea29dc46e80a9050505f623e8967131a29d405b817d14e61c645374185948e236456183fa82fb013c53b8a6b01521bc458f813d020e255423f876302fa061469e43fb892e2ddc3358a7282cb11f40278a4711b2259c53a871f05fa19b430c89a51322268c4d68977131a059453a871914dd059653986f1102614845378cdb02ca0bf44c7416594d629dc17e83fb05920e7c68b810d0b9a29c4090824b02c926b617e896714ea1df43788a730e3229ba4d2c127022204245238c6288fb291c46c8bcb14d90d3e1a9847d069d259e4b38a7314ea1c645374995809e31724b3c2f514e125565358a77020e04f45cb8cfb02f91f9e261836106a111b653b89a1124a1e341fb875c88a3114423643c1878229da38fca1b14e901f65188b930fce298c4c6871e80e701cc03e82ef03822c624a7c4ab08d924be050823f17010b1e5c189de82b329b411e81c302b20b1a495ca6d08b2047c444824b009e2af212bc1270a8e2caa12ac25704aa265439a8a7314ee0e6c689457194ee27fc463857105be2c5c5324187830e1f2248cc771128d062e28f818b0b51241e1ba8bda8abb13c42ae48f394da2d8c0a1819a915b028427985ea876f004c00684c1076d22661e783c6911329b402784590e5122065398801120d21b64538b428a0f286c69640558a06141c4d885271129009e02a8027086516c6197832916c5138615384d5084104764be811d05910c3650385b0858f29b45388a790896018a162c46f09c21172161c77711020d4a160c2c505860b0416388ad061920e609986d0906f25f461b482790022132192cabd032902163bb8d2680d702140358324900b29cc402803a90470bfc4e3480584ea19223e2c14317f210a44678a7689d312b427447bf94e62e2c3b242a3827e0a8a3dbc8cf0d391e460a685ec8e07299c627411394da04fc0894447915e2412167c051059e14da11cc239134910ee21d844715050af613a82bc88e311c435c46fd8dfa1c0c54245138c26268c4c044c7951629da05dc4c71215018e5368a790db6144c05d80628f1f29d43aa8ad087e729e413d83f307d1131666f8ce6887308b4262843915e11db641b8839096a36c2392c98f0e4917d656785f48de30bb43784431985210c40db47618ee6251a3a6c773122d1d0e027837f15491ca6536811f154d152e53b873b1256152a204c40918611c5e3fe8b048def325c626454b8a9629da18fc81b10260c7a378c98f17751af61c88b1c8d47291c344c8d9179519ae50d880113e519960a680b50ffe29ba11ac2350482) (ReplayFast.packedGroup 6 0x5d60bb817503d11ade42c8c950d6d1bce2dd84be8b5b05dc2d646f18baa1d122d9c1750b6515c64638d4287c304ac09781330ae10f761ee83e106491bb63bb89a112e90d766088137198e33446738a6f06ba3214371c5a703f11b0e03f80df01b5175e4d085d68cdb1dbc33646c190261a0220cc8e717ba10644ba403d807a015c2ef452d931a14b22ebc5d714f11af6538824b198117c626585f0898b331c66884c48ce733d43398a6e8d730bb41af88d08b23164473444bb992a28fc25d46b79c062b8c51a46b399ce1722358c7fd0bc507b6538807f03d91a563ab85728d0f09cc15f44f789ee29c2331cb8714e51336535842916e91296586817a883f1bfc52141e98dfe07a2150c397054107b60f68a9a8817136410c440190be1b5a158ca75024629e41d184d514e2129c0e183ed182629ca0b2ca6f0cba039a091ca75102e29c44d084cd0ede1d4446f812314ee2034539849105da02d41cb84d5000229d450d81651436268453b839709aa0ac410386bd0f190ac650d89a109aa32744ed891d0bc21a1a0b2c5bf0396059438d86630562102c20f8bbd0fce12242438c9d0eba0d64252840114d608e4541468782ba21ea340c89b04b1048e0918127145e19b453a45bf8b7e29d233cc40518722c3457542d188b2013c1bf82d08ceb0b24260899c8cdb1cd43fa464b914e192a335ce87127e3a22270c42d09c119965c284b5093118be63e83fa8997323426546278bea1fba310cc95097612d625a8dac80870dfc021461f990a26ea2f9ca6f14e61584500851f0a3a077a229c2b308a603022f8cc7d080517760dd81c317b629ba2ebc991135629b4125811f00820c922e6c37514b10fee1fd8c4d17822b142fa4219816a090c10c426f8c5e09ba192c32514d91726663847919be30e22b2ca6b086e15922dfc8b503950c865e4817b18710c761908adf063916462e482851c29163e626895f026d160e2a38c328aff223c44545579872257c202454d94e628343b4426d84da16c414d452188c2299a28cc5f51871144e45a891889db161c2ab44e58896336209bc137189a2f045628c9a8997065464b8bc118fa326a25ec4bd14e5130e63e8402897b1cfc506867f0efd06e641581b884031144230882d14ce0802052c195014912ee6e48bd48963372460a44999b92210a241cdc71829120653e876c88ff29f46d9447d936a1db223dc9b51b65118e67f846288f333fc61844758d023352236c68119ad002e340800a870b0e1466a4461870a335a228c385001510e651286b2880b289435c4403944a334a1fdcacf0d6108de56786b6826f04dc35840a1814208da0e2c36303890ac656d82b080c7018c538429d853a13b2081c14302050f9e33c8674823b2bdc08e400d801a20da1eac4bd14d50a861508498801f0aa400743d38afe29ba188c78906210f163608a7686f70a74656436f91c20f9a0acc15914e10216159808486a31374332434d964e0d3213fc81304fd0c2e46288a4859f04a4596413d8212146208dc13d02350b06401854c852f16fc160429593220b3a148c36f087103ae05980ea8507239c5f8410f821e2b6212ec7750bad096e095883884b31dc45284257901e317a0dcc82d037109563b98a58849f08ac3c84201989e0dea0dcc70306f506c64d586928337239c467845e832b04dc35b418381be01dc062417d886e060a0b8c92b14f1057e4008a748237046c3e340e794de158456040a99b4a36b421e409f9cca21244108921097501f61bf8994800f02dc38f8a750b1a16142c4850502fa1d5410086ed0de61b8c1fd854705aa27cc03e8007145e2212003c48108f60b5453a85470eaa141453b839707220f2c64e89a10c26002429583c50242097414a820714da29ac5c981cb028a0a5c148871b11662a141a88007101a1e645398bb90fce0d64028825b128a252427285f280fb0804376871f0b0a162428286f314ea0fec2a389f3092e0b54371817d0eaa163405b807d04021c7c04f85850b12141453a83fb0a8e0b540be87550b1a2bfc05b84d508ea298453982ed04b228bc12b817101ce1c7c1008a750b120fec2a386ed0b0a141437989f305aa28bc2668755110a11d423f89a10c4212c438f85850b1205f453a83fb0a8e080437685050de627cc23a80b70b1a0b5426a8a6114e60bb451784cd0eaa221424b8a7704ae057c23e847f0242065448980a90e3622ec45987e706a20d645358255062a217c1e98401080a100c53786c3000e0c2c541819b049e1144438847900f5065653a875512c606c40b240e794da26c4555861f0bc206e43e6407d9342184c004852b14c629b4535828300fa2e4c0a28315032a132c26184610e3622cc073812107aa0f2a073ca7305da29d43aa8a6314de27cc2958b93052e29dc24b8315078a00244d088bd0f32168c5dc800700a2039c1ac8d5304b63272073ca6d064e01b4073887114e2092c0cf419594ea1d5453189f3092e14ac5c9898d14e629bc14b8a77062a11b409082ed0a562e4c53683c5134222f423087990e3622cc5dc87e706a2168c0288359000e096c64e83cf07de093c0ca425b94da100420284031506093c1d48c3a83731e643cd87b30fba140c12d8603037a06e42d4447f94ee125c53a87550a0a11b42148a6a88fb29dc24b875508fa081c4d084b088fb11b42148a6a88eb)) (q (ReplayFast.packedGroup 6 0x30e458686ae893f112c24f44e188ae0c9224fc3a309c1121e24f84868273052409c86f88bb70e441f645ad8ab2200c4a144e1828613822c7c051132218c4192458983de30aa2bbc44301f5141e43687331511116e1c88768888f286c493441f9402200441a40ef94f203bc38c8a7485fb231c2a38506847714243e942038bfe17220cfc89b088d03be53c8a7501de291c0cf865d09ba07a6333877310320bf20cfc4d901dd05de03f80dc81df29d453c80ef033e080c077819f14ea29cc1768a79183a196c04f81e9016a295453886ff0b0a196c3b98a79134223144c48a6b0eaa1554149841f02ee049411d81d711d22bcc487419f833e29c2147cc970b1d067e53b80ef0b0a196c0288a7314ea067c40c88d5010629d453c8a1b0eaa26843b988d90a4a072c38d87ec840727fc50d8819118e176a0cfca790222041432d845b14d6161432d80b505c60e845a2881515462092077ca7514f203bc0cf865d13fe286c5f041b391da23d43da419f8cba29e40778a73051e06cc53c8a75183a027c37f819f040506ce2bb8c1d0366048c1c5457794f2231460e8ce914f20bb437f80b51a46111c2d686ff131227fc2a58be30ab61c72158ca47051103be32e80ef14ea29e404f86ff05621bfc04f8a7914e629d453b80ef033e080a158ca4711b229ac302838b00d21be2101ca47000e0ac4101419f99d2067c52388d90c0a080e1c586f8833f080c53540ef94ea29e43b982fd14e229dc077877314f2268453a8a7314d61bfc0cf85890c0232d217eca4711b21814518419f94ee12443b98a7913421d5402881c3016a04fc11e829314362364219878d0a4a25ec3dd81210c5226340e6819f0a7224340d381690e360ea45b340ef94ea29e404f86ff05fa29cc1478a6b07420bb42bb82af01dd15de53982ed051e300a17eca4711b2286c3028b79071602d437c8a8916aa01f417e898e851f197453a809f03d31634526828f196205240f4453d838610ca299ccdf0d65149653c875513421eec10383ca8a2b0654290840d035629aa22dca471451114e0fb8636886708f405a8224885f19745258cda881b30f4231428f8cb21864658420385661354147409f8dc2027a0e4c0a30d8503a6393807d0591027e04f84dd0dca027c523840d0ee6324c53c86ff042e29d41448a770c5a09240288a71023e29ac19289910e4214b44738215040613242fb83d5034a2f94074856116da280421740e9813e291c20682490ee6324c53c8a71023e01443168a6b064a26443908a87042a29d41448a7704060f5429c890b11ce1b9c6088195191e325c2c78521001611b44168c7d193606ac61e846307e21cac6d2883b19be339c2bc8e651d2e06147108ec11bea29cc6f080e90b96149442381f9198e208461c884f190a0724570442f878614f4208440d89b2027a185ca7908ce14cc0f1854682eb1864514409f8dca29d404f830b14d605d40a1862d04920144206851514e1103653a809f14e6229c2068a78882329cc45382750cfe2812206ca730ac21bfc5008801000e1d12185ca73114e158437f8a011002304c5238b3515121d120bac30b013e29d4535862d04920144538811f064a264453985610dfe28041148a73114e291c3318721150e05d2185c09f14e629e438c8a7481df1c9c0778bfa81b709ac18a409f84920144316809f14ee036c53581430616027c0d98a76861729e428a8a708367291c18540db8ee617ba04fc6e914d6027c0a180510c5a29d4124860b01b60e3c473840d03660f2a06dc0510c5a027c53581430852092453a8a47016a114c06d851514e1036e0a184290ee609243058a790eaa0c2c4d088d90ac61eec24d81210366081c2118433082221c44148301030e225204fc62d14d604fc04f8773148e324c53c805111ce1c844c8872914e1027e04f852501d229c204fca6b00a218b45238773192629d45778e97191e30440ca8c970b1e11b40d58c7d193630f437781850dce37d4005882d08b626345388249027e29e42fb81a70346242c5238e2103561bfc39581f91b4a331c2ff8cb907e220ec3b48ec1085e3644408876d170a12b404f80db192a37842b0802e81d31bfc523813f00a218b41248773192629e42fb81a703462bbc53a80b5023e15dc4ba852d06ea03a42aa84ad005e036a074c8e5148e1bfc1ba85470aaa2354441802f010606dc45685e501d2107a3b6c8271bc2172c3b6476985da1da23b6cec1104e027c6f08c948ed3124458e4017802e005452d897e88b729ac028862d148e04fc3b98c9314f2116c3948a708ec709d413987b48ebb311c25847418dfe28dc4fd87408ddb228c3ec87b2830b16340c2466394e62004331418594961b02077c07d0309034e07780d281b729c408f80b5027e036c636469180da06da217c35f0dda29e4124811f064a112c4c88c01148e0a2453b86e5016a04fc2fb81a7085e0bac3a8442f851229dc21b835f06aa1a4415289bd12ea047411288e700e613a40b4842b085d1d46177811c8ddb291c33388d90c0a206c40c838b06aa0a9c37646f5997a338a133c2a504cd036e538807f00c2036a231ccdf19ce1bd423144bb994a12ea3a2c17509f91cd66cc87028d6730f435945b3866205ea0bbc1770b651cae08f845906490d2e05a834a8e3f05140a18c928e0711fc31046f5998e30e20f4cae70d01) (ReplayFast.packedGroup 6 0x1bdc1fd47e99d2e1ad2252cc39094a155a36dc5b10301192e3548e8b0c9626e468743e3932226ac031409194f2047c25386db07c602423f3c637124518a637384828a1b1b9c5c2432f80961434535432986520cbc54145918c521cba1ffce7714f23a3c7488e871d1226e473d83ff0b210c866f08a73151a346c7058e0d066e1cbc198832119651e36410878c84df285441340a394ee10dc13740438146010a06cc0d914d51e0e14287828fb316c454f404b8096061453a47d390e2331416b46f588e637a442c8dff099a32ac37a47d1884e0f1a3e3cdf50a591d2e4248c0f08e61d2a3a1c8590e851b8626686e08f6f196c22e47b39092303c36341578a621cbc2398c9f0d85023e0ab808f04fa0fa237bc95f0ded1a4642e86908f2f39a4254858f137e19d626686748dbf2f3c36f47919bd214b23c7c2b70bd21e36491874a8f1310e423745758aea1e1642e85ad0af239d23c1ca8d0d6a39a44df477f9cd2163a3bacda50dce20ea0d6ce0b1c1a242c19a832d03590f5e6c88a6719a2313c38e85310a5a20846f4885907ae13346cc845d040610e4011801f0ebf1ad44858b5c8a5b14c46ff88210a5a1d2e42c8b3d0e87133437acbcf0dc3117436fce8f0cb51b1e4108b3d0d8721645e78691899a3a3c33ac46f0cb71ad421c464b8fe23a32254c4a910b517ce2548e808b5b2b8442d458f95c23a022a2ce051c3514c6701884a8a5b380c70d445188a220ba276c4511059002e005882c899b3b043fc44bb9d82201a21ccec10a8905460a88a7688071a445394199833229b20bacb0b02e90fd657985f2878b196c3a5417d827e05f21cec5ad14e50dbe2c3881e862710a429642d18c9629ca056c29f05a10036056800c858727fc1e2426785d6099a14cc80b09d90a4e07c843883ab0dbc53c413d8f1604f209cc4bb0c6d03e61fd8402814329cc036807312ad016620982d680970a4c523865d14ea028c025871914362364333860514e62de440c8363071601641bf8313058626844ba4059852629d402588d90cba291c302866710320e2c38c8a7306c6031c50d8b790dc229dc24d8de1182206542288a710496028c7608e211b4a26843aa8cdf14d633b43b98a31130214c438f8ae51bea24340c38c7d099a331c3eb87df139204dc1c28cd1157e31d4290882d19ce32e416b83f504e21ab473a404b94e2092c05186e114ee29e408f8a6b0096010c03e8d1908b21d0c46e842b113e0fac1f981d50275012e02c8a6b18ea1f7c53885d7008229e402581a70496197453a87730dfe0284523813f0bee184c52c8a870df1028604f87cc80b329c453c811f0496028c1498a470cba1b8453b8a7500b20e3c225813914d6016407c8143014229c209cca73104e200450084ad0f860e744b586df0eae14c466440a18456028202cca6b14f229c41258293148e197453a8059100228045a48561150e1c1c09c829911aa31ca02cce971b4a29ac0d58a7114f21b8453b857918220654228824b0526291c32e8ec11c42399453a8a731bc21dcc2c78a750dc219745238a7114d61bfc539836314f229dc1398037086e300403a863f1a8201bc08c822b18ca1304592805914ad163e6c8870702721b9c09f8df5078231f409b84610a4220b4419883b0b96211c410884f15c22cf470c8e030e3a103464d8c8f04aa17345438555103223542c789f70531163e3b98707148e197437f8a750c260cac4d586f9013e1c342c7407594e6239c44f849b05de01d2298cb570d861c6c298406f85de01ba209ca5b0ce90fd64858412817f0e3c22580be87831dcc7058e0d066e242c05d8331034623bc3ee86c70bee26443af429394e20a4c53543b394f2116437a41418852217c4f040d984e20eca033c0a314e6037c03b80d900ce295a085ca77021605041fa83c1059102960528c4c8d0f10dc34346e194ea0ac4535829314e1035e6c886e0817b02f406b41518fba1a2c0a8855b02491dbe2ad85088097050c125804a89f329c408f84f88edb147c6f540879552021c16b457186de113a1caca4709aa15c208cc1bf072a0462372c393113e25f4274458f8a861f3214cc11f0ee6254450c8a1510a2214c28487d10b1e1f4a004ca4700120a6437287208ed30a7c57641398dfe043c04f81388e97161447540e9855e0ad407446f18a022d4a28fcc8f18ce12146798cf50c5a1c3c36a87e4858f1f343e88757058d0c3628f830c8d6f280454c435d8b820d720a8ca7710fe1bc42814047808e0542209ce65106611f440885cb08261ada272c04109c91ade7328a770dce30fc35b4745805e0b5a05fc427017d1cae21e8de887131d2c3eb83888e53002c4168cc708e91c766c88da50dce3262370cd9907ad1b4e5cf86af096b169c1dac5c103f10ece1da83b312dd12c624184b50961170661185c11841141e453850701d9110e22189928cff369416f8abf0da62f2433f46bb8c2626ac59946b38bea14ca2bec6130af919fe3f4870e8cb301042fb46379b4a329430042078f9e1eec3c682070399116e26c845a8c6307dc080430d8b820c3221ecd9b1b5a10f20bec22b006e05f21edc6e707b518a6314870e8c5b33d412d8cf28c5304a409587e48c1729cc27d85ac873b29e44f6839d095a0f8a300c6e719290ac632e82b08acf364460b86bb096115462b385511a0517be52387b68bcb))))) (q (q (q (ReplayFast.packedGroup 6 0x21e45c48de10f2114b61598512899f39dc7328b3d179e111454684cf1a35101e7328b3d179e208453b86c7080e04bc5c44513816a0dfc2e8435786b20d5a250c5310d8e01dc2fc8922892b02d435c4435991a29b45358c7d0bea10d21ddc849151a20841dd42db970a199416d8a38886b31f421a44699c4225fc3638ddf0fcd0eee73483ba812b399404a444d8b4e2a3a222ca771cca15e424a443597fa10d461c40f1984630841e080f101e6248c59e806686d7248c59e84af0e5e11146ff8a8d1cd617cc19985790c82398c73b831b06d510d64b284050cf204c435343ff9cc61b1a1f5ca8d07b6310c73181a30d210f6e73485f306360cd433a43c18b4e170405d43359d1e19041ff432d9c163834196833508750eee2f9833389521b82197cda507b50c6e2d6885d0c8239da172c6a708090b361bc8654859712ec74586a8834715e4589418d8b2202ea03cce6514ee29e473b857900f102867328de11cee02820c4ce6514ee39a42f989bf0d6a10e42ba82c482fb0a9c20b415794f2075451441559bc201dc6f486e7188d03de523866681cb388436340c382aa276a050cdf502ad025642480948137212454688210f2d02562398cab0d8501e66f0852c80ef37d42988dff0a8a1b1a03acb3d095e12a462184cd1d1e196c162406794f239dc1fc8742809711b45334039865e00e453b88cf13fe214c5358a4113d229d201cc04b14e208f4535822b027e088403388dd12fa00040df81c1131e0cbc01c88d9089a2904055885314ea203c50d844718662de4539881914ba1c444d083cb05960b346288d2e80cf0cbc01c88d9009629c411e8a6b045604fc11081bf14822d644298a751436111c5bc846914e60d8c033807700f1019e197803911b229ac5208a75088e3784538804b027e331c4298c33103211343028a730ee628ac64784751a120e1c0dc87750b9633b45ba822b165231f41448e6516b2286c2348b79101e38846fa823d044207040df8e9709a613244988075187e09c454f80c31cea319455a83d68073012c538823d14d608ac09f822103820cbc520885314f200e422c88dd14ea25f444f89d304fa29cc3e18a01100227b201cca7114d6012c09f8cc718fa2a441c2832f1482214c53a82891cca37d46d28a790af239dc2268e9716b202ac11e8d090dce00e45398ddf0e26337c41c81b919a2299c41d8ce7189e172c423806717ae2e7c31b892308e62164266845d08721ad47478bcf167a38841a08b5680cf29d401c8a730e2637d46ef86e71b4a29c4535804b027e331c63e8a91070a34241978853148228044f48839037220ec2e5884714ce313c66f8cd119ce239c53c8801136e157c3b9822b16520a247328579023e39dc11e8221038206fc2268e97035610ac1f583731322019c09f822b165205f45f680a312620eec04d8c6480cf364438e82e5191e23bc0c681f903022e7c016852d12fa388413c8c550a2500e63b98a7514e229e408f823d14d608ac1978a4110a60d8c0338a01100227a44a889b7142a286404a807700c21c1c2b08b250a1200dc01c88f112961f3402881c8812b0cbc53a8067100229ac5208a0110a627a44738a7914e226dc1b18773009604fc1158b290512047c11e8221037e10ac1f5837313220284016897d04f2025416b8b7506260394260856a81cb1d5c4c887eb052a189429c40a186c6012c535813f04562ca45388b5909a613240c081a31422124c18d8b6301ca2c92033c6e714e229ac025813f198e31f45488385065e29044298a75051239946fa8da514f215e473b844d1d2e2d6426984c91a1237840508337107206e4533883b189e172c423806700ee0d8c115813f006e09cc0c08b25066603dc5b140678e3a248c2398859099a117421c86b51d1e2f3c0338b3c814337843b986e714e229ac025813f198e31f4548838509da08ac594832f1482214c53a82891cca37d46d28a790af239dc2268e9716b2134c264823d044234240c48d910ade20ec2e5883919a2299c627871d0a62337c67380a111de02ec0fc8923173e1bd2050c1ab191e0f0417240798456295c0508079005a2c92172c92308e62164266845d08721ad47478bcf195637fc4168de90a66035a03ac49b027e08ac59487d9131a2dd40db893100ea2a7c01686da831329e409f822b165210ac1b1811f038202ac01b89bd02fa0604343893101360b945b184a1019210d40c489c280cf38841a2834100cd1f6609f87470936293c3ec887090a7012c538823d14d6138c4b4484f9cf61174748865a81b3090c69e407594e6036403a4659834e090c32c484b89ba1b5a421cbef14b520e663e8c11026d1b0e73b8a7914ee39942bc86c286fb0df4269894e8a1b329428644959cd23a3c24a84bb0d531aa421c82c4906f3a5c348482f9092311c41088591bd2133460786de905b304464d482b8b0e1c5a40fc58b0e2d14b66d28df50a591e0e7058e0d066e0cc4439817b0fdd1bd606b86f4803f248c011801f1215101e42e8691099a3a1c744846f080e1e0c21c481d837e2e42117cd31045e0faa40aca4510262e62407c813148a2364619452d9b3218dc6d6852d101737a43738c468f1b211c3c648079bfe303c65584730d851b7e22e8b3d0dbd1ede26687b6900710e422e47f9988612bc34847ef855a1fba149c293173d1fc63578c388def) (q (ReplayFast.packedGroup 6 0x19d40fc42cf816e2dea074c0e9004e29dc53a8a45058f19b440986810b16161c5be833881d3009c53b82c709c6137407485950f021dec5be828914e903a653b82c709ba262427182d114ee29b41438a71047a009c16384dd119e138c53a82890cc229ac32f8bab144626445578d091b222ff411b8c8f0dee1184276856f0096313c23e80e91bc2172c2628cc70356337c3838e971c42398c08f8d31121631f42fa85c90e6a1b6c6088889134237d406b8e7707ae23044d38de90cd60ff41b5868d059d0b460698a78859f2f5c63342c783ae29c2149cb3d07b506f6467866d03790a1e09f8a6a83bf325441741db9cc629dc6f585451bfe2cf41ed8a8d1a421b820ebcbc314d505566d68154804f075c523802681db29cc1678561114e03b20ebca6b004e29c426d8bc2837b0c640d8419f8ac213ec0cf419394ee223416f873b0ca105965e48449090903a653b8989141a03a20b1c361045a0e32091c203089231f414940e9914e1cfc5a788cd17fe2ea43da851d050e0592013c02714d502ce0e6894d12b21f32020ca750cba161440c88d50106332a013ca6f05a2197437f8027008229d40598a710cba30342538a770722033426a83ed14e6280454c40b394f226c43aa85e107a2165c4e7893680830b44059802704ba29bc32e8a7501d229d40138a6f05a202cc6068a77008103a653c8a7103aa001c34489b10eaa048c2b88547016a23542a780830a061dcc4a380650f9d033612e865d0dfe095438387730c26273c1ba8a870afa1be422d839d130a21a453940658e362dba020c77311de0b3c22d8a70804f29d40668a791436098c53782d114e229b40668a79000e08f453a8a1b01661d5407781df0dfe009c05981df019a29e40918a6f05a229d432e89ff154220643cf402794ee0e5c21489a10ee614dc3e688bb11661f743ef87db0a0607341678301097e1bcc0ed81bd03ae16dc3a084910c061ea44ec8423087e04844388041004e0192066ca7103be135453782d10cba129c1d180cd01d204bc09583a3094e13540c989890baa0fb4529815881d329dc1f686b714e503360ef83a314e2129c26a8a6f05a229d4059816303be0e8c5368a71023e112c0a184d505a229bc53a818503260bb4074891d091e2aec1268ccb11e6033417d416394ee0fb40b141df89b20d5c0958a6f01660b44536831f14e20b1c53b8391094e1bfc1f68a730ac2229c566815f1402077a1abca6f01660b44536831f14e213641ab431f94ea29e450d831e86af29bc1688a750166129c0b182c70bb629da163c77314ea1974577866d119e186c30c838b1512151c46a823d0106079a0b1c7730dfe29cc0c982cf0ac2229c566815f140229dc3ee8507069e0e4416388e502c50c7e3b98a750dfe29e407780070eaa034c4d088d9040d0c3653b8b0d08610b46535899b14e10b3e53988a70cc5098e53c88d90a49064e539856105a101564d88755059e015443f82df0f5e20f41c4418b827e19620b2c73f141a174c2ea855d05bd02ce535826314de02cc538818b14ea1c6453c865d1402057c56686ff114e158405a845b093a1ccc186861306fe05940ef8a9907ea03b435285a90dd22a242de8192861b24ac53c418b94de02cc453815f0ac229dc5a082630dfe29d453b873f114e158429a818b09f5064e0f0819284c7098c53541639286058c41e89f284c7266c538419f8e72107a0adcbfd0c5e17c461e80ff9846308458685bb15d502ce05984d514e2067c05982b314e60bb426a837f1766056c5388a6f0dfe33a413180b309aa29cc5378a7105660bb45358c03073202d40a68357047203fc53c842f14e9098e53b86470cba29d4253861318060c7c53c86f90e1a1c5446c877d0e0e2dfc2d188b11115067e5e18a6a81ff0e8c50f80e901fd056e0598a7309aa29b448f86c314e903a6245848681a71dcc5c940d192460f0420240b394e6034453b80b309b2034c5368a7108b629e439186170a91034e53580b3027e102a068c8cf13121a740598a7101a229b40ad840a81a3136430b8548816729d453980b314da1a2453c80d114ee116c53840d18c260ec430884d90a2502ce53980d314de197453982ed0c26186430d8a6b0a8e1bd453b8a71074203a41bf804f049624ac53c80071436236405980d501a22684379808311aa13641c58bab033e1d4c398830d0ad231ec3dd40d381a61dcc57740d394ee29c422d8a7911b2268439040b394d6184c5ee853906fe0bb437f80af01661c9c1cf800104c60e2c2aa88d501a62f7a37aca6b0c361864309865d13fe2a4c538892b14f11b863f18c0a8a8b2d7c2a246db9bea14c20c6ccab031a327a168ca7302be0b42361c1850a59188638d837f039511ee23d862089cb37fc04d401980321392337c66f1032279a1a9c35f09820d4a35cca1513d9026e732809b14ed014e029818086af0de41ab465589821da22fcca71023e08f425381ee8aeb37d43c640e589c629140724139827217e21ddc90b0775101e7328531104239d453b85751bd2248c6ff865485cb37d453a8e7514f237fc2a28406826f04dc6688bfd19ce2e7c23c862d05c91aa61bf87688cf320045a846758b821aba32dc38509d9195659e8a8d179e39a442e89bf0f6d17e66cc89231b5a2cf46238c41077516461e089228aeb39d453c8e6514ee382c70683370e26) (ReplayFast.packedGroup 6 0x2f0c26e8e971a1236443898cdf19ce10246cc80d7096221244108859099a117421c86b51d1e2f3c59e8df512450b766f0871d0f8e1b6c6f4882101ae2164266845d08721ad47478bcf167a37d449183c1056e25945b542d194d603a409c88e7004e236403e8a7514e2023c6468a7919ca3a5c60885791cee233c7328b3b1c4234246c88bfd046e31f441c846109da15bc2fa815b0dde313c23e8cc705a229c40138d0901d2388409c88e700fa233c59d88d914f239dc53a8c1119ca023c63e8839198e36445fe823708c213b42b78c8d0bea056c3778c4f08fa3a5c2bc8e650e26337c67384351bea10246cc847f0cca211c4108859099a117421c86b51d1e2f3c59e89230962159c0b384b502c90b466f085cb1bea03fc0eb425797fa1b4c10140ff824603fc10141d79b222ff46cc87350db61f1c4108de910b23014266845d08721ad47478bcf167a248c7058e0d066e0f0443c8aeb151d065e6c88bfd046e1184276856f191a17d40ad86ef189e11f474b85791cca29cc6ef8561114e1c4c50088010b96232c2af8cdf0c8614cc6cc87350e9637a460284850b4e17040fc8cc702cd023e11f80b514f2116409f804f01b2047c1f980450fa501f65358a6d14e229d407480270272236453c85791cee233c7328b3b1a12364411b8c8f0dee1184276856f00fa3694373883b1c4206ac6638a6719a2313c4088b8518221dac0c58e97011e1b9c6c88bfd046e1bdc23084ed0ade369441d8a67189e20445c28cd1004e1c4c66f8ce71bea211c4108859099a117421c86b51d1e2f3c59e89230906035c10182d1173d023e6f0871d0f8e37a406b820318fa17d203eca6d0272239c07488d914f2116405a837f0486013c06c85bd14e2047c1f9807d1112023c0cb41ad82de307a09cce2101d234240138d9117fa08dc0eb8e6502720ec427184dd1d2e1c1c0d68da50dce1dcc4d588bf14d631f439083fb0c1e185423084ed0ade20ec53a83eb0a8e29e473b8521173215e46278a19142a20443468b851822053c07c8cc70246366406b84b10f8e37a46f0825718262df20d6c3b109ba009c271813914ea0fac535802701d2075c73281390762138c26e8a7514e23a5c26984c91c4234246c88a791cee15e41ec81ad004e03a40eb8e6502720ec427184dd14ea342453c8579198e337c6c88bfd046e196c2b78e7718221c1c74b8e210ac2229c3898801173231142888a19142a2eac63e866907f6261429084c50d1a313c0a7840508fa10246cc847f0cca37d4423882110b2133422e84390d6a3a3c5e78b3d1246159c5e48cf50c5a16bc20e8b7307b506b66f08df5035a323431782dc87d71c8c30786150b050f6e0cf8abe87b3009c5398801188a144424e8bab0e6628aa1ebcde11b321cd46d6880b0f8d0b7611b82011b22012c627847d0b96337c63e8cc70bea334467384091b321cd436d87c7104237a442c8c05099a117421c86b51d1e2f3c59e89231c16383419b887910e60ebc57587ee835b08fc2bc8cdf1c42342411b813f08b2047c6638baf008a196c0d481ad0ade31f41fd852119a2313c673847d0b96211c4108859099a117421c86b51d1e2f3c59e89230e6a2e7c5eb8b3f15d210ac13d82710b620b7414d43d18e66210420f43b194d62f0c538439982ca30120aacde11b321cd40aa4167982e10d45e4413994d60e6426e83b10ee6009c2718a7514da075c074813f14e208f4110870902ce1b9c6848d9117fa08dc5368c8f0dee1184276856f1b4a20ec6638a67189e20445c28cd10356137474b84e31cca38842bc838d0406035c3148c11027229b466381ab09ba1dcc27188bf0e0e34246c88bfd1bd237ac6f08a0110022f4466f8c7d14322854346851e82730f446198c7d1002378436d854510422cf42d684cd08ba10e435a8e8f0b1e39a43708cb3151e0f046fa813882cf29e450d8c3301a61d544d08c930796205c40c830b0646059c103438d991e0e321e8ce771cca01e4389874a876329ac1cc84dd1d2e2ac401384e314ea34246c88bfd046e29b464786f708c213b42b781d71cca388409f81ab14e2331c6688a67189e11f4608888906fe37d453c8e750b7a286c6198c7d100217d46f082030b961cd42038d990db6305c4108a8f04c6308c2e085bb0f1d0e7e2158cdc873329b4535813f04310e3663e85f4871329e473b857910b21112143cde909c9075e0138a75050e075c4ff84e309ba27a4330836083af075c538436b8fca0dac6238bc51bd22f242a2870f167a1b843fc436193fe27a432f85aa850f29b41438a71047a34246c88237191e1bdc23084ed0ade29d401389ff01d2068c710870713120e2427184dd13d23a5c32f86611756337c0258beb189e264423e8a6b03562abc1b08a6d004e29d44ff838909c627a426e86610cbe2eac5f5899115de134c264828714e208f411084bd01d2089c30389a107190d866638da50dce19b445f8b93134e20445c28b7d14f239dc28e8c7d023e1ec437685f51a6237842d785331872242c3008bc901ae1b6c6598de90fc615143708cab06c10e36536823d022629e408f89d30c76293c08e81a900e60b5c215827b04e216c414d875b05ba27021c4ca6d050e08621b5c7e5050a311c6f489231bfe2cf425783ea86c3310c257833286af183c3f041038206212a19cc9d302390c7e52283d885a3))) (q (q (ReplayFast.packedGroup 6 0x504170810f0592014404087ec828323941bf83750a8e0b8c46a81410671055e00c806704aa040a0a0c0491235040e5368027003229bc033865d148e29c4535892b14f203bc46c817513421c82057c65d148e29cc5008561159a209c40089e912860dd4543884511a901a659e80e9095e068c73182ac803329d40338185003100764238806803729cc40685611402229c12e865d0dfe1d54223880111c2141432489431512006c1e287930f3620fc2b9401b901a188c227401980ce291c00c806900ce009c0f68a6f05ba29ac53a801d14e2093453b8a1b104e29cc21489b104ba197437f84dd029a02d411c801b02c6312c3b9801f021a18342c18547015e141200ec25d0cba055a00cca7509ba29c403382dd00d2009c53789ab0ee6040c16e86e71b4a36445fe8237003218bc23084ed14d6331c5338833107601a46468c7d0bea07b45378cd1058a20445c28cdf004e019c53c814d047e29dc4d58c11016a089411684290ee6312c11c824d1cee097432e86ff1cca388400d801f021a2db40b48de119421c740fe801d0db6035c06388211bd21c1c309832b11de151437c8b3d0e1a2f3c1c486e1196602bc1ba89e917322dfc4fb85410d1a150c45984a30ae61d2455f41038cba29cc4538a010ac2209c4008a990f7e282441e8946815f02d4171854f0aaa235442f87c1010620a4505825b128d007e69d837905f6073c167401d982207b453b8a790af239dc16e8da51cca38840138d911bc21c7400f401980ce01a412e802703da29bc32e8a7514d6055c53b825d020629dc1c78429048629d432e80b505c60dd44f48497140229cc1778a7100f6047c0db801d003101a65368a6b00ce01a40338a47004e019c5378a6d14ea02bc53c82dd01de050450d88d90cdd050653c875514361bfc3b988d91342043c1858207130102be26e802700ce29ac53681ed14ee046c1c78a6f028229c405782e314da29dc523844b071e050c2148a750cba092c08f8abb0d5613a40288293021e29cc1ba82ef093601ec0db401f8db61b1c6fa801f044d0b7603381ed14de009c16e8a6b148e29d453b88011672339453c42dd85660dfc53982cf89ba02d42e842c599be339c65c844908c50ab673485f306660c6c32084cd1cee213a09bc58105f903461fd8cd119ce37d453a85310d8e248c7058e0d0e260ebc43982ad0db62ff40aa86c701a23212096ccdf17fa31f41fd8cd119ce29c45358b9f081204dc0a7812d0dc508d61bb823481e337d40788a7485272004523884c844f37d42988a7517fa05543638591053907f66088cdf17fa17d46638c3914e20d741bd41ed804e29d403382b114dd05d6087817482f737845fe8a8d0dc2382c7068337078232cc1d7817b151d019e0338a6e833f39a419a8e7b09760b14325843881f315146ff829281d32cf42578c430d22138c199406794d629d40338027101e29d403380f914e203a40cf88b50ee2162c2c382cf09c613741ba8a2b0cd2049c3a781330621067e52286c081d3019c53a819f01f21b9c6d28d091b222ff411b8a6d191e1bdc23084ed0ade20ec53c8a71035603a42bc8e7700ce1dc40138a751026162c2c382cf18220dd42718cc703162e641638a6719a2337c50c8a15031239946278ce71bea3a5c45f8707071a0b7440885c90d1a155c6f08c95170a035c36d8de90a8a37fc2398859099a117421c86b51d1e2f3c655818d0e02242a0cfca450d8104ce3cc857281f329ac013806714ea203c099819f14e2009c0338a751026226c0748a79189629143be888b06fe2f0c1a2834903fa03e4171866106de020c42887ed17d2012419c8a7281f3009c03380e9113629d40998a450efa067c5388813031216547328c7d1d2e08fc44588b7016a1c1c5fe83750cd2205416e8985095a28546f081ed0d1a089c64680f883fb226c1bf82e10a3a18540fe80510fda020419c82c9113e22044e5413394d629c416784dd01d229d403385870b16009c4098a71148a119c11f80b7033e2ff474b877d0e0e0dd463e8d270cd220547328985095a286450a81ed0d1a089c64682dd1bc203e6608814f07f6342466f80f919ce102411b8521189e36446cc847f040211f433281330db629e42bc8e771bea331c202839905a10b7640a889b0ac2143c1e8899e85a337a42a28dff08e62164266845d08721ad47478bcf1956327c7058e0d0e5e21bc43988790b5e190c23b422794f208fc027813f023e1164022839f0b11067e538802700ce29d45358171901e05c2079c62f01e5062626e8bc282733044011844c81ff2ff407f41338dce325203acb3d095e01d4320818881e7331c668407d833e0b7a033ca6b14e20b443b986e71b4a03a4013813911b229e42bc8e77119e399459d807d1c4234246c88bfd046e29d44778c111786137474b8c7d10721184276856f10760b7416886e71b4a34246c88bfd046e29d409c802700fa29c45e1883908c213b42b7883b18fa137474b84d3099202d4608877311de03a446c8a790af239dc4678e65167638840d582a3198e089c5338cd1189e20445c280670dce009c453871319be37d4423882110b2133422e84390d6a3a3c5e78b3d1246120c06b81370266067a033cde10e3a1f1c36d8de91042035c101814f184630841e080f300ce2cf46fa892285bb32342fa815b0dde313c4088b8505ba) (ReplayFast.packedGroup 6 0x29dc731810b1c4237d407c8de901ae304412b40f98db6208403b80f91bfe0ff419b8a8c82072f2460887f081b3156c3b987070512262425c8125147a240c34587b4819329dc731828912820392060c9a10ee6140c64440758ee602d4536813f0bda2b1c0e081bf1bc229cc68481bb10be20a40528a791cea1d544d0890d030e33c450d87d7157e337c710826319ce072c15b8b9f1bea031c49180d706d201d2052ca6d027e05743dc844b074e05bc06040a194da069c559408f8602156c3a240578fc60282026cc11086a323463e8a6b17fa05042e08164809339ec25482ca807f29ac01f8009038629c201fc04914ea29bc01f82b114ed01260248a75100229bc500803f159a158400481bb015e1c644ea895118e629c453c8a8705c6340c4e980830ca500fe6848d9117fa08dc0048a71198e196c2b78385009229bc0e18a01009a158445381bb14ea1c4c4008951143629e473b80571c42304401f8ddf097a157c4658a771cca190c2bc8ce51bea3a5c04785c1014a299c627847d0b96211c4108859099a03245378d91025a1cd2064c92301ca1b7a047c00914e2070c53a804914de28040dd880112a2286c53c8057007e12f453b8ce51d2e229c2b08df50af239944658ddf1822388473b8cdf0e2634246c88237198e196c2b78385009a2afc63e812d0b6a0fec6cc8c4f08fe11ec23e82db1092248c36380e518be239c0478196807f02d450d8a79095a20040e081bf131e2b1c0dd85130416317c48488e714ee0ce44e9803f0ca611ac0ec8c7080af070c50081bb1002254450d8a79038215842ee877d148a042c47188e514ee31fc42a883d10a22f6414c833905c2241a026c04914de00240dd8a710386280453a880112a2286c4958a7880930024026821314d637846848d91046e0324317846109da15bc0048cc714ce313c23e85cb19a2013456484e3020629bc0dd8a75051229dc02b817114f215e473b8e65191a3a5c0248e2118fa17d46fa8c1101fe075a024c009009a083c1058a711592138c0818a6f037629d41448a7700ae05c453c81c10bf629cc19c803f13a637846848d9117fa08dc064862f08c213b42b78cc714ce313c23e85cb19a206fc2bc8e771cca323438382051d2e1df41a08345102631f4608846b0bea01246fa842b01fe1fb46cc8735010607740ec81d119be1b6c1b789b319e60e9414181670cd2285450c89850d1a0b42064c04d00122b242718057020629bc53a817114d601340048ac909c629bc0dd8a75051229dc5388a73041629e408f8459175e06940278205008a083c26484d301b220945f2887103ba09c42d8827b019105c646c83ea8193032414d4057809a00241098de1046e29b464786f708c213b46c88d090ade00245388cc714ce313c23e85cb19a20134105888914f207040df804f1592138c10281031d2e29cc53781bb0992134c1bf898f14d631f40d585f50406366439a8a7502e20a243338e2110361e541ac8df5080e301466f8c39179207d42e2819880a7015c029415794f239dc2bc87c6809b0134538815714e6002410881bf03822d120abc04d030a29d2026c04d0012070c538404d94d637846848d91046e00245388cc70cb615bc1c281a3020629bc53981bf0382073c63e83fb14ce313c23e85cb02ae29d44078a790af239dc60880271cca0dfc5638e97131e02d40b189d306722bdc0268049007e21942f687ed0d3237d45f281d903a2337c096817302da33cc6cc87350eb2059c4858de90039073e4c78512809b070457b84590099068e5358a7114de29d40b8800914e606fc0e0898f0a25055e0048157056a0abc4be8a7082af055c2898a7282af29bc53b80090376042c53a414198fa30445fe8c8d086a04e43854103820600240e18a708207137408182b30a2629ca081ca75020629dc537880f14f233945354103820629d453780090376042e522828882071374159851314e5013608f85ed038206fc563804d12f9019e3138cb2804f233c18f401983561462004c0670012061453a400994ea009c00c8a6f0e0e019c32e86ff148e040c3b980090c26095412e89ab0afa0cac05a8a8711ca29c41ba8547130a1be42aa88d50e1a2f7c04180f513ee1ae207ac5430b861f3402885ea80132ff411b8a6d191e1bdc23084ed14de009c00c8067056229dc32e8a47020607a453c85791cee1b9c6d280af1cca388437f8e971b2229c466f804b106620ec00488e7150e2394535811b021629b40138067003229bc0818e2100122a1c53581ab148e29c432e823d11c623944738da50dce36445fe8237191e1bdc23084ed009620cc41d82b114ee07a453c85791cee02bc7328e970c360e2c63e854711aa17d46088083081a1af42758811095a03d42558b85104e220c6f083d70e3a0a74113818b09920c32085c6f9013e043c1ba854705c62354608808303161af425688271106378408585cb142200845868bd70d5e130c28a8cc7094a339c64283d6801336943738d9117fa08dc5368c8f0dee1184276804b106620ec53780270032019c1588a770cba291c0f48a790af239dc3b98e650e0e3a5c4f488bf140227dc5358c7d1bc206ac2fa85cb081a1c743e38de901ae00243468c110539040e0338a6f0032009c081837f015e0ac453b8a470d1229e44e986ff0cba184c05a8a7102ae2a1c37c8a6b1896)) (q (ReplayFast.packedGroup 6 0x158c2f087730e0e27fc144807700aa24a451e876f14d1026e732809b1d2e31f409683fb01ae299c6f48c4f0e3a1b6c3d985e906020b9204dc755143602d442f8829059e2f9c2a38620812b01dc08281bc803f06ec67881c1037e02d40a6885f049a17b44328829059e08b45f3853b06f2014403b8a7708520e3c1f7801f084205cc21d86990926036c4be4077943627fc1ab854712a1015e11b8cc7070a3784684803f00ae1c74627862f14cd015e73b805714ee15e4732801d1bc200fc3738da51a12364411b8cc70cb615bc41d85cb14ea29bc03b8a731cee015c53b8163007e007453a877311de26ac0048a71198e07040df80b514de053442f840108520e3c2f688651052323431784210c7e1c24668832d00ce1d344b28095102601d204aca771bc21b9c6d28d091b2208dc32d856f1076172c36d8e651cee38844108df518fa248c2fa809480ef3a5c63e83fb19a203245fe803f18fa0fec6688e971bc21b9c6d28d91046e196c2b7883b0b961b6c2bc81ab00ee26ac3b98b11148a1b042c3837518a60dc4312853e80ef388436380771bd2304406b82030136053a064cc8d0bea030471080771bd2035c60880fe818326ac3b988b516222914360858710ae0dd4629874f02661de204dc3c11bea248a04acb3d04062f3c06b8369071101d653b81bb16222914360858706ea176424d80010e9e298c1df897d052a05cc34c406794ee0e3c0df81c110be06ec2ad808f01d625f4260826b171a21d202bc237198e0e146f08d09007e015c38e8c4f0c5e299a02bca7514de00240dd8289147a042c71088cf131227fc00e803f13561dcc3838de10dce36946848d91046e29c4663865b0ade20ec2e580b50db601d453a8a6f001206ec144810b13fe00fc336801d0ee623bc4d58a71038206fc05a8a73029a217c12689730bda219441482cf18221c2411683791bea0fe402b840101b21d342ea82290d361554033823080af378401f86e71b4a34246c88bfd046e331c32d856f1076172c36d8a6f001206ec1448a3d02163884467898913fe1dcc47787071cc6280c0c98821056e04c42ad885912461a9c0928cdf18fa04b459e86cb080a035c5e7867f1bd2015a03ace97037a1a4c2aa881917ba30444a885ed025a285438480d70a122dc46f481b30f6a1514744890307fd019e29485d880af1f8c39786e1033d00766f0803f0dce36946848d91046e00245388cc70cb615bc41d85cb070a29b464786f714ce313c38e86db19a229bc56380b513a206ac53a81bb00ea3a5c04a800914de00fc53a8a71198e29b411b8c8f0dee33446f08d09070a299c627871d0dce36946c8865b0ade20ec2e586db00ea3a5c56380b513a206ec0c58cdf19ce00746788e2100ae15e403380c1025618b405d8b9f01ae37a42a28b3d013637d46ff40c1801206ec537803f14ea02d45388ac714da274400e8a731bc2342411b8cc7070a323c37b8a67189e1c743738da51b22196c2b7883b0b961b6c668807519be015c03389a103161dcc09f85ed018200240dd8a6f007e29d405a8a71158e29b44e8801d1bc2342411b8cc7070a323c37b8a67189e1c743738da51b22196c2b7883b0b961b6c668807519be015c033857919e23884673818b1d2e04a40988abf01762e7c06b8de90a8a2cf404d8df51bfd030628180c10f9a01fc028842b0bee04540d6409594f239d467888d91436388413183cb012a29dc7328cdf19ce032436d8de102520c040988abf173e035c6f482e48193030403f8c111276095c0aa40959342286c46c87070cda27fc1448c2500ce254451e81e3103205441918bb880cf268450d88d913fe03644a8881b00ce24b40f289da80cf26243b9850311d20e0c4864057801206ec6788e21007e23646638a6d17fa08dc64786f719a2339c74b8a6f035634246d28d9114ee398c1f089891042152c3538c1118fa095c28f80d71bea076a00ec00914e2331c5368237191e1bdc6688cdf19ce062c537803f14ea3784684838514ce313c38e86e71b4a364432d856f1076172c36d80751d2e06ec73b8057025618b405d8b9f01ae37a42a280c90af2007401f8de11a1208dc0048cc7070a29b464786f714ce313c38e8cd119ce18b45cf80d71bd2151474b86e71b4a364432d856f1076172c36d81ab14de06ec0858e2101d21b8463e8066803b39946fa801c80af39dc0048a71198e29b411b8c8f0dee334466f8ce7031629bc01f8a751bc234241c28a67189e1c743738da51b22196c2b7883b0b961b6c03a8e97158e02d44e881ab00ae39dc6f0803f0dce36946c88bfd046e331c32d856f1076172c36d8a6f001206ec0948131157e02ec3538b9f01ae37a42a280c901b202543f181031965015e07c857900ae29c46478a6d0356002466382370dee334401f8de11a120e145338c4f0e3a29bc53a86e71b4a364432d856f1076172c36d80751d2e062c66f8ce701f215e40dd810b1c4237d463e85f5040630e46cc8dad06d5015e02b8de901ae304412b40579cca39dc74b803f0ee629bc3838de10dce36946848d9117fa08dc0048cc70cb615bc41d85cb070a29b464786f714ce313c38e86db035606ec2a2807701ca388440986c11822162c2c38c7d06ea22fc4f38a19142a1a3428f805681f300fc5378de10dce36946848d91046e0024663865b0ade20ec2e58a750376) (ReplayFast.packedGroup 6 0x10a45368143134223642b18c9d081e10543e6849b0242108c2818a130339023e536811f0ee6023a045ca4703d101e602f89a114da00fc53a801d01160024537807901de1ddc02f87550dfe06ec29b87cd1176140c2ad850b148e158c08781e11451022e00e8a6f14da01e40778a6b007e29d400e805f0eaa29bc37f800903761f144d08537105202dc3b980b3148e05d44c0407980f229dc53a801d007e017c5368a7114de1bfc00481bb023e022c3bb824b14d6023e53b838f14da112c5d0842913420c940508051011e3022045c6d714d501e653a801d056229ba02fca710012070c02f406594e2070c004405f807e1dcc5388a7514de007437f80090376291c03c805f04ba26ac05a806514d60074004821300f229bc00e800900be291c53a80af14f20ac453b838f1742184c01f89ab062602d40458a7080cb17342be85850aaa206468181cd0a9e020c3e680650ec1022e53b838f13561bfc10681bf0382217c414842100ce1d8203eca6f003a002453a82b114e2084c53b8a790dae0aec15c897c80f30074523877314ea29bc37f80090376229c2b08acd1002304c500856d18e62cd45438507058201f202fca6b00be378400e8a6f14f229d41588a770af239dc01f86e71b4a364411b8a6d191e1bdc23084ed009620cc41d85cb03563a5c53a801d030a388453782b11cca291c63e85f5081a1c743e38de903fa035a02fca6b14f229b42258a6f14ea00741588a77071e378411b8c8f0dee11842768009037629c437f8a47047a047c2bc803f030a388473280af0ee639dc3738da51b2210a40d5814317420c94698828500a2023c28187cd129a25743b1849b01162f5c6638cd114ce31f441985f5107617fc2e58cb91022337c00c8c851b3236b40ef80c7173212b46aa805f0639015e2e7860c803f29b453c8747045d0076004801d038629c200cca6d191e006200ecd09007e1b9c6d28a6f001206ec6c88237003a08140ff820b09c629d426e8e97051229dc7328cc7070a196c2b7883b003e286c0b88cf1145a034c5368c8f070e38846f08a6b18fa26340d585f514ce33442e5887d0406313c06b86371bd2151459e8df5080e37fc2bc83d50775007e01f86e71b4a34246c88bfd046e00245388cc70cb615bc41d838514ea00742718a6f037613741448e6514ee1dcc74b84d3099229e473b8579003e229c389880118262cd466f8a6b18fa20e45338cd1189e20445c28c1100aa388402b88ef025a366406b84b110921d2c4108deb01e232cc2028bc90c5a0f6a02bcc11007e1b9c6d28d9117fa08dc32d856f107620445c28ce714de29b464781ab04ae37d46cc80d7108e12c4410815701e21db200fc03f0dce36946848d9117fa08dc0048cc70cb615bc41d838514ea00742718a6f037613741448e6514ee3a5c26984c91bc2172c608801f018238845358c7d07f6299c6688c4f0e3a1b6c0ab88211bd2035c07f80f1029d007e684801d09c629d401f84dd0012331c60886e71b4a36445fe82370cb615bc41d8de10b9629bc0dd828914ee29e42bc8e77070a39943b987071d2e082c0ff820514da323c37b8a6719a2313c38e86db14d631f41ea81ab0bea080c06b8de900f2151471084730d8221642c3858b19be13341ba845d13d222fc40a843913ee286435a868d1d1e121428f801f179d015663f86c0803f1f8c6fa818c803b342401f86e71b4a29bc00481bb1b2208dc00e88a70ac2280400f8a751002331c1c2865b0ade20ec02b805514d5015e74b87070182254463e8cdf1c42286450a8a1b07f6142453c8e7714ce04d46278a771cca20442bc8c11170a04b46cc80d70962034202ac009003a29d453781bb00aa0024537803f003a29d453881c1037e007c42f814d100228042b088a703761c1c3b989ab12a2286450a8509026a1f3453b805108520e3c210803b110209ac15e869912f9015653c88d9088d007e5358a6d0356007453a88010e2600fc3738da51a12364411b8c8f0dee1184276856f107629bc5008561114e00240dd87070ee625445388cdf0096331c50c8a1514362b1c0df81c1189e33442848a791cee204409a8b8514ee399463e84010af217d474b82031b32035c2588849016a27446088df501a2248c71080e517b626a445a882b06e90076535801d1bc200fc3738da51a12364411b800914e2331c32d856f1076172c1c281c1037e29d45398a6f03761dcc4d588ef00aa00746f0803f0dce36946848d91046e00245388cc70cb615bc41d85cb070a29d45398a6f0376015c6788c111c42007c74b8c7d07f6299c6688c4f0e3a1b6c04a8a771cca15e4410809b1bc200fc3738da51a1236445fe8237001229c4663865b0ade20ec2e58a73070a00745378a7500ae007c63e83fb14ce313c38e86db037633c471080951cca208453b857919a205c451e8e971822286c46c89ab0e0e06ac064862d0bc2276c49c89330d1a053c09180d71bd2151459e85ad099a11bc21c86b51d1e163c73486e119662f2461c8cde819300fc11b838518fa0fec5338c4f0e3a00240dd8cf11c4230443b988ef0dce36946c8865b0ade20ec2e58a6f056e37d4096892301ae2cf4143409b991a17d407f80d71bd2151459e85ad099a11bc21c86b51d1e163c734817b1bea37fa02aca791cea07542b18cf10bc2304471082b7013629e446c8c9d1356)))) (q (q (q (ReplayFast.packedGroup 6 0x31f41c3811f027e06ac15189f109ee012c2fa820103de331c2998df50e12313c1fe8c3909020094652884700ce1b94215811d003e0dcc47f827908a5019e5008e6310422164266845d08721ad47478bcf167a248c314843d179219cc322406194ea20044308661119e015202dc29f14f229c432681bb14da08f408f8459027e27c41be811303de264c464808d01260b640d4816f02da026413d80fd06ca0afa01ac01314ea22d44008b35006a1cdc63f871680ab1fec5154035919e0d3200cca79023e013c1d9806102ed004e0038a7914ea29cc00c8a7714de01ac01a88e719be0e3c74b8d09046e31f41fd846114d6331c5338c4f037226ac53885791cca378473b877300261c8406086691b4a1dd47108c110f4a172c03c403580ce23944718a6b00d626ac538801914ee29cc53a8a79000e1dcc02a807500fa00d415282a9023a0b8c047403594f229cc00c8a6f14e229ac03e8e971bc22ff463e83fb046e11846848007198e06e45338c4f14ee01d43ba85cb14ea23bc6d28e211822238c21b823f0af239941af8e771bea016c6f08bfd18fa0fec11b846114e629e40038a6b198e06e45338c4f0eea172c6d28c1114ee15e47328a751cee022c31b86db0f8e20846f48859087a133422e84390d6a3a3c5e78b3d124602ec01a81390d0e323417486250f99016e4bc87a514d21f341ba8b7d00a20b8c2aa808b0c6e1b6c3e388211bd2216421e84cd08ba10e435a8e8f179e2cf449180bb006a04e43438c8d00b6047c09f8c01023215940d0811d09820f1c1e6869e811f0dd442b87a514d1022e6638a6f025901f60038a77086e09cc05a835f09ba0a9c12682cd029a058c43283ef08422e9c249843a80eb02d44e980290ea21aa2033c00714f229d4539801914ee29bc0358cdf1a1208dc63e83fb08c229ac6638a67189e06e44d58a710af239946f08e770ee6004c6d287750b9601f43b9800714ee10dc31f89ab14de02d440988b501821374153814d031210842f680750e12019c4a3407d9c4201f405a835f09ba0a9c12682cd06a205340b1886507de1f444f4407d9d2e1c843348c110f4a01e609687cd0c6e18943e3804d0e55004e3b989ab016a0dfc4e98ce500521c84334811d0c2a183c3d3801305c60c4432a406b94e229e400c8a770af229bc7328de114e6342453a8e77000e08dc5368c8f017e1bdc74b85210402313c03c8a6b18fa10dc0c5892b035617d43ba85330b9618dc6fa86db00b2239c47188e50c7e242c491847310b2133422e84390d6a3a3c5e78b3d00aa388202cca7714da04645398c010982062c21b811f047e09cc1af8b990dca18fc0348497073627c40dd806b09d2016203ccd0914da08dc64786f70a42313c1008cdf003229dc53c8007017e3a5c53885791cca02d46f08a7314ea39dc40d88130d5238846d287750b9629ac63e818b035617d46638533187218dc6fa86db0f8e20846f48859087a13345e4845d178a1d7c21c406994da29cc53b827306be10dc0c58c0102321304201401994de29ac53a807905121984467836100f229c466f8e971bc2342453c823714da323c0c5892b03561bdc0258df5198e13141008c4f0eea172c63e801908f218dc36d8069058e29d2034ce211822369466f8a711bc22ff40348de9087a01f4242406999be29c46f08a751cee2ff42a28dff00d21b8454683c112162f14197407d876a2f2203cca7514de0a241a88a6a80cb206c4098a5480bf066c6924057800e1e9c24e40478162011a024ca77086e18fa01fc42b185d00966d2850c803b39a4024401b94da062c09d400994ee29b421b818b1661001e004801d042629c400481c3000e29d4537801d001206ec00d802504ba015c2a380f6804b00745378009037629d45388007003629b40458a1b0ee620c45238a6b04c628a438f823d0322043a00dc00714e229d4537801d0dfe00fc00481bb00361dcc3838a47004a097412a861313560cac2e6857d04222a1c2aa88191a06261437c8bdf0452020c38689f701e9009600e800714de00240dd80251bc2280454c4025846e29b464786f708c213b400e8007003629ac0d58a6f14f204bc0958a75056229dc56e8e65007e3a5c73b81851c4218b43738da51b22062c66380bb19a2299c419883b0b9631f42fa85ff19721c7436d86c71bea248a00dc01d14de001c00481bb003637845008a98803700745378007003600fc53a8025025e04ac56e89651cee0614710862d0dce36946c88237056239946088cdf08a2017c03e8a6a80bf323431780f30096339c4198cb910761c742e586db1042216463e81fd01ae37a42a28df514f2399473b8a75003a00fc0c28e21167a2f3c2228cc7000e18b45fe8dff099e32cc25183c11519009600e8a6f14ea0ac453b401b94da29c453a801d14f229ac53782b114ee1b5c15c80090896047c11e8325004a25f2003ca7114ea007401f8a6f0012017c00380650386006a032c05f000e0074351806514d6017c53a801d000e29bc12e8009037601e40ea854701ed01e612e813714ee10a40dd838f14ee286c4d88a4711b2184c51484f50bce030a003c05f14ea29bc00e86ff1436001c03c8a7103860022003ca7301da2b344068585000e141454b407994d61dcc00e8a6f14da00240dd803f0dfe29d4538805f0116286c03c8395148e08f404780ef14ee) (ReplayFast.packedGroup 6 0x27a415582c3020e009200eca75030a004a00dca6b14f229d400982b114ee19740038437003a29cc4008a0116da275453889b7033629b4538811f04961bfc32e818b02020f7c0fb801a803b001c1af8a6d180229d400982b114ee09cc21b8a470dfe197453c80b5027e090c0c583e5003a005c538811f023204744be84c100e6003411c843309d21afc215833d104e0e041e188e709362e7419383bd05ae05a42218328803b29d40c28013802629ba00cc8a10a81004e53580210032004c2718d0914ea39dc53c8007046e2cec5228e21006a32343178461003a15e45388bc3037e26f466381bb0372299c6688c4f0eea00945398ddf0e26200450089270b96337c6738df5108e00c453a80190026138c53880070042291400e8bc3037e26f401284bc806339940188a731786001c4de8437016a25c40a6838f08ca108413a82690bfa271c420883d001e22e2018ce970d8e248c31b8b9f0892304412b402593560d7c4bf814b001e00c43b987cd0fbe1a1a00eca7514ee12f46848237006a18bc2308a750032004c2718007004202d453b8a71198e299c6278da5003a32345e181bb18fa17d46688cdf19ce102465281b90eea009459d8927142a158452289bd06b606fc11f89ff1cc638844d58a3d146639dc53c897f0ba2052c0078df50702219410e822d009a0fe46cd843d0962128474b89710a121f3200ecbfd006a18bc11b84611a1229d400c801309c6001c01080b514ee29c466381b914ce313c3ba8cd1148a2f0c4de835b037606fc11f89ff1cc6323471089ab1676369473b8a7914e637841af897f105217442e583550296003c01886991bea0e0440d8865043a032c4f5822d1822308466f83f90d5e03fc23886370db620840278a451c4228f45198da512e21f343e4874910821a5c7068bc9124610f459e8de9179e0072027ce970942013421e403594ea02d40098a4509c629e40038243027e300410e88d313a221943ff822d006a10dc53889c7137a005c134839306b629cc5c588010ac226dc25e83c3009e0fba01aca750026138c5228a77006a12f2027c381048900d605a80071802005c4e38a70804308dc5368c8f0dee11840d5813f048629e40c580190026138c6848a751cee001c59d8a45016a08646008cc7043a27443ff81b90eea008438980e70202249c538810d095a271c08f881d038226f400b835b014a377c6fa8e970b96211c1ef8035086e1b94134842b19fa0f2446d862b08ae03ec13c801a806b08dc2308a67189e001c53b8e6307fa31f43598468804329b400984e3016a001c6008a4514e6005c4e38a70803b3a3c6ff801c8033004c2718d0914ea39dc53c8007046e29c466f802114ee39945378579148a388414f8cc70cae300c05a8513115e206c5398ddf0e26158450084df141229ac63e892b0052271c67283fb0c86025c74b8df50a4208046688019189e32342fa82030902172c42386c712461c0c0268d9a804329d400984e3148a001c14f8513097a29ba00eca8d0039007e05c83b6802729bc5358035004229d40098801166a014c471804f1c4229c466f8a79003e29dc2bc8e650e263424608805714ea00840298c11006a1dcc37387071356004c4008b3511c6013c71088e7016a36945388a79003e29dc2bc8e65140215843898d091cee001c11b8c01017e04646638e971bea20e409685210402313c41d8025108e208442c84cd08ba10e435a8e8f179e2cf449186371bbe01541718661023a296c4a8826706a6286450a87570e3608ea02bcc8d0c5e015c45388e714ee001c26e82a7029a119403e888080af3a5c63e85f502b6339c204862f0096313c6d28ca50dce08dc100883b004a337c5388e77198e01346cd80a9096215d202ac7731356023a010ca750026200459a803500a6238c0278e2111ce304466f8a6d17fa08dc64786f714e2331c6688ce71a1208040258c4f0eea001c53c801f14ee30046fa80bf1d2e04640d5818b1b4a15e47328a7500261c4c73b8257004a3294423882110b2133422e84390d6a3a3c5e78b3d124618dc3148ddf087a09cc02484c100aa008420980a30102070460d405599be29c459f82d70bca2f22029c01314ea29c44008b3514f2007c5008007173227a4622864d03760d44295803f182628aa022ca71023e300427b811c807f29c411f8a77086e29e4536818b023e300427b81ef0dca047421582690c5618d413c82d680330dfc05a8a79015a006201ac03511ce004c53a8a7114f2001c014823f06fe02d400f8a7719ca2004500804505c6198408e833912a226dc13e826915fa198449589ab140215844008007114e1dcc02b839d093a1e744bc886b108220f430b87d50cfa13f4028870901aa0ea4029803e808b004c53a8a71003e29dc01a8a79125626ac4718ce5000e200459a8375063214ac4bc804500ea015a027c897116a1e1c63f888a808b22d440f401994e208fc53c811f08b204fc02780450fa6006403f89b701ba06ec0388a0a806b29e453a801314e22004622892b003e29dc6728b350b26304c18c401f94d600d47108a750026200466f8a71140215843898d091cee29e411b8b3510c2233c59781bb0cc2193400f8a75002620045008007119e218402d835114ea20044308661166a14ac030401f9b4a1cdc29582d505c202d411f83511d2e01545368c8f0316)) (q (ReplayFast.packedGroup 6 0x26ba026c40d089232e2024cde113f901166fa8020808329bc32e86b6807f1154120837c8077132c0ca828e80633a443f4402b9d1e1fa2014ce970999008624c8530803b172c2984017988e37aa00ac4d90929004e0df8c4a8023004400b400d8cc20dba004c015001900160dc877480070014001801d14f20e8c53884a70056002453b81c307d900260028a710056070c5358bc3005600140018007003a27745388a7907460564535814d062e291453788cf0f0e166c30986ff0cba171c25989830e2a1c3453a881300520024009401d800a29e45388003007629c40158003000a001c4678a75003a008446781c30b3200c2010cc910eee071c52c8030803b001400182ed14e200ac53c800714da13e412581c3016a29ec0108a6b005629b405a8a71049629e400280030ee6291453789d113fe007446788c11026070c53d800706be0bb45a685f909f2062c09f8c7718020c5c0208aad0756222c04883e311221d1c62c85410fea1b3447e85b88043008435f83ad02a60e041bc8b1d00c615dc29e403b88b629da018cbc314d500ae26c8004805327d450a89f28043296c648401d913a261c3964003800a136453880050006070c5e18a6a800729d40018a6e803313c45448c60800729c400281c3000a29e45388003049629ec5398cc301060f1400c8a730e6e283437f88010cba1cf433d82d5027a1b440804019800a29e453b839114e2000c08f84a7049607bc27c800714d6300408d8c87086e0b2452d826904c218d416b818b000e29ac53c800314ee29c4002849f148e0332001ca71000a070c5358a6f0dfe29cc01f8019000a29e453884a714ee0e44500801d0202001c01082a7086e2db422f80b5100208fc0a6800308ca09a4015402194da29bc53985610c2600fc00c800514f229c42538a770722280400e8a47000e10dc5b6845f0dfe02d440089ab01ce040411f80290222049c47281e10556000c01582f700422ec437484fd069e2c82001ca730ac229c404082f909d62ec40fb800309f900a6538801914ee29e46258a730b42001c002823f14de1bfc00e81010d6e0e4421b8b6d08be29b405a84a7007e28044008029148e184c538800514f2001c171808105f214ac2c984eb0d7e17344eb86d50e3604f446b40298056296c00082f7005100ae53880b5023a2bdc154802b03ee07ac505811713c9007632e8a6e80330074539873714de283453686130dfe00c44008a470bde2f1c35d898713061e2c33d82d51512235437c88450e1a006432740318cba29ba00ec03f14f229cc00283a31002001c216801d054e29bc536865d14e61cdc50686130ac21bfc5238bc7029a108401d880504ea22ac2a6867b0d6e2a2401886f8807f1364002403189f621a441e88410f9500a654480218dfe29cc2b086850cee0f4c67083e6803b29ac00e800514f229c45398007053e008453b8a6f0052070c6258a01100213fc601865d07a5008625e8a6e803b136400240138c261bf44b6400594de29d40098005015d006e41e88410ae500160028a6a80131404448888a800b00240038a7500260ac453b8273000a10dc00d825511ce2a1c47188e514ea004c15880050cba29e412e854709a200c200dc01314ea0ac453b8a7114f2001c0c280748013137400d400594d629b400e8a770036138c0098a7514f2001c010800514e6209c25682a504260112002c007003a29dc13980210036004c37f865d14f200144738a71068e0d0c15282a90426047403d800d067a0022002c01b0042106c536801d14f2001c53b82730eee10dc27180130dfe197453a89e9093628044fd89f705862e74086810714e2047c11e835f06860aa452d86c900da0c9c171805d01020cf40f881e70f82096c36a86cd102e0e2c4bb8975051a269c2eb8a8510ee0b5c4598005052e0b7a010ca6d000e007453b84370036138c0098a7514f2014c536801b00261bfc32e8a71047a007453b8a79000e10dc53a803f11ce012401088010ac2280410a804c804329b400e8a79007e23940098a8711ce29d4538801b09c61bfc32e823d000e013c37c821300d2027c24b80211032151c29588a880a729cc400882716da27540cd86ff0cba29c411e8007027e219c109863112b5013e00388e7009223944718a6d14e230041af8a7704e6047c21b86ff0cba186c0a2838b0a8e0b8c2aa802f0786013424b8b9709820b240368267079a021a026ca71023e26dc33b8685021a0f7c02f403f94da001c00e8a7714f2004c53a8a7118020d7c139801b09c61bfc32e823d023e10dc4f4849b140227ec4fb82c3173a043408384c10d9201b4193833d0f8200fc0c28773117e013400e800714f2004c53a8a710036138c32e89e91402186430d854700b1013610b869d0e420d4c3d587ad1322269c2eb871b0b520c9420182d704a6033c44f800506622a1402e82970da213aa01fc0a10d5900865388a7913da26dc01f401d80260ac453a401b802629d405780130036184c53a82b114ee291c32e8a79000e29ac00e8021150e001c53c8a7500260ac4535865d148e29dc00d8613003a008447388e511c60d7c32b843704e6013440c844e809b13440184035907a21043e440318dfe19743098a470df21c3453889ab065602d453b8707089e1dcc2a1855511aa1f341e18bdf010618741fb830f01e900861af8657086e) (ReplayFast.packedGroup 6 0x217c1068a47037601844d5802110be29b430989ab148e0c4c055804501ee29e41c781850c7e0d8c11580ab1a8e25842e8802d141e03ac0658183174a0c0c062402194e6014c5008801104e27544a98021148e09bc4008a0106561dcc30989ab0db21c3437482290ab231cc53485290676150c3d0863c804307cc2948c73073a156442282290dba13ba003ca7514d600e460884cb191a29c4055824f00c200d45ac877314da31f464d8d0919be331c47b840908ea012c0028c4f0c2e018c0dd88ef009e01845358a71006a2d643b9803914da23bc6848c8d1822132c0258c4f1b4a02ac1278c7d1936337c66388f70812329423a80050c2e018c73286e705fe06fc0dd8363098237d45a6800714e229ac01c8a6d0156093c06040079c4201746c889bb0eba00840248821167a00c402c88d91436243449387d7157e001a027ca731bbe280440086370abe254456e8a1b1bea39dc6ef8a730e263994536804f0182388201aca75015600e453688c314e229ac115821f0c12291c0a6825500e200e46468c1114e229ac115821f015618240a68a6d006a31f464d80610d4629e42bc84cb00961ca46c888331b4a1b9c41d82551186052c0a38cdf06c613046fa8b4d198e23dc026881100ce01aa038ca7304de01ac036ca731402291c3b9857d1316261412a88e3065626ac38688690a860e745348c5280d7291c32e8a8703a501a64098ad504b1019e52387730afa262c4c2825511ca238c3518e7711de1b9c1588e65065619744d58da50e1a1ba403285290c3a17342a38ca309a2154461c8a85122e18b464289bb004a15fc710406593161dcc195865d13561f343d185430ce220642684035815600e453688c3135601845358a710456087c52383130c12051c0a68065029a00e4536832b148e29c411f89ab05c601bc5398a0110021c642b0826f104e31cc53c84e914d21e2c29484e7031e00d431982470eca22ac14540658d9e296c134877304aa0d9c20c857d11ca1f7c3d387ab14d217342a38555173620a434a826680c3018453a4063919e26ac606824f0d25018653b88cf14e229ac055803914da0ac41278b590c2e06c2027c2d3009d016e522880917310116409804480b339dc53c8a771cca15e45e7883680a71dcc01c8a6d11de26ac0558a730cc62804400836d0abe1c6c3a6404794e6057c500855f0a06251c3e685270a52198c30582d5180e0e0a022c81b122100ae2608ca8802f1e0c6598016805329e473b85790051007e64a801e804b1d74022804900b500460088a72803f01144fe854500b5005607080df036d004644986b0800f1b9c6f08c350641000e01584dd0056001c0018a75002a014c537880f0a59001e0298a75002a000c537880f000e00ac153801f11b2268401287551436004416780b502c21c6c03287ff173227ac4b88059000e00ac2138003071e2264210402594ee29c45358003002a29d40128a6d14de0ac44078053000e300402e4025802a29bc53a82b10006203c02980b5004a29aa00aca7114d6014c030802b03860e5c0018a750922286c003814d002a0e8415087551342018c3c3804705e6247440982630b7d018e0158053000e02d40be4015800e014c00a802b000e014c4ee8a6d00c20e5c139849100ce00ac003805313ba070c0314067862a000c4d88a750eaa286c3c388130b7e178449e88d9124901865388a6b0386018453b806394de29d4001842f17850186029800713ba00aa029ca6f00c229ac5398a01000629d450d802b06a2014a030ca6b14e229cc53a80b50056135c53780030e3231da02fccc719be23dc6d28a6f081226ec37389fc80a7000c1dc88d913d5002e236800a807700ec23640179bea005a024c9230a8a1c4c0244017802e15146ff84b6805729bc53a80530056017c30c861b15ce29342c6868080bf00ac0298a4d00061e1c649405380a629d4015800311b2286c32e8a470cde181452387731461014e53a802b0006001c05a84d900a629b4030835f05da105c48286bf0eee1c6c4d087550f92243402880ef14da29c411e811f14d6138402f406194ea00ac001871914e5014e001800709b200ac05a8053082e1ddc3098a471925014e015800314ea1c64539401981060062027c821009d00ae5388a75000600ac407899b14d500ae05a800300c22364015800706be29d45388053047a29ac09f8c0100ba138c61982f110321aa44d0877301a6324c2468b030f4a24343e68c890e3601440a4808100fe1e542ef830b054a2922030ca6b133629c202fca71047a04fc29c80070522070c001811f0bf20f742fb832505ce21c41e7826c80bb02d400889c680b7208459e802880b314940e54053800629c4535805314ea266c4074057803a0b4c39a8e0b1c1a0cdc2d98532804b266c001800700222f0c4e381bb037e26f41708077004a29da029c00314da29d402984d909c605c2029ca750056001c1af8a6b14e2014c32b8a6d000e2f0c02ac1bf137a0092029ca7714ea29ac5368a710056000c003805314d6266c5384053802202d45e189c703760b8403b4029979e16b4014402b94d600ac5398a010006236402984e30cf229d2029c8d914e22f0c0dd844714e900ae535899b14e100a6014802b100500c63bf8785005211bc0188438809f248c42c8b3d00522f3c0158788806300ac01885791cea))) (q (q (ReplayFast.packedGroup 6 0x11cc655802880031dcc01c8a6d14ea23bc6fa86131a12185c539800709b213745358a7909c626ac2468a7714e2004c66f822b18fa02ac6468181182201bc265803b1936331c02588f7000a313c20480091b2210dc139884306ce1f7c00f87cd0002003c08e40099bc218dc00e8a711cca29dc271805f001215146ff8e2108e60d04014803d017632aa00bc03914da001c27184dd09b229e45388a73004236444d5848d0ee629ac53b8de1191a1ca466f8e6518fa1b9c6d28a751bea23bc41c804b106620ec00b803301760b4c6088c9b198e23dc026871d124611cc0148b3d0182388200bca7306c629ac11580ab002e060c3738da5007229b400384e309ba136453c8a7114e600846c88c8d0e5226ac3908a751072012c419883b0ee637d4535848d14ee0c4c65b857918fa125c58781b7004630440608c9b1c4210340048cc70a6600d468440178dce369401c8a6d000e138c26e84d914f229c453980211b22323439489ab0e4229d441c804b106620ec3b9848d196e29ac53b83130c7e15ec4c588e318fa02ac00b8c1106920cfc64d8e21006200bc32e8d09189e00242628408805f13444f68a19005e26ac2848a68805f314c01f805116de177c04184f3005e13ba01fc5090f99005e3738da5007229b400384e309ba136453c8a7114e600846c88c8d0e5226ac53a8839009620cc41d8df514d6123453b87731bc2004c66f8e6518fa304411f806f1936009c26889ed143200fc1098d09198e313c02f805711ee1c742a28dff081211cc4dd8029002e32aa01fca790ee6001c26c84dd007229b453584e31356123453b8a71002629cc53a8721196e15ec0108df5191a364411f806f004e262c2bc822b015600c401f836314ee09ac17587670ad61d5c2848572807f2bdc1118cc7006900be2cf802e806b01140354031800e138c26e803914da26ac39088e30ee616942aa859d0fe6314a015c00709ba00e40608a6c804f00e453689ab000e138c26e8cb706c608ac0dd865d00320884170852915ee1304135856b050100864d5848d0ee629ac53b872111c615ec00987a514ea007e1b189ab091a29dc535877314d21f34629805105c6210c05382c90982097c2b586948033197c33083750b250046037811c801336944088a7914ee15e47328de11cee26ec373801e800f29c4535822b0032001c17b82f90156297a003ca75000e004453987190041001e53880190012001c0138a6a80130044539815f002229cc00380ab0012241453b873f1312233c29a84c7038900260108009007229b4309865d1961009e0e1823f0061004653880110032070c01080ab000e2c7c526803914da184c535822b0f7a29dc11988d9179a0acc0a68397036a285c11284890469004653c801908b629dc00c8363000e02ac01c8a6d00422c7c52688cf010a2c6a004c019000e29ac11580ab049229c4510837f0d8a051c53a84ff005629cc00487fd176e00d44824009807229b400c800714d600845108a7104561b140a384ff0ee6184c3748ba304921bac0e180ab14ea00ac013803113462c1c5398a010e2a2cdc4c2870d1316145c1ce8bf70a36286c1bf8943067a00244c7834b06da1bc42918010806b01244c740318466288411586c5028e13fc1bf8043125e02ac53c8ca7094e00fc1c88ce305ae122422080e30102297c2fd826480570bd43924027897a29da010ca710156006463b8a6a803329d401582b114ee009c1848007007229b4538892f00860b5c055827f0cba03dc53c802114e631bc1f98a4713aa238c59a823f1832097400c4021804229c2015ca71000e0dfc5358a21015629d413f8027061208ac01c8a6d125e010c10f89c70bda0b5c0dd81bf055e185c13b802b14e628044a884ad143629e429a842b072624541f489b3132207643f68051046218e410485610d05009e3b98a7114ea00845398a01000e29ac055803914da09fc01386130cba291c15880f71692213453b8a7911ce12b46728afd125e010c2158ce3132215ec4c686ff0ac210441e14027804229cc50080ab000e09fc01c8a6b045629b41bf821f104606ec157895106da178c2b08943108220f44d5867c8043001c535822b01560d8c53a827f004229dc013802114ee001c53a8a6b101e29e44e98a2100de07ea013c90505d60bbc57b85ed043603dc53c8013168900860038a7514d602ac158802116b20bfc0a38c78804329ac055803914da0ac41278026800f00e45368021000e29ac01a8a71174600c40208a72806b29ac1158007006a1b14538403594ea00d40558773007229b4010800714d605340a580468093027404080bc808f26ac52c88e3008d00d60038a6b045600d43628a70806b001c01c8a6d004229ac0a68a710063184c4d58031119e1a4a018ca7708b61a8c53c402194e202ac0038c7714d5001e53a803914da001c010861304aa291c024803914da00d40dd80070042095447188e50c2626ac3b9857b130a262c0188a6b00c229c46638c8d0d4629e42bc8df500aa3644022806a809329cc137806d00d501163738da504aa26ac41c804b0e5220cc41d8cdf11ee0cac30987730af6262c4c288e511c631f438686e91822019464d8529009a151c40884d10fee019a018c32b148e184c409806915aa134444786fa804329d401c8a6d015629ac53880070c26018c01a81bf0382) (ReplayFast.packedGroup 5 0xe453684e309ba001453b800114e229e453589d30011002e0008a7314f200e4536800709c6136426e8a75000a29dc4e98a6b14420044538400994420042002c59505121e043bd8b7c8003001c26c800109ba00e45368a6b09c626ac2468e6514ee1dcc3738da514ea37d440088ef1026205c40c8de11c42314c18c8857021229a441c89c90f4a1e8c00587f3000a00cc05d8009107211b45334009906620ec169882100522cf4491871d189e2a2468440058072323400384dd14da31f453a8001100229cc27188170ee6206451589ab18a629a418c8a6b091a29dc189885713c627346088c9b0f461fcc41c822b000a05e408680310b3e19da000c00709c613640008a01007229b43b98a751bea23bc60980090c2a0c645be855909a227b450c800f0dce369400384dd007229b463e8a910c26342441c8201107632340258c4f18260c642ac861516fa28045358a7909c626ac2468a7714e2004c66f8c111936331c47b8409194a29e400384dd09c6136401c8a6d1356123453b85791cca1b9c6d28e7701821c1c2848e21003e28ec012400f8c160e744318841107a15cc3ed870504510026000800709b229d42718a0100721374536800f0072323400384d909ba29b463e8a750ee626ac6088c9b14e208fc2718839009629ac2468a77062632dc4778a7900261ca466f86e71b4a02ac010806f1b2220cc41d8009006600b40fc84c10592331c13588f7009a204400a81c916ae014438d833f0501005653c863f1bea29d453b85791cca39dc27182d7172a34e40b583491942388461c861f004900263738da50072323400384d909ba29b453a84e3000220e4025872914f229c40108d91106620ec1b18c7d0ee626ac6088c9b14d6123453b8313196e337c11580ab000a05e466388f7009a20440048df514ea29e453b85791cca39dc27183491c4200944dd840916da3422004c015060e0c140044015800e138c01c8a6d1356136426e8a6b091a29dc189822b02f204341b180010ac21dcc2bd8a7100de08fc4c58985196e280453c8013004e15ac268868f13da2b0450c82510d16145c35087cd0ae620d4028875704ea1d9c212400f8ac21dcc4d5857b128605fc5348019003627b2004c015018900163738da50072012c3948a6d000e138c26e84d914f229c40108d91106620ec4d58a6b091a29dc6fa8a7519be15e47328e77042a34246278811198e23dc20489bb004a00ac7104001802e00e453686131a1237846468729000e137427184d9135612347328a7718fa29ac3b986e71b4a29d46fa88ef000200dc0198d91017615bc41d82d31822132c64d805f009637fc627871d1246)) (q (ReplayFast.packedGroup 3 0x236426e84e3007229b4619881710321dcc57a4001800229e400384d909ba138c01c8c8d14da29d46fa800514ee39940058a0110021c4c59a8a7119be1ca4608892f0086132c215804b0012377c2af8a6b18fa28845758c9b185a10341f888a70ac21c1c208849d0eca1ccc007837f09b229c42718801166a13740028a77068a0d2463f8553107a20fc02d8be9001a239c5be8319139606bc08e805101021fb2007ce21001e102468486130cba209c63789d50dfe01ac42283c310d20f144c689971891003e535822b09020b4c4108029167a248c39a8d91006e0a7c21b87a706ce14bc16c86170111002653a800709b2) (ReplayFast.packedGroup 0 0xa6f000629d400384d90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000000a000004010006000000000000000084000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000000a000004010006000000000000000084000000810000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000000a000004010006000000000000000084000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 86, 91, 157, 158, 172, 182, 205, 207, 235, 243] 0x808000000a000004010006000000000000000084000000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
