import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14c868)) (leaf 0x1d239c728c9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x129822))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1d239c728e3)) (.fork (leaf 0x1822f45d8b5) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc56891) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x122814)) (.fork (leaf 0x3b86f0cf1943184704e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1528f4)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xee1cc33857) (leaf 0xc0d7a2f2)) (.fork (leaf 0x19e324638c3) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0xbe16c2b853)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1422644b889) (leaf 0xdd5b324a)) (.fork (leaf 0x1fa3746689d) (leaf 0x150e9a28c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(low h 103 [101, 99, 111, 119, 71, 39] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 12 7 (by decide))⟩,⟨(up h 110 [102, 126, 78] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x14f8ee)) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xb7d68236)) (.fork (leaf 0x17e2dc5789f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x124818)) (.fork (leaf 0x3d06e0d51a43104a054) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1887092ac)) (leaf 0x85)) (.fork (leaf 0x1762b45582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x15226444809) (leaf 0xc7d8830e)) (.fork (leaf 0x3a06c0d019231862048) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da394568a5)) (.fork (leaf 0x1f22e45a899) (leaf 0x11562326a))) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0xe35bf24e)) (.fork (leaf 0x3d0760e51c431052064) (leaf 0x15a6ad292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(low h 106 [105, 110, 98, 122, 74, 42] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 61 6 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 6 6 (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 116, 36] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(inc h 14 5 (by decide))⟩,⟨(low h 114 [113, 118, 122, 98, 82, 50] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x168eca29a)) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844e899) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11a804)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16224447889) (leaf 0x123816)) (.fork (leaf 0x1e2344678cd) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1548f8)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722c454889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xc4581300)) (.fork (leaf 0x1a232463889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0xe05b924c)) (.fork (leaf 0x1ce394718c3) (leaf 0x1488e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 52 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(up h 104 [103, 102, 120] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 100 [99, 104, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 113 [114, 115, 97] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x173ee02a0)) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xbcd722e2)) (.fork (leaf 0x1ca334628c3) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d452895) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x12589a)) (.fork (leaf 0x1f23646a8c9) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2b5)) (leaf 0x6a054)) (.fork (leaf 0x1622bc558a7) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0xcbd9031e)) (.fork (leaf 0x1da374688cd) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1f62ec5583b) (leaf 0x13783e))) (.fork (.fork (leaf 0x2f05009d1342504601c) (leaf 0xe5dc4250)) (.fork (leaf 0x3d8770e81ce31853066) (leaf 0x15eeb6294))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 55 7 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(up h 108 [106, 100, 124] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(start h 2 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 7 7 (by decide))⟩,⟨(up h 102 [104, 110, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 15 3 (by decide))⟩,⟨(low h 115 [116, 119, 123, 99, 83, 51] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x165ec4298)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e891) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb1d5c2b6)) (.fork (leaf 0x17a2ec5689d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1322240c809)) (.fork (leaf 0x1822c457831) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0xd1d9c244)) (.fork (leaf 0x378680cf1943184704e) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1538f6)) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0xc2d7e23c)) (.fork (leaf 0x1ce33c638c3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1722644a889) (leaf 0xdf5b724c)) (.fork (leaf 0x1fe37c6789f) (leaf 0x15369f28e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 51 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 9 5 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 71, 39] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 111 [103, 127, 79] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x150870)) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xb9d6c236)) (.fork (leaf 0x1c634c61883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62dc59893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0xd8daa248)) (.fork (leaf 0x3d06e0d81aa34862054) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x18bf102ae)) (leaf 0x5702e)) (.fork (leaf 0x1da2b4558a5) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x13623445883) (leaf 0xc9d8c240)) (.fork (leaf 0x19a32c6284d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3705e09d1342504601c) (leaf 0xe45c124e)) (.fork (leaf 0x3d0760e81ca38862064) (leaf 0x15deb4294))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 11 5 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 122, 42] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 62 6 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 102 [101, 98, 38] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 14 7 (by decide))⟩,⟨(low h 114 [113, 116, 118, 122, 98, 50] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16bed029c)) (leaf 0x1ee3d479873)) (.fork (leaf 0x14e29451883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb5d64234)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xee15c1b817)) (.fork (leaf 0x1762d4598a3) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x16228448889) (leaf 0xd55a3246)) (.fork (leaf 0x1e635469893) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x184f022aa)) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18628c41803) (leaf 0xc658523e)) (.fork (leaf 0x1b232462889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45a8a9) (leaf 0x11462126a))) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x12781e)) (.fork (leaf 0x1e6394718a3) (leaf 0x157ea8290))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 53 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 10 5 (by decide))⟩,⟨(up h 105 [106, 121, 73] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 60 6 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 6 3 (by decide))⟩,⟨(up h 100 [98, 108, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 113 [114, 121, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x176ee65ca)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11d88a)) (.fork (leaf 0x1ca354648c5) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0xdc5b124a)) (.fork (leaf 0x1c23746689d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2bd)) (leaf 0x2402803004003004)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0xcdd94242)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1de39c678c7)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x13e26c4b88f) (leaf 0xe75c7250)) (.fork (leaf 0x3d8770e81ce38863066) (leaf 0x161ebc296))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 56 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 12 5 (by decide))⟩,⟨(up h 110 [112, 102, 78] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(start h 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 8 4 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 79 [77, 75, 71] (by decide)),(inc h 15 6 (by decide))⟩,⟨(low h 115 [116, 113, 119, 123, 99, 51] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x164ec2298)) (leaf 0x1d239c72869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x18620c21803)) (.fork (leaf 0x1822c4578a9) (leaf 0x131832))) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0xd0d9a244)) (.fork (leaf 0x3b86f0d019e3284704e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17aeee2a4)) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622a453889) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11e80c)) (.fork (leaf 0x1ce35c648c7) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x12681c)) (.fork (leaf 0x1c237c6789f) (leaf 0x1478de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 51 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 9 3 (by decide))⟩,⟨(low h 103 [104, 101, 111, 119, 71, 39] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 57 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(up h 111 [112, 103, 79] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x16fed829e)) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xb8d6a236)) (.fork (leaf 0x1a631461883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0xd7da8248)) (.fork (leaf 0x3d06e0d81aa3484a054) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x15787e)) (leaf 0x87)) (.fork (leaf 0x1762bc5588b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x120810)) (.fork (leaf 0x19e3346588b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62f45d89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1422744d895) (leaf 0xe3dc024e)) (.fork (leaf 0x3b0740e51c431052064) (leaf 0x15b6af292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 54 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 11 3 (by decide))⟩,⟨(low h 106 [105, 108, 110, 122, 74, 42] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 62 0 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 101 [102, 103, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 14 6 (by decide))⟩,⟨(low h 114 [113, 116, 118, 98, 82, 50] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14e86c)) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1822844e891) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb4d62234)) (.fork (leaf 0x1822fc5d89f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x132834))) (.fork (.fork (leaf 0x16224446889) (leaf 0xd45a1246)) (.fork (leaf 0x1a233c66851) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x181efc2a8)) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22e454889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11f80e)) (.fork (leaf 0x1d232463889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1358ba))) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0xe0dba24c)) (.fork (leaf 0x1ce39471863) (leaf 0x156ea6290))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 104 [103, 102, 40] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 59 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(up h 100 [99, 116, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 113 [114, 115, 49] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1518f2)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbdd742e6)) (.fork (leaf 0x1aa334648c5) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16a2744a815) (leaf 0xdbdb024a)) (.fork (leaf 0x1b23544c859) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2b9)) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x121892)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1da394668c5)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x14227c4d897) (leaf 0xe65c5388)) (.fork (leaf 0x3b8740e71c431853066) (leaf 0x14b866))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(inc h 12 4 (by decide))⟩,⟨(up h 108 [106, 76, 44] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(start h 4 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(prev h 15 4 (by decide))⟩,⟨(low h 115 [116, 113, 119, 99, 83, 51] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14d8ea)) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f89d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1822f45a89d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x19222424809)) (.fork (leaf 0x1622bc48831) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0xd259d338)) (.fork (leaf 0x1a233c668c9) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x17e6f52a6)) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722a452889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0xc357f2fc)) (.fork (leaf 0x1ce33c63847) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1722844c889) (leaf 0xdfdb824c)) (.fork (leaf 0x2023846f8a1) (leaf 0x1546a128e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 104 [103, 102, 100] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 58 7 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 99 [103, 115, 35] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 112 [111, 128, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x172ede2a0)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x12c828))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xbbd702de)) (.fork (leaf 0x1ca324628c3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16a2744c895) (leaf 0xd9dac248)) (.fork (leaf 0x1ee37c6b857) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x18ff1862e)) (leaf 0x5b036)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x13a2444688b) (leaf 0xcad8e240)) (.fork (leaf 0x1ba344668c5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62ec5989b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x128820)) (.fork (leaf 0x1ce31c53867) (leaf 0x15e6b5294))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 55 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 107 [111, 123, 43] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 63 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 102 [104, 98, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 15 0 (by decide))⟩,⟨(up h 115 [99, 83, 51] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x16ced229c)) (leaf 0x1f63dc79873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb6d66234)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a22c448889) (leaf 0xd5da4346)) (.fork (leaf 0x1e635c69893) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x15687c)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x15224444809) (leaf 0xc758723e)) (.fork (leaf 0x1d234464889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1762744d88b) (leaf 0xe2dbe24e)) (.fork (leaf 0x1e639c718a3) (leaf 0x1498e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 53 7 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 105 [107, 121, 73] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 6 5 (by decide))⟩,⟨(up h 100 [104, 116, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 113 [115, 121, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1776e75cc)) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbfd782ee)) (.fork (leaf 0x1aa33462845) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0xdcdb224a)) (.fork (leaf 0x1ba3546689d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x63e)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e2444788b) (leaf 0xced96242)) (.fork (leaf 0x370680cd1943104604c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x138840))) (.fork (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xe7dc8250)) (.fork (leaf 0x1e23a4738e5) (leaf 0x1626bd296))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 56 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(inc h 12 6 (by decide))⟩,⟨(up h 110 [106, 102, 78] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(finish h)⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 8 6 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 70, 38] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 15 7 (by decide))⟩,⟨(up h 116 [115, 114, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14c8e8)) (leaf 0x1d239c728a9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x122894)) (.fork (leaf 0x3b86f0d019e3184704e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17a6ed2a4)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xc157b2f4)) (.fork (leaf 0x1ce33c648c7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x110619268))) (.fork (.fork (leaf 0x1722644b889) (leaf 0xdd5b3364)) (.fork (leaf 0x1ba3344e85d) (leaf 0x14785e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(low h 103 [104, 99, 111, 119, 71, 39] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 57 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(prev h 12 7 (by decide))⟩,⟨(up h 110 [102, 78, 46] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x16f6d729e)) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xb8569236)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1422741081d)) (.fork (leaf 0x1e62d459893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x124898)) (.fork (leaf 0x3d06c0d51a43104a054) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x188f0a2ac)) (leaf 0x7)) (.fork (leaf 0x1762bc558a3) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19226444809) (leaf 0xc8589310)) (.fork (leaf 0x19e334658c3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722d44c839) (leaf 0x115623444))) (.fork (.fork (leaf 0x17627c4d81b) (leaf 0xe35bf37c)) (.fork (leaf 0x3d0740e51c431052064) (leaf 0x15aeae292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 54 5 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(low h 106 [105, 108, 98, 122, 74, 42] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 61 7 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 101 [102, 103, 97] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 77 [79, 93, 13] (by decide)),(prev h 14 5 (by decide))⟩,⟨(low h 114 [113, 116, 122, 98, 82, 50] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1696cb29a)) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844e899) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb4561234)) (.fork (leaf 0x17a2d44e83d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d459893) (leaf 0x107607262))) (.fork (.fork (leaf 0x14224446889) (leaf 0x123896)) (.fork (leaf 0x1a233c66891) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1816fb2a8)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xc4d82302)) (.fork (leaf 0x1b232463889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xea1642a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722dc5a899) (leaf 0x13583a))) (.fork (.fork (leaf 0x13e2744d893) (leaf 0xe05b9370)) (.fork (leaf 0x1ce394718a3) (leaf 0x1566a5290))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(up h 104 [103, 102, 72] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 59 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 100 [99, 108, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 113 [114, 115, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x151872)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xbd5732e4)) (.fork (leaf 0x1ca354628c3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0xdb5af24a)) (.fork (leaf 0x1b235464859) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2b7)) (leaf 0x79072)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x121812)) (.fork (leaf 0x1da3344684d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba354668c5)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1378be))) (.fork (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xe65c5250)) (.fork (leaf 0x3d8740e71c431853066) (leaf 0x15eeb656a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 12 3 (by decide))⟩,⟨(up h 108 [106, 100, 44] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(start h 3 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 102 [118, 70, 38] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 15 4 (by decide))⟩,⟨(low h 115 [116, 113, 123, 99, 83, 51] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x165ec4586)) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f89d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb255d2b8)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457891) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0xd1d9c336)) (.fork (leaf 0x3b86f0d019e3286304e) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x17def42a6)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622a452889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x102a03) (leaf 0xc357f23c)) (.fork (leaf 0x1ce35c678c7) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e440879)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b22644a889) (leaf 0xdf5b736c)) (.fork (leaf 0x1be33c4f85f) (leaf 0x153ea028e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 51 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 9 5 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 119, 39] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 58 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(inc h 5 4 (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(prev h 13 4 (by decide))⟩,⟨(up h 111 [103, 79, 47] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1508f0)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xba56d236)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0xd95ab248)) (.fork (leaf 0x3d06e0d81aa34862094) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x18c7112ae)) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0xca58d240)) (.fork (leaf 0x1da3346588d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762cc5583b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xe45c1380)) (.fork (leaf 0x3d0760e81ca388620a4) (leaf 0x15deb4566))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 7 (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 11 6 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 122, 74] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 62 7 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 102 [101, 118, 70] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 14 7 (by decide))⟩,⟨(low h 114 [113, 116, 118, 122, 98, 82] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16c6d129c)) (leaf 0x1f63d479873)) (.fork (leaf 0x1c629451883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb6565234)) (.fork (leaf 0x17e2ec5789f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a228448889) (leaf 0xd5da4246)) (.fork (leaf 0x1e635c698c3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1857032aa)) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15e2b45582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x13224444809) (leaf 0xc6d8623e)) (.fork (leaf 0x1b234464889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45a899) (leaf 0x114621440))) (.fork (.fork (leaf 0x1762744d893) (leaf 0xe25bd24e)) (.fork (leaf 0x1e639c718c3) (leaf 0x149862))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 53 6 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 105 [107, 97, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 60 7 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 6 4 (by decide))⟩,⟨(up h 100 [104, 108, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 14 3 (by decide))⟩,⟨(up h 113 [115, 121, 97] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1776e72a2)) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbf57723a)) (.fork (leaf 0x1ca354668c5) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0xdc5b1360)) (.fork (leaf 0x1fa3746a8cd) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2bf)) (leaf 0x640a813024043084)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0xce595242)) (.fork (leaf 0x3b0680cd1943104604c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1a233c668cb)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3785f09f1342584701e) (leaf 0xe75c738c)) (.fork (leaf 0x3d8770e81ce388630a6) (leaf 0x161ebc576))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 56 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(prev h 12 5 (by decide))⟩,⟨(up h 110 [106, 102, 126] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(start h 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 8 5 (by decide))⟩,⟨(low h 102 [101, 104, 98, 118, 70, 38] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 15 6 (by decide))⟩,⟨(low h 115 [116, 113, 119, 123, 99, 83] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1656c3298)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4e899) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x10215d) (leaf 0xb155b2b4)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12222408809)) (.fork (leaf 0x1622bc54831) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0xd159b244)) (.fork (leaf 0x3b8680cf1943184704e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x153876)) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722a453889) (leaf 0x12e82c))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11e88c)) (.fork (leaf 0x1ae33c638c3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1422644a889) (leaf 0xdedb624c)) (.fork (leaf 0x1be35c6789f) (leaf 0x152e9e28e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 51 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 9 4 (by decide))⟩,⟨(low h 103 [104, 101, 99, 119, 71, 39] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 111 [107, 103, 79] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1706d929e)) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb956b236)) (.fork (leaf 0x1a631c61883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x15a29416825)) (.fork (leaf 0x1e62dc598a3) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16a2744a893) (leaf 0xd85a9248)) (.fork (leaf 0x3706c0d51a43104a054) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1578fe)) (leaf 0x5602c)) (.fork (leaf 0x1762bc5582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x120890)) (.fork (leaf 0x19e3346584b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xe3dc037e)) (.fork (leaf 0x3d0760e81ca38852064) (leaf 0x14a864))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 54 7 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 97 [99, 105, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 11 4 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 74, 42] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 62 1 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 101 [102, 103, 37] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 14 6 (by decide))⟩,⟨(low h 114 [113, 116, 118, 122, 82, 50] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14e8ec)) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844e891) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb5563234)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d459833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a224446889) (leaf 0xd4da2246)) (.fork (leaf 0x1e6354698c3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x15587a)) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11f88e)) (.fork (leaf 0x1a232462889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc5a839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0xe0dba372)) (.fork (leaf 0x1e6394718c3) (leaf 0x1576a7290))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 10 4 (by decide))⟩,⟨(up h 105 [106, 97, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(up h 100 [98, 104, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 113 [114, 121, 97] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x176ee62a2)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11d80a)) (.fork (leaf 0x1ca334648c5) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0xbe15c27847)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0xdbdb035e)) (.fork (leaf 0x1c23746a8cd) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2bb)) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0xcd593242)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1be2844f897) (leaf 0xe6dc6250)) (.fork (leaf 0x3d8770e81ce38853066) (leaf 0x1616bb296))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 56 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(prev h 12 4 (by decide))⟩,⟨(up h 110 [112, 106, 102] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(start h 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 8 3 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 79 [80, 75, 111] (by decide)),(inc h 15 5 (by decide))⟩,⟨(low h 115 [116, 113, 119, 123, 83, 51] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1686c929a)) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4e821) (leaf 0x12a824))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb355f2bc)) (.fork (leaf 0x17a2d45689d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b448831) (leaf 0x106605262))) (.fork (.fork (leaf 0x14224447889) (leaf 0xd2d9e33a)) (.fork (leaf 0x1c2344678cd) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x154878)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xc3d802fe)) (.fork (leaf 0x19231c62889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b22844c889) (leaf 0xdfdb836e)) (.fork (leaf 0x1e639c728e3) (leaf 0x148860))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 52 5 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 104 [103, 102, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 100 [99, 98, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 113 [114, 115, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1736df2a0)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xbc5712e0)) (.fork (leaf 0x1aa334628c3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x12581a)) (.fork (leaf 0x1ee35c4b857) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2b3)) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x130830))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0xcb58f240)) (.fork (leaf 0x1a23346284d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1f62ec5589b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3705009d1342504601c) (leaf 0x1288a0)) (.fork (leaf 0x3d8770e71c431853066) (leaf 0x15e6b5568))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 55 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(up h 107 [123, 75, 43] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(start h 1 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 102 [104, 98, 38] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 15 1 (by decide))⟩,⟨(low h 115 [113, 119, 123, 99, 83, 51] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14f86e)) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12b826))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11b806)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762d459833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0xd65a5348)) (.fork (leaf 0x3d06e0d81aa3104a054) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1568fc)) (leaf 0x5)) (.fork (leaf 0x1762b45588b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19224444809) (leaf 0xc758730c)) (.fork (leaf 0x1d236464889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d454839) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17627c4d893) (leaf 0xe2dbe37a)) (.fork (leaf 0x3d0760e81ca31052064) (leaf 0x159eac292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 10 7 (by decide))⟩,⟨(low h 106 [108, 110, 98, 122, 74, 42] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 61 1 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 100 [108, 116, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(prev h 14 4 (by decide))⟩,⟨(low h 114 [116, 118, 122, 98, 82, 50] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x152874)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xc05792f0)) (.fork (leaf 0x1ca33462845) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0xba16c2a853)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x134838))) (.fork (.fork (leaf 0x13225c4a889) (leaf 0xdcdb2362)) (.fork (leaf 0x1ba3546685d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc568a9) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0xcf597242)) (.fork (leaf 0x3b06e0d019a3286204c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xe7dc838e)) (.fork (leaf 0x1f23a4738e5) (leaf 0x1626bd578))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(prev h 12 6 (by decide))⟩,⟨(up h 110 [106, 102, 46] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 8 7 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 38] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 15 7 (by decide))⟩,⟨(up h 116 [115, 114, 124] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x4f2505c215042e11f2504c40307fe0ff420089150422084c23e4a07900210144014a0587660ed448a4a0384e611a2500c1a903d127fe4238149109127f6237830908de09640eb831b139127ee0d7847093f319d434549f7836e0b1a4fac46f04b20bf24f9c3a908e127c61a58411136d27be1f984f907ed24ae414892b105527b63cd80e90f3927ae058813693d303c425f80ec93cf1dfc3c649298f9e24a43e849dd909627724f2c0bf01d9278e08b813293c30b2c23649df822a04d2496c92d10a92776496885291b70ffc1fe847c91eb23d446d49db8402134c10149d985a20b2a4ebc3f10a060fd24eac1d30349274e1e180ee93a30a6410e49cf86ee13ec1ba492d909e24b442849cd847a0fba4e5c2ad055624424e2c39d1389272617b84f105f9271e26080ee938b0e6c48849c3861e11aa4e0c8d311ce24524dfc27309d209d24dec38f072211f24ddc1e909ba079a4dcc46704da13a413548db91b624424dbc38309f60e024dac33b08660f824d9c46d054a114416149b188d208e413949af81ce039448949ad85b2269a4d5c38509f20e224d4c3db07ba24424d3c393071a24524d2c1130279268e08b81430265268607e80ef0192032c487499f828a04ca4cec0c7018a243a480c471074224041d2499b816e02cc4874999813e258a4cbc0bb0172243a4cac86d10f925664ac871293272564388499192b21c3a4c7c9590e19248e4918638931b248c31b498b924618d24c4c9230c65261e49186309287250c3154985928618a24c1c9430c4d26064a1862492ff250c3114935926a18324bec9350c1525ee49a860892f324d43034977926a18124bac9530bf925ce49085aa92e324842d4496f9242169a4b6c9210b4925ae4a68588928f251c2bc4969928e15da4a4c9490ad524f64a485689283156c4a0893d0a99259e4a0854892cb118c04a496381f203ba4b0c0c1121d257e119827a92bb0cdc200836092b71c841a6872292b31c2448e870a92af007c00e48af8b02160c49cc1b508d524ce0de802d08d924d6300891b0c05250e30f8621127f08fc234804b048211b249dc60f094e184249bc63b128b015402e846704b611a2491c62d124618ba4a8c5ef0bda128c2e24955808e17624a9c9530bd217644a58953129e24842f489550b3616ac2de8953124225342f489550bd617442e985c50b7216a44a88598929716bc25085b092ab17642c884970b25254e4a98955124216b44a7859f1296163c4a3857f128a24dc49d893f128624d4499887b10f2143a499c9330a3924d649a852a9287250c29a493f927e150a49dc93b0aa524de49b8562928b25142b849559242253c4a68947129217042e185b10b56166c2ce85930b1615e42b58955127a24e42a5854d0a8e14ec457853892ab156c0fc855692a724844a7894d0baa175c2e288ad0b7a16ac2ce89518b1216042498582915b17142d7849d0b6125064a08537122e14e24a0c9390a7524862d089210b45253e4a6894b0b1925364a6894f128224f449c855d0abe155c2a5854d0a8e14ec4568538929f25242b6494d928e15ea4a5c94b129225142b7494b928e15f24a4c565123e159a4a3c573123215d24a2c9371282158249bc93b126e154249dc93f1276150249fc943127e14ca4a1c943128a21e443b850c928b24cc28d4943926a14a24a0c937127a153a49bc93b126e14fa49dc93f127614c249fc93f128221dc43a850a928324cc28c493f926a149a49ec937127214f249bc93b126e14ba49dc93b127a21d44398508927b24cc28b493b926a149249cc9370a5a24e449d887110de141249dc9330a2524e649a8520926f24dc49c887310e2141a49cc9330a2924de291893588c6147a499c45f0a2124c600484cf001524be00484cd001524b600484cb001524ae00484c9001524a600484c50015249e00484b500152496002848d000d248e002848b000d24860028489000d247e0028487000d247600084850005246e00084830005246600084810005245e000847f00052456232846108f5244e231845f08f12446230846508ed243e22f846308e9243622d800a9217105c0054909879a002a483c35f000d24161ae800692070d6c003490186b2001a47fc357000d23f61aa800691f70d4c00348f986a2001a47bc34f000d23d6194800291e70c9c00148f1864a000a477c255000d23b6129800691d7094400348e9849e001a473c24d000d2396125800691c7092400348e1848e001a46fc245000d2376121800691b7086c00148d98432000a46bc1d1000d23560e7800691a7073400348d18396001a467c1c9000d23360e380069197071400348c98386001a463c1c1000d23160df80069187068c00148c18342000a45fc19d000d22f60cd80069177066400348b9832e001a45bc195000d22d60c980069167064400348b1831e001a457c169000522b60b380029157001c0b280049153001c0b18004914f001c0b08004914b001c0af80049147001c0ae80049143001c0ad8004913f000c0ac8000913b000c0ab80009137000c0aa80009133000c0a98000912f000c0a88000912b000c0a7800091270534004489182220022447c09900092236002801b000d222e0028019000d22260028017000d221e00080150005221600080130005220e000801100052206000800f000521fe000800d0005) (q (ReplayFast.packedGroup 6 0x1dfc3c74ad78ec21dc256ac7630ee12b4e3b1877295a329343a849598dc22562567c6e312b12b3635e86ce95971af4368497d8d261a9a529ca530d0525ee529868092df17744c34985930a25bc2db49858b66172a4cac8571329263642b885a95932b243354949959219a2529cac914a619b24c4c9890ca12b265648949131a26144bd897d0c352b264c48654958f2624329499590b22652496c84d125925ae41e896a94a320ec4b54a6b907229aa525c83714d524ae409892a92f320444bc4981901e26024c1c7c11305256e3df895a92531ef44948a4b0f9124a649487d4949b1c7c526498b8e3a262a4b8c71b12e1249e38c892692b31bbc4ac49938dda264a4c8c6eb1321263e374898e92cf1abc49ec69912d31a24457c67312ef197c4bfca470c95261e2f98a3c948f2924523898712fe184c2f88976948f291c31e4a498bb624de2d985c692db151c4b649318a8a25b24cac995126224dc4314931926221aa4cac995149224dc4304a49926221a2495c92b104e292440e492b925620c24bcc979104a292440d4979925620ba4c0c9811046292440c4981925620b24c1c98314961f324c1c9290fb1256e4ad8a4b0f95256e49487d6949f293c52587c6949f24a43e94a4d949a293c4ad872a949f293c39b4a4d949a1d0a4c5c98b1306256c3944983949e1cd24c5ca4d0e8125c64b8898b12b61c9a4c5ca4f0e6525c6526873e924f249c4b8895b0e4925c65278730924f293439e495992b2249c4b886fa924f249c38349939326262c4b886f89317249c38249919322262c4b886f69317249c381498f931e262c4b886f49317249c38049899312262c4bd8617130526265238640947b28f44c4898112f2185251eca470c7d25b64b68a3d115e25a449e896714a12b16116846a9587207c209882095830f6411282a115012afe029846e94c303ec238843314c12af61e580f29477247451d4abb923200bc012801c94132464014801c94170ff41ff8a0b141128060ed8a0095730f2c4f24ab7923227524aec92512b9268e4d18472956b17bc10785ec9567037c25c80e09563038c24a80dc955f11ac15f84d9057927264e4846e955b09dc2344aab84fa11a2554c13908e52a9e0998472954b04ec2394aa3859211b2550c2bb08d52a7e15c846a953b0b1c2364a9b858a11b254cc27908d12a5e13d8468952b24741954a9385f211ba548c2f508dd2a3e1d18470951b24740434a8b874a11c2544c91f033d2a1e06a8470950b035c2384a8392320072540c91b043929fe1368466925f24bc22e4a7d885611ca53dc42d08e529e617d846e94ef0adc2354a55826a11ca53ac9190349252e17e846e928f0bdc2374a6985e611ba4bdc97b14d217dc2f6820f0bdd29a653489470bb2252c4a385d914d229d452a85cb0b6625b451e88af12d224f452889670a8a123c2a3494b8b8a17244a58a5494eb16bc01985b094e711bc17a84eb05f129c601e803b121d29be18281b303d929b633782830ce1257e234827f12bd29465288558928f251c2f0496b92d62112535c96b108529a64a385e2915f22bc2c24a3d947a1652533c47106760efc1d04a6388d606c45314a6584ea11a2531c46b05a60aea530c47102020cec1d44a5f8eca02ac3b34a5d8d7e0b5c3604a5b851a01b448a8a59924a244a4b8c6f312e21bc252bc6cb0d9a1afc36086b509661ab24a0c765072a1d9a4bac93300522556161846c915b03b424d80f492430c6c179494f86060bd251cc9a7147224524a6c0ad01e5254e07984bb01d925c618f846f010a0c8c236497388d208f45014935922e05aa4a1c46b057e138c15d492388d610d449dc225056d294e529893b1246250c4be861d126a25cc4b88953129a253c49085fd0bda17fc2d788ad12aa16c42f781e50b0525562c4859d12aa16c42f781f50b2525562d585990b5216fc2e889550bc925c64b885b912ea25442e6497392ea25444b985d10bce254c2ff493b948e1912529c6590cae294c323893b0c91294e4be8619130a26344a4ca470c8525f64be8949128e179c52989730ba525262fd89470bc217642fc85ef094a17b24a3ca530b9e17344568a5592de16d2529c96f12e216ea4b7c96f14a629544a3894914a2250252ac8af0b0d294e51e859694a315540c68556924f1bf449386fe949f1cb4492872e949b1ce41b3873a94971f0c1e587c49493205c206881492d7210450b883e926f2174497885e92632194498886692e725c42df8973147a253c2cd497192e224dc457896a926f28f42cc4a47948e24dc23782610c75291e23380590c75291603d846c948711ac21a8a4184560ada51fc46d047a0c5c1644a3d8b2224cc2c949b388da08f418b89b294770244050808694730cd41bf4a3787760edc23e4a35942e106409d4a3385a60b444d34a31857a11aa4fdc0ff01f227ec0f64a2f83a607544884a2d88d610dc15c48dd88d6238446e82b8917f11a413b88df117e2452515c471144613fc1d34a2987ca13dc1f34a27919623540fe4a25943e0b6c4de4a23873e11c2510c2b508d5237e2348a0311be09da50fc2dd05c2269a50ec469064208dc5014961817a258250dc13708e525164a2826108dd286623488dd11ca09d250bc44508d528560ff88c71427082448a4a11823e047448748c783fe231c0fd4a0f874211c2506c13f022a) (ReplayFast.packedGroup 6 0x1d9425e876695e72bcc4984aa988e629542618aa897cb062c1c24be389da28825f0c6b50d8d2e66233817917312a662348233082229942758a9894af1b3452b86ab0d692f7e058814514192f7658683f697b71afc5d486c097b3009c5414bd7976a1fb2543c0df096e0372542c471150a12445434bd587f213941f94bd38056037a5e8c433079e2f325e7c305036607a25e6c3e309c20fa25e5c2a508a210ba5e4c43714ed2f1e499802b13652f164a0876a97870dfc45c890312292e3e5c7807108d92f06239806f133d2efe1de83c308e202b407a4bbd8cde19c4035806d12252eee01580da9427081c509496783fe136c1014ac7831607fa584c0af01262c224efc473027e277a527c99b16a52c760f0825f030e2c725bec469082226c45be89b695bf0ee41e0847c969f075c4a54ac395862d3a495cac312552e465c88ade926324c45c88a4e93032b0c4c04929972224a2562cac5158d263e5b0898e92e32d844b8496d958a25b44b386da93172d844c54ad196c22b424a4cac512912626562898895932b14564493d958a25b449e4a4792da2b145234bb992da2b144b386d692ef2b144b6897692ff2b144b6897e930f2b144b68986930b2b144b68984915f2b144b688af0d6d25f64bd897c94a32b0c5284979958625e2571c93115c52b864988ae092b72e444ad498397221ed44c14bb792621f825dac9310fc52ece0ed81dd12212ec61e0892e924324842374baf88e224445d2832f141d2eb60308063121d2eae52b86950d3d2ea617182df12292e9e235829105a6250a545c915161a0d0c1fa4a8f951e13cc5454ba5872e0e644884b7588662dd25d1c18b08220e024a6c0fb12992e862f7820f0bd92e7e2d781d90b612546238878313da25425cec3cf161a0f9a5cdc33912292e661878a7e972f25b4562897f13f225dc536865c94bf297c3ac87450e912a6e54d84ed12a9294e1b1836512212e3e14b846a972b027c07e89c7938e03c24bdcac512f62e5432d8b93171e294a5cac94914a52e4e54b864692631f6c1ea87dc958b183c562861092db25b40bd893097231ee41e187b6971f26245644b8d94da1922461c8c3118207ea558c08f01ca2ac247ec8fd07ed2e2e2358229153e23bc1f14b45841205d45a28b8989ae07aa5c3c20b041a11f2589c471067a06cc5074b819702135c5894b85922a060450a4b83840e06dc1004ab783722ada589c46b05a22c4a5c0c46b05a208a451849b988ce102c11589b896ff0c3418889bc91cf29dc4738aa0937f26fc2344b7d86922442470c8e114c923f647e83ee96f7028c5bcc10911592dde0d58a7696eb0f3c53e4b7388260e125b8c14302792dbe46488d303f9231613f8914919b233446281fc96db19bc0348670947b29b432e896892a31e1c3ca87a093ef11b44d38a3313ed26164c2895114792dae3a48758952f19bc032867091db11a411983f711da2a5a5b4c7e90fed22ce2348973047a22ca5b3c66f051a19c2467c6970d3d28163cd8a050f39235e46b88cf151523464f988d1141d2d96110891096c719bc143867096c31c5419f8716916722cc54b4b59859e2d625afc3cb03160e12597c46d05a22cba5aeca8112212d6e4748a3096b30b5423e4b578f2e1e8a5aac12d024d2d4e07d80ee96a31fe44034b4f94a225e44968a4b131a27744ca4b4d85a624525a5c69f0d692d261bc84f306f527c60c589f094eb069c53a4b4788da08c41688aa291c723bc4718aa291730ddc45c837e968b05d410481ee968711c419d8443141d2d061de817916792cfe10489c0967b06cc18781e8967705fc55688bb03fd2c5e5868b1693c3278423649fb81fa081c4fd49f5860627d259ccaa7028a11b259bc37106da0fa259ac035006e243a599c07500e62bf2598c46d15462a7411881b7134d2cbe11a8aa2965b24cc01381fa94d3099c0298a68965705c449a4b2984ca098c4884b0b9616099c2344b2780a2243a592c933005607ea591c32d06822a52590c10b006203da45fc381070a23e445f4b1f84be09744884b1d82e624d2580ca7116012c6e221833b07c52766236823513b12c6648a89a706860e2a58bc3e907ce0cdc58ac22912292c4e1148a9e96230cc454a4b0f88e206c455088d7151527860db82d313c2139c54e4b0d8802100c48a4b0b8956049a584c08915192c1e03a8073121d2c160458a8c960700fc580c10b01ed2bfe08183bf08e12bf605280a7121d2bee1eb83d912212be61eb834715292bde3d187a513da1e543c0878695eb11bc12c830314f1293e3ef87bb149d2bce3cf87ac95e31e143c94aef8ed21de2576c7470ead249e3a3875a931f263c4934aeb8d861b5a4b5c6c30db524de34d86b094931a6c35b497792ee1a2a4abc64d0ccd291e523866092d319343304967927a259c362493d915e24f435948af915e25a434e48af92ee22bc346497792fe25dc33b497f948e25fc3314997923222144cb8956948f261c523864e929f016c237804f00be253c2334a5b850e01ac52d49d184c60f4c48d8239044a27424eac39d034e246415181bb13a925be0a58106930b26144b74a3d930a177451e8a490be9261e4c28987126e177a495c92b12d529464958a5095d31ff44054ae78ffe2022572c7fd10112b8e3f287f295c31f943f84adf8f66260a56ec7990f512b6e3cc87a695b3))) (q (ReplayFast.packedGroup 6 0xdf246ec46b086e23741fb88e911de28b2615c473017e30aa458c8bb1162299264fcb871899327652e86ac945310041a183f8962b2c545144c9b82162f4a452c8ab114a22a45454c638d5a1b1c60d8c6317b530b60858c2c99332d843fc4ba386922e8a631cb6713f131e663c81e8978b2f146314c978eb2323a64aca7118ad324e36e899295270a441828a92992319e462f4c8f8ed6318a646c96913f1322e05f8b7896930ef45a44953821629c44a94c8994e22f62643c9f90d4125961a6896494070c6c5014c8593f224da4eec10b007e254a5c1c1b7170529ae53589dc99071d2c3ac4c818ed6318c3c34c6f886631ba570c8b315c127fe3ca892896a31b645fc4ae191da2b825ebcae517ae2d444ff4b49934e2d22512c33b0866234260bcc1708d1287e50f8a2498ff110421d847c93e70c6c49084ef128d30365ff88c695db2bb460648f791f623dc4f94a4188d6110c5204c4b8d7e312c3604c759176079a587cb0f122931de63b84c118e9305660a846c964302fc07e8b20944723fc511499f817e267a63ec46f185229ca63dc22b17c531ae2738c6a98e3196c638846898f322d40f6493b8366110c49d4c77878603ba638ca4718e131d61e180f0968706cc5a14c7387920f1446d4c7193f22e346234c6b914a22a46354b85914a2e1255bc1a9156d31be19d8a0e987f0ce461f4c6d850e0a3448a4b839152229c509820509aa2e0a635cb0d07f227bc1a18235122931a635f86c6955b22c445d8aac96932d240ba8a3898cf02b44cc4a2194322884470c8eb11c1235e48088d712292ebe1de8bae935b26b448a4c6585420a8c5d74aef88d2062c50e49d983722762561c38709aa0e2a595c18716552f9e1498ab69497292c4ee4b9f817e2dea623cc47173e2f9a5cbcc47173e2e5a4ffc9ff158530366068aee92db2e7c623896c95b3303456c49e7981a279a49ecb9f188e24f2523cb9f148d2ee65cf8c47177125de5cf8c4712ed26165cf898493f3311c4fc48af988e2e7c457497d988e25f24bdcc4712f61a4c354492d93fe24b24eec9ff13b9318e606877a98c3311c3484c5f988e1a3a62ecc0d0ef92d0e1de8b42935b0d0c58c84d5070d289651289ad13792a962398aa50962295262dc0ef093e03d24e0c90113812d361688b4c98b329c40764c578216279262acc2913e9314e21a846a98a3062c46388be92d725ac5fc493192621d524ffc9ff108e115442449ff93fe11b252bc6bb14ad313e0d68c49189b07b426881f096b723bc5ad4c4b85ae01fc23649c1856229bc0f488b513812d960b78b64989329dc4e08aa0988f1a145c78686975711b435686b917553116239813f016a2952621c473017e051461549df88e602d44ef4c2b88e630ac5534c35831630d2620cbd70ff130fe20083e8964f015c5934aeb95d6263a61ec401179930ee1a18386920b038424c80e291f323e44828bd498731afc03e86c097c301fc34a86c10d3e2f8261bc8fb120e2f5261ac3cb021210441a18bd5120a0e0a619c0cd01d925fe5cf85d9174225fa4c3cb9f130d300635086b518352e3e5c78c0108dd27ae0a289ea982b00ac60a4c3197f61d72617c471077a06cc5114c2d806203ca615c4c7143530a614c829b1221261e5d089869777051c5dd4c2781ce00845594a7388de0c145394c2588de0a745394bb797f21b1c36c495192a22eda4c8c4710366308a5fccbf91321263e5fc898e93272fe44c94acf97f22b3a4accbf912b1308e2388437141d2dce0968b7297db11ac0d98bec958308dc5604c2183ae0c1417f48cf8d96295c52e88ce983f11ac5198aae97532ea42354c1d8cde0a3c33848df88d2062c18d88de98371b2434a8936982709646098b0a98330fbc28083f096ab12a45aa4c1783060a045564c1581062912604c8971136095c11182371811304e095846698230a841518910959300ac08580da97f31b9c5fc86e495c72b8c5648c0f0cc92b26564867c981f19bc338865d095e196a606c77701861dd2605c1dd1655302657d8b5c96a702d45a94c0784560cec602c3df0a020f825aac11716a9300e1f184f507cd300614f846a97ff077c0f0891097db11ac21b830f05422fb2565c0ad02122b2a54bc64912ae119c33c867b152e196c4b44acb81362b2a5cdc46903162e6a565c0f901e92e6e234832112e52f4601c8b94973b10cc5868b9d17a2089c5cd4acd959a2b2c35f86c10d721ab425986aa949b28445534971886a0f825dac8db08fa10e41f1498393062ed24c8c99112e125264a4867c95c72b2433f4bb5976a2b8a5b0cbb50fdd262e4c58b61149a1d4a5fec98b0e9d2fee4c5874c97d701045f54bf9862611aa5f4c8a317d12c3e587846a97e70ef45f94b4f88de0c6c5a74b7596ea11ca5c0cb8108d52d7e0848b5e93eb27d42374b39853a11cc14f829116712be61cd8af8932f21fc4cb4b09813a04645844a8f951e11c2540c299044209745404bf7942e106c50d4957958a255a54dca9b08d92fd608c811b121d2fce0d98bee97e305d41be4a8d94222a325f7c33b08860eaa5f6c22114ed290e23581b3061e290a4adc7b112b5280e0c58a0297d7010c4874be9961a08a41f14ae191fa2452555c8bb11622aaa5f1c46b17c629da5c8cb9115c12f9e4bf897713f22a5c32d49298f422ede5db87af1251231614088c49263) (q (ReplayFast.packedGroup 6 0x2f2e2198bcb085e265c541844d088e24e4235892318de0c0451b48af921e22bc08f811d166a045419d8433026204bc5a98cd515fe03f453388d112722c9c48c8b9d14a62824233846d157e0a9c2288974973b0cec5ce4b27921e047c08e8b3516a6045419d8433025e335457f88d101fa2e7408e8b2708cd2e762058b9d139d235646a89171422243c08f811d166a04c4097811507aa0d94457809f141211b42288ce112c1235648b8a11121e047c08e8b35022a0cec219812f07aa24e400f846b14ce2fa4079810b11a9243e08f811d166a045419d8433026204bc1ea84250852107c5ca890f122e28444b0893918a62e2c46a81251929235608a846b180e119c55f8939025e2dec1b2833b08660f540c381e111aa049455c48d593560e3c4d388d5118e28ac18a831d166e0eec46d48d591aa232c6674961867610cc65e89611472061c504846d150624cc1b2833b157e0c640f08a9d165a081455e83c91212234c45c840916b211aa51cc467180e11aa487c115174a26d42338abf08d62744027846892eb2a0c504846d04760c644ba48af825e04c408f811d166a22bc08a890f08ce2afc0778aff01f631bc49c8a83126600a44d98a38979710cc5e5802908d9243e603846a915f047c08e8b35025e22bc08f811d121e245c08a8ba5136a2c9c23348af81de03f457f833b115e03ec57f8115067610cc4688b9d023a2c9c23348af86fa045457f80fb067610cc46883d508d62fa44d34b9d881605dc5ce4989879602a44db4949929219bc57189890c92191c256867091d311c41df8104917322e447449c18566270264ecc9d08d525b64b6897792ee22ba548ca9108dd32e64518cb8914b22ac452496190fe2582588c3d11621302e1328c0a995732ac2374991932211c251dc0c514752af61e18abc947b28f454b4889911622245de4b6f918e2dbc17282ed154126be4d789049823304453a81a703ee3132646c4a9024d28d64c78a3498e331c46464b5d845e087c5ae4a8987262a2253dc29d086a29ea5c0c46b086a2e02629c01f18a62bf45a98a7a99cf2d1448a4ce589a20dea53ec29d086a29f2546ca8d121d331e2398451198d240e47d890307052906520846a933b221c441899d028a036a4b3cbff12cd29ce23781d714e5338e029826708dd323632d846908ce191c5368c8c99c30a542354ccb869a0d2c06e4c198822306257ac46f053a2bd25e4cbc908d525c6115897094d3013c5348468948b0a744888afb044a2d7251dc11d1475233e34f8bab0d76233a49fc93f047a291263dc46b061e31ea587c1d901d922be4c38ac50cca324435088af161e11aa5b6c179081609ba51cc469009e119a474c3e107d223a451c4bf187262fc264ec93d19392ee63568bb894030ef45004aed8e8a2bb2588c34916212ef63378671177a119c536846916da332a580c0ad1601337e59a80fb015a03ba66ec451036e0b3266dc391081e0e1a66cc3bd02f2079a66bc3391879335659a80ee948306ac5204c078886301a669c9fb19a30f2c07a4c078816301a667c20309be07f2666c3bd02f2273a548c309152126d6205822307b226d2548cbb31521332e0338912999320344bc4a3d92ae324451e8c5e98b3043462c4b7981862de2659c6950d3e32cc2354be397c611aa47ec6c7132526365fd898c914b228c11488a4995b07746564aa389fa30ba464c76d18b9276e5758a5d08d52e1e5c389da92ab25544648aa295db1d544a08aec9193232447e4bd986860fea4b0c96117b1331e1528a7c91c7042c01880f291fb0fdc47e88e3122926461de89909827027c60949bb937605d44d64cb7996e11aa65cc9a71971331650b843715492f4e05f8bd299872bf459a8a08951f06e40fd49f1878e27c264ec96b193a25b24dec3071379302e0c48c0a97a7042c5e94a27944e23345474cc191c22a8a644c0a519122bf265fc9a7163206044d54cbd880e0ff41f44cbb97fa1d7255dc075157532e60c18386996f06cc18288e6996332c42344cb588d20c5c132818512e52d765948b5c97871034095812907d20f844748bc297a705145e94be383660c145f14cb394922c3a658cb291222062418b8972914b0a445a682c0932b08f447e492d925a2652635cc6b114932be2378291062e252a634cbeb1571283e0d48a0e98c7318c6344aad955a2452656c3bd02e22f3a49dc46b05320c1449d4cab860a2d3a56cc98512d126363ae8c1b8eda31825f0c745124e25046474c638d5a11b46318be11835262e4008405100531b63378c6d0ce1279608489e4938311c415789c096570d940ea8b2a9813227c1538c08959f2b3c4c5495992b2262a568cacf15a124b6496898c98bb317456c4ca998ba1e2a630cc5d0f1125264a48c6095c72b8c63049938dbe264a62fc67b18bd263e22a814908d9293652684729947328c2374c6f98de11c24f9c9f308dd2896512847093d727ac2394be9914e2fa2549ca9308dd2f9e0d38be696872d0c2384b1d86ca2c72652cca5131d2ee65dc898e994f0c5c14882fe985b02fc6164c018d8e25aa587cb0f18012fe605a896292db25b45fc49f993f22922652c69517712d1e5a389f6952f2a5c62f4a9383ae0c645494ca383ae27ca4eec0bf13b92c3e64e86c698cb11ac4808c6511ce2c3a5f0c9f9124a2f845de4ca1888629da516c335071a) (ReplayFast.packedGroup 6 0x32ca4c0c695190929fe53f84669607027c07c8b0294ff08ac53f4a7b88e60f3c53d4a6b94d620344c049d78daa02043694af986c62be2630c0bf01e92ad64da8a478cb611a42ec85c51742291c55a4a5f9836297c630494f8d6a2d425d3cba708d52a56237829d195524765758c4b19492c4658881d7066224741ed834906c62a542128429129e11aa588c91d00b611ba48ec469123a11bc2358b11053a1094539491d88d224744eb88f100ee01e45f58afd15722dfa478c3db16222fb447880c308e22834235897100a6119a4ebc14113ad2dfe0c58411069226da4e6c45113992f56237829d13e9275e23483490822275c1ed8b1106c623ac212841f08522b0c5ea89a707fe11ac5bf89429833114460c4b3f974224da550caa114ee2cfc6264af986622be2671cb35172925164a2805f08ce338c2344bdb83162f6c5634a1583ae2852637c3bd18dd2ad62ec8ab519213176464893118b9293e01a8a4e9137261c44d8648936b196c4da495998363184498c9310eb1303e2358471036610dc0ba817118c9283e2388399141d317e0378bde9923321c5c6895694ff119c2058a7e9583098c5604987930e324462f8c0f12d12d4634a8b5108d5233618d818b119929766428c0096a32edc5a88a5d0d5a32124d7ca17086a286a4c2c5d91742291a5c9cc9117262612445c109111602344d7490f88ce102c48748ab94b22eaa5b7c46f04ca27ca4dcc30f1371243e0b9890e9313062c4c44c7b88d606cc2218c7a975f2ebc2384985930a324462f8c0f15b126d6444866518be226c3248ad8954711c419d844315462d0a4bec97d136923b6476846898c31dbc6304ca98ede32a262ec76f18b92b4e3b68ca897fb2ff43af4bfb97f62b4a4c9c6c913252d463648b5092932524352497b929225ea571cae30d45296657186a494932b8c4bd4b97972e292249bcb97126d255e5cb86a0930f261c4ab4ac5930e2b124c2c98512ad2f2e0568bca92ef25dc52c48cd919a2dba4e0c2b11381308614c8c2098ab31542374c9d92ee32725d4c06f1751267e4cf847294f729ec23949a58162269254dc145153532e64508cb8956f0e6455b489787b2225a4c4c41313112c461b18b1098170d9460548a3914622aa5edc8c711bd231612c88c517b5331e1e78cc6921f119c181890e936b2b344da8958911326145624c4b9896222460e8c3897db2fb458f8a2f174a013c2348265165528be49d8bec936311a41318469063626c25f6cb1f00a611ba5e4c46b03662f2258fcb1f17da119a58fc467085210941cc8397163e2e941cc8a53072e28bc59e4b1f88de2c7c548493d927a276a59ec46702e610a427f83bd167a2f4451689c308d6287c0d981f311ce29dc4698c49169209a449a4b3d88ce0e5c1cc84ff08520ef4235830f03662cf45b28a76982f11a42088c1712be24524edc9db1771268604f89a0916b02fc5a98b3317952406085894c996311a42088cb098233044488496388de2ca46554b9b973611a2611c939003e308c23549e188da0a4418c89e09337221443f899b12c5306611e8c18910f221c440888508e628445834a4198522902610c263184129be5378bcf12020c1445a8c4891db23b459d8914956f0aa455b4bcb814a2bf459a801f141129f62278a7c9633269c4d5841103062c624e5c3cb01e924d60b6893497132e240f74ba9971e32ac23548ab91562ea255fc10b017a03b244dc4690cb629b444d49b5919e324a501ca0308d12d7650b8435155131c6638893695ab263c5fb4cd581f63352569cad315aa24c43ae4b9b88222e6a46ac3cb017e227a4cec10f005602444ce4969930e25a2452c3050366110c4524a1d84c62872564c0bf1591318e6318b5097e32fc41c9817511a9227e57e88ac913719946484a8f97fe2a3c4884897912e226c44f82ab16b924fe024893e91d7062c1e48415136d2c1e2398b07133d325e3aa8941192d26be05689ae970b22845c24bb18616115c5d84b8591462e12492ca1312492efe0518bbe93c7278c23949d7880608cc4eb48f9933e11ca61bc345186e23e44ae4925860a25aa53fca7f08cd25b61e78a28974f0c145d34bdb845609ba52cc695193930e661c8a5917b525ae0d68c4c9733102c1158b98934b04fc4d24cb3827e02c40a2813c977f04245df4a7f82f229fa51ecb970d2a24dc4c38a3d196611ac4b5896d18962f6c4928bbc955b042407a4a4188d60c0c52048df91be2ab2472c8e511d60b02457c91114a6302a52dc6710cde1afc3608c4b05c6296a46ac4f506f122f646381ff117a2452487c22b121d247e625891e934b05044d249e38282278a4fbc1230fe9244e01c8045168133665a0830f0366137466c49b988ce05e44dc491f94ba2f6c236891f1872244a597c9e1165e27dc4d64a1f88d610dc0d98aa0979b2f340278466953711b44c7823d1535250e0d6846b1286287c21f8409176125c62058970974f11ac0d68ba693cb028c4f24b5581462d5249ac17d1269243e2338b1f14fd24be1de843d08120c2c49749b188d2062c20889b0988f069c6264ce599ca0dfa638c98718e12e5e5cb8c4708cd32f608a833b07aa10cc65e811f026204740978b35121e2354457836715fa24645888911136a119c55f89cb1796107422c845712ea0cec2198cbd1272007c637846b12460edc11283011769)))) (q (q (ReplayFast.packedGroup 6 0xc1449280bf167211a44ef841b08b21094211841d116232cc2388991181e06cc1de8cad1792280419781e703d23194594891105ce2aaa4efc92508d2045405f8b39060a277c6218c2b13c62aa4238846d131e285c0d983bd195a298c5f18317147e2a6c20889c108d208f418b81db05de22cc57088f511ad270663c89c113d62552458c469022a02fc59c830508da0c5c45881d704ce337c4e448b19622302c4588469022a02fc59c8305134a11c40d983bd1792287c6078c651382079c1338aab176522c64aa81d7147e08f4208817503060b5416789ef116229944858adf17112d6e2358a6d139a2d6c2788b5515f229fa450c8a11152313a57cc9b915f22754029896294ff11ac536830514fe11a25adc46b14da2d545ad830513e229fc2344b5b96b623e42358b55154602d405189a3023e047462c4ce7914e339a4d1ca6d08d62d544e681d716b6229c55180b5134605144cf8bbf17ee0f545a28b23122a2c34486840709ea2f342348c3708a60ebc1d68449170d2d562358a6d060a2734492846916aa26ac4e88411143610740eb8b1112da22bc0d38a131899286e2358a6d124a26ac3fa8b55139a02fc5ad814517ee1e444cf8887143604745b88ab515922f4c0858a71111e259404b896f1126033c0698c891601224e0798893112223a255ac3d508d2104450389410eaa1714562889b14b229243f387450bb22ad45d08a570f562b4456b8b15060a25ac45381b3077a2f3c63c89bb06d62c5a58ac4710f0627b44f38695162a2e6c3568c710d6a264c4c6880d17ad2c56178880d0da62c545eb4b7183ae29b24d5ca6d08d624942348b551816273405f8b5b060a268c21281d7135602fc4d18c6f022e2dc4492846913722f4c08580cf01a603d40288c8893570c6c0c589d108222c4460889ab14292d562358a6d124a11a45aa8cdf128a2a525aac46b14da24942348b5b017e26e45aa8a070fea1d142e28ac511362964524894b11562b4405181d702122efc0a2865b0f221f9c4cf888707aa04745a089ed111a2a1c4ce8bbd0bb2261434a8c871742229c5918bfb081620343248c9d0e922ff462e8be09683075c32d83050b8a11c45a18b411866203432489d712d225625f0c745193a1d243d589e517ae275c49e8be092b31d142e28ac51136296452488ab15a2324c5fd86ad08d226e43f384710f0206cc4f387ab18b231e42ec8ab5140a1ad45eb8c6312b1252e2358a6d124a11a40eb830519be25146574b5b928a11ac536830516b611b4148892508d20c5c4a5892508d2014c4dc4b5b83ae29b2477c229180623bc5ad84d7153d2a6e54d8c2a94db29b42358945173129b6029846e994b2bac52d8ca493f327e45368a5b0c922e5a5f8c411163230ec55e8bf092d70e344d38a1312d52a260ba8a8898df11c40d98c6e95a7285c65b4c9f83ae327a555c8d915552d3611e83211699328e35a8c6293d7230447a499d81462f4c4ce888713d6033c58049cd88d627344dc805308d627344a28ca2939b11a402d846908d611bc1828a7e96472efc0a28b45135e2c5a4dcc9b908cd2e665cc846698df11c45f68c6e92ab11b418b823d082225525b6c27f044e09645b64b8383ae2e0a544c20915112e0e18c8b8295130604544497986ce03b259fc795128232025b0c5c516c12e3632d84690b8a19244b48b8c930b17144c24b8d990a2e3459f4b618bb22e84638492f88ae24ba5e2cbc50f0d282e11e8a0b13dd333619d840b19992cfe2e28b3e960702b45814999815a2662542c7eb150a281c5b0897895f72bec5914c5198a211a24d4c349135210444e64bf9813e2fe24dfc469047a10440c58321137d226e562889a975725245d54bb78f0226324a6c3cb12992e5e5cb8bb6962b324c4c64bd795b62d5c5c88bd6998702945998cc299bb2ba44bc4ae78eaa250456b497994a2201c496897914952d865b08ae6950b2d843fd4add8f2e2b72566c7970f4929265248acc92f725ec5664a5190662942525c8331495222e41a8a50921f20d45254bdb97b611a2462c3031189231e463846e981f13446074a4f910a293a637cc6f08e1225644a890e911b22344454c21863630825cbc957172d297e52f8c1a92af261c4ab4c978e8a325a511c3831206288a4ccc08113312c160408c1c957f029455f4cdf810227924d5c343136d25c61e7897106de0da44d5495d86860e344ae4c6197462ffa478c47101f602b408a813f17be23c40398c6119be2c1404580d915092d365a68cdc918f2ca4490498d8e8a1d544a0898c992f1d2464b490180622402669ccd3118d30fe2218c3f161a2c52492c30514fd229e0eb88a712492bde3c88af715a61e5a498c79115ba2b6c3cb89ed0f022562569cad3126232a261dc9a71876245260dc7551976306a543c02301ce2a1a547c319151d2f163a587591789228e36088a30d7d227e4a68035113d306e4a08c1a998f331c2394a7b88e6114453d4be18e8a2f844938ca897af256c41a8bd6938b11cc1e789c514f9307608480a313d132461828a7e93f327e45a84a7f928a013c53f4b938cca2e4a492c8a91249250e14e8472929f1ab44a74c87990e2602506c373179d323e6478ca893031ab435a89811325297e65d8a5e98972edc6258b5092b31d244ac494f990e253a5bfcc8713f12fce5d28bf292b32ff44ac48f19666) (q (ReplayFast.packedGroup 6 0x304c18d82fe96a32d4454cc05b08dd2d465cc846f017e2d4454c8acb13ca11c40208043142228ec2378a9913ca01045cc8aad07862b2c238843317da2c4c2354a3b978231ec2364b13962628ec5d64a99973211bc2348b51017e027c23589bf031611b403781451532319c07c899b18be010c4e5897114992a662358b5119b211c25a8c46f00a6119a5bfcb7f16a1323e3c889ed191d2ab605f8aac91cb239454c493f88d2280c5d4893e991f250456d4c838eaa320c6474bc58eaa2f12511c34314452766236829313b12ab604d8aac991f250464748bb9176081244cc899113a26a2527c87f149d22264da8889172533264038cc8911720344454a51901a2942495c80d125523264648adc93cf279c56e4adb91922b6a4abc95714ad277e4ef846e998702fc661489591322252567cacf15cd25f64be8ae693f31a542e28649130e1a7c23389f908d531d645b8c74941b2e641de8a0c93bf099c5a7499b8082266a584c06118ce2c245f54b99973211ac237892508d20c144ef8b8f128a2d3a5ccc05308d625145cc4b5d8f2227b45ab49378b8a17645d0893693bf277c5ae847313022ec4235847108660ef419d8a0f124a06cc656846915822eba5d8cb5d08e6277c5d88981199a0f3c228846b060a249453d846908b22b0411e8c191816282c1a48a451766311a666cccd139a277c582810b16da02b4235892516ba11cc23489811582302c21a82a508ce2e9c5c08bc7021602b44928469028e2eec64d80e913d12f1e5e38411198e26cc55988c101d22444529895d069232e448a49e9869a1044090895d13d224541b38cb8999b2c144e68ccd08cd2c164c089df16ba11cc0eb846b124a11a45608c0b160a0ef44528ab7174a2bec6734b0596da1e444f68b050eaa1d142e28ac5139a19244c38a59149217645d0895714ae2b444a08ad70f06279c56d89df08d6249432d8469114e25fc4c084670f562d7423983cf08a229ec11e841117360bc43698c93131a2d5c4ad89830d2a27e464b895117ea2bcc5788aed127a2d9c5868c6c95f724445298afa961b2c345ec4b0593be11ac5ae8473124a11a44c082a5160a099c6554bb1886210245d8498193be2d74239846b060a0a7421a892508d2302c4c0846d125e042c5ae847313be2db4235892508d2307440687550e8a171456289cd0c92261c52c8a4911562b444a08ad71816196c4b48435053a1e4423387ab015a1a5434f88fd015a11b4497802b0216277c5b6846b124a11a46058b5d08e62acc0748c2712762fca613cb6d0f2227b460e89410eaa1d142e28ac5139a19244c38a59149222ac5688ad713be11ac492865b12d224bc08580ad184e11b40a38ab1177a321c61888c915b61ab434a8c8500562acc0748bbb0d3e1ad45ae87ab0f0626345ab895b1306262c4fb895d182a247c3698c0115d6325c576895114d9262e4f68b6d0f2230742e289cd0c92261c56288ab13be11ac492865b12d224bc08580ad184e11b40a38ab1177a321c3c1898d16ae25043aa874514b229245688ad71862232456d87ab12b6260c35686950d3e1ad45ae8469101a119c4c58cdd12a2325c6318bdd0da523f63fa8a07079e274447e8c3112621ab434a869f0d6a11a41828a8b03ae00fc0c588a112f22fc44518b6314b924c64648749192e24c457b498188e22d340d98225056d23f635686b511fa296c4c04af795ee256c4c18cdd12a20ef40d98ba517de2dd4074898f19352a2e23484110da60c144a7867116ce2d8c4538b4f04e22a2a497c9df08d624942348c0b16ba11cc21a830503ae24bc4ef846b124a2d742398469183a2a845b689df08d6249423487450b8a273432486ad0cb617645d08a3d0e9230743aa8987158a22ac2338a470d6a1a545b089931862325c57b879113da250452c8a4915a22b5c4648adb0f56256c4c18a8500a61b4a497c471169a0ef4497833b036630841ec8897044a339c61784590762241c64f840707d52a860c581d718160a7418283bd125e06cc550893b174a2fbc1d888fb11d6327c2078cdb12060d8c6084a3d947a2d9c4bb4a858f0627b44ef8ba116ba2494234880d0d5a1e446518c9712a22a145798af1194a2bb260ec9df08d624942348b5d08e60a741828c1d0102099c5a74b6d93be2d745b68c0b138a11aa5b6c9cd08ce013c23449c593a22712666c10d014604b44f449cd93be27345ae847313fa333423880ad08d6075c1848b6d081605e445388c512d60cdc67289cf06ce02044e949cd93be11a4492846a94db2bc45798bf5901a2a124f4c9e9191a00ec01e8bf493bf277c2354cdd993233724fcc5c513f1329632d8ba10bb21714652869516c127e65d089f899471ab42e289870bb225fc4ab8ca2954306cc21b8aa097bb014c4dc4b4d88e22e945a14995847a11444ca8b4d17b9277e4ef89b900a611ba4efc46908de01740268b98983b04240518c1d01da030c5a14b4d852a2d325aecb5d13be11ac53689cd14aa249405f8b39188a106c22c8425084610744588bdf196e11c2622cc4515a611c252ac11516b92b4e5698a5496bb11ac53689df139a02fc5ae80bf08d629b4492846913be08a44e683d5022e100c1198c0315aa27ba5aecb5d16722a9c21188ee954f2ce44928469133e2a9c236898f05a228fa4efc46b14da27344ef8b5a99670ef463c49df822a) (ReplayFast.packedGroup 6 0x25142098c3511d9308e492846a941328a46318b4f067610cc46483cf17320d9c05280a3166602fc57e8b35162224645f6846f03ae282423589391846249414e8abd08d2231c4668b190822107446e4a2998c62d3c19d8bed145202fc0288afd15760ef46114a29969e00c462b4c2d98c632f45a7488988d6318c5cc846f03ae249414e846911122c4444a831b185a10745344c2d911223244928469169e03ec6168b9908de318c588889503ae02d41e78a290796014444f4a29924a11a42088a29063625145ed4889973e2d3a631cc63124a11aa631cb4f173e232423484110cb6318c3248467169e11c405a88810f061eac1e78a0717321b4c23787f50eaa2c444448471016a2d3c07d88e2911317644da888915b2220c4a48b29123223c450887e7182611ac34a8745119e25044f88c93159e30c44c68b9116ba2b944ad8c8119322dac4ff8b7f16962d9c4ca488388d22e6423788c908220f3c0eb8883169e318c2338471016a0f2c028889e9107220c5148421083a2482441c46906362f6a440c88111063352631cb9918c624942354c6388de075c234831b17aa11aa66ac0a719a93206238878316ba320463148c991922d3c0518c8a9193232464881d708dd23264648469192211bc235829d154622144fa846715b62ccc6378051179531be637846a910b324418d846e90ff2d3c43f8885006a2682464c92508d52b6e08b8467009e2a8c646841315b623241e580bf11592326234818b07da26da56dc117173211bc56d8413191a119c4648469163a2c44235846f06362bd462a842315022ffa464c92508d52b6e5cc846f15b624942354adb928a280a618c9410eaa1d143c88c3115b623244f68bb6973326e42354b3191c22cc2551cacb08d532464dc846a96f702b45bd489b959611aa492c9b9124a11ba5a7c46b15972b2c5a7846e95972b2c44d8c9113e211a2565cacb1546226a565cacb1731318e4ad89ff19312d2e35687551696318c5b58b4c967f2d7459f4c99993233245b4892b100a29ac4964b3f96d62cfa65fc18b082232fc5d18c0c912b119c4e88895148126e602d8053137211a2520ca4112212cfe3c88781167e2b324ffc79113da27fa5a6c94119012d3e5a78b4d15962e625a7c05b08d227c444d4b4d91362a8c2354c0b98162d3244dcb9911362b2c5a7847108ce3364235489b969e11ac233889b08e62ab4237892513fa11a2556caad169e119c02d89be955b2d3c3238aad08ce2e644cc8b03169e2e64556846b08ce244c6334b038f0611ac23685c517322c0c4bf8695130e1ab45a586d518962b1457188cf1926306c5ae897d0eaa32ec64787ab12b6260c5d089370bb227b43c88ae912521e545e2891d00b6196a574c89b17322ba458487f4955b2d3c233846b19b211c25a7c46b113611cc029846f124a0c1414e846904ce2d3a574cc9915d229444968a4b140e3322620c95b1882332244dcb9911362b2c2388aad077e027c05f8109161e2d4423581b313ca11bc1828c7918ee0f5408a89fb141a30fa63bc46b16a2226c4f2846f124a11a405f8c7693cb2e6456589e5013e02fc0848b0f08e22ab41df8a6f0082010c5088bc108da014c63d846694df11c423581b30836109c2128a6f148625ea537ca6f08dd25ee02984669137226c4bd892508d525ee44d805b08dd25264a4897a911322244a4489b913611ac187846908222d445cc809f15322fac0eb825913ba32bc23681451752315c015893e97d7226c54c846b017e2e6423789bf08da221c5e0811d17d62fe466c8470975311ac2348259061e02fc5cc81d7195e11b40a28411013e31dc0c5831b17520f5408a8cd3182e2fdc1a18cd7187a11c447f80f919a20e0a54cca9913be014c2374a9988d626e4234489b913611ac4928a9891372e64233889b16a2277c2e28ac50c92261c52c8695119e27743698c9312fa11ac18280bf03ae196c4b4846908221d5404f87ab0f222e8418d818b18ee0f5408e811f022e045464a87f50fce17646698a0713f232ec5108c8f17222b94445892d121e3324620895b16ba320c49e8a5b18da2bac63586ad1719288623486490b8a196c4b489f9140e062c562898714b21a544678c9312fa1044235875508e21e040d984431442297c4f38b9115ca222c496890f199231044ad8b57140a2a241de8c7498ef0c145cc8b3918262d3a4eec46b060a02fc5cc81d708d2027c4ee899905e20ba40c58b9b19a611b40a2888717522f045fb811d18ed277e235830508d20a7402989de9137119c029846e96a32d4444d892508d5226e2348b511136096418480bf1732075c04f846b082228ec65383d5023a047c08a831b08da254c4a3806f028a266463489af08e2335c5ed489b96a2226c2358cdf08d2075c4a289f2913711a405f8b9916a2075c04f846b0822062c44d899901f22dbc07a8c7d07960d244db489b96a211ac1828b99017e027c2348a3b0636075c08e811f192a062c66985c5158a226c52c86490bb22e844ab8115140e1f9c08b87f507aa1d542338a490f561e4423887810366110c63b86d3152630945b78c93194631f45678a5f0666279c5f48b9115ca222c496890f199231044ad8b571966281263bc46b08e206cc234818b060a10445cc81d7013e2fac6348c77170a2b1c51188df122a0bac4724a3b860a02fc5cc81d71672))) (q (q (ReplayFast.packedGroup 5 0x494583488196a611c44408c911826249423489b908de2ca44dc846f124a11a44a18caa91032d0c5a9c9b908de2d4c4a1892508d225146554b53816a2b2c07d89b908de24942348b5308da0c5c1488881047a24040c589e11362299465a83cb129a0f2444f80f510fe047c1b389d919620d245618cb91466269c5978a19050a28d422589bd146127664dc846f124a11a42368317047a062c53289e113b206e445d8c3a996b26e42378925196a26c4234818b136e0d245474881924a10442344b5396a602d45658881137211bc49284690822062c18d8145110e227c45a83cb01d600d44db8b2514220d346658aa501a22a325a9c0b5159603ec4dc846f124a11a40f18b5301e60d9c1e589d1137211bc4928c6108d130c63aa874518622cfc5c88ae5188224b2661c88719862d3a59ccb39137211ba496c92d111629424b1c9b912c532ae4dc8caa925b24b45258cbd121d271e65e89c69817302c239488b997a222a443ccbd110d2c1e65e8b0693c732f44f14aa5997a2a92609c39908e532461cb8472938f271c234892508d5271e4e38c9108de304c4cf846d1736249423549c788e6027c07e811d023e2cd44e3487f83c601142374cbd997a24942354cbd997a21fc6048467013e2a8c5cc846f00a22c845cf8b9519c6078c08e88d518a2323265ec469082232f41b38469173211bc5518a4f08e22e7c19d843317da28242368317054a11441de8a25031633044d3838706fa23dc48a88b7047a2992660c46908da08c46604cbd973211bc2348c0908ce2a8c5278471197a2e7c2198bed141211b418b82a508a2323420980bf115a0f2c08589890316289c50e8a5308d20c5c23884330316289c646841306760f0c53088f712ce0f5c1b18bc3161622fa529c0ef03c607ec0dc8a5317ca2cc44d3496788d2062c50e8317151e259c13288de943b28742344a4f95462e642378c0908ce03ec05a8881149e028c5888a0908da2e64539842515fa28242368469173211bc152891912c611aa57ecafd123611ac5f3846f115e11a2527cb53149e22b462d81e314220f2c6468b9f18a3104c504846d08d22e642378317031607ec0dc8c51031628242368317054a114444c836308d62d1c5b94c51965231445778a5294e728242368b9908d211bc1528a7308d530265cc846908de28242368317154630245cf8bd516222ffa5eacbd508d52826504892508d528265a78a0918c62e642378469173e2c4444a846a941301445048c23119210742108b9908de075c18d8a689847308c23448c9969e02fc45683cb119228a4616888918c610cc5f683cf173211bc0eb8c8d184611a418d818b144e) (ReplayFast.packedGroup 4 0x26d64928469082226d44928469137211bc440831b03162b2c50c8cc5023a047c59a89b1197e049455c4cc5910226d405f8b5308e22b2c6628b5f115a029c0528b07143a0d245c14a1d924a26e42378469031611b450e8bff13b232c25c1c0bf159622044da8b5308e233145af88ad1372249405380a5160e11b4234846f0636062c50c83871706269a5afc92508d226e4237831b031628645a983cb16be26dc1c688bd134e077c51388f316522ffc46c8a02936b02fc3d589250cb622042ec89b5129211a44dc846f06362d4c3c084710da62b2c4f889b111c22e3c1488b39138e278c5d583d5022a301c3fa8c93159e1f9c58d8649131a110c19d8a071862100c56c8c05129e32fc204866f0ce20a2463948e1937211bc18289b908de220449289b108d2104418d818b16a611c447080bf16a611c44dc846f15960f2c1e283c9115a2e6c4f08cc3127232824f0c46d13c2249423489b908de0c6c208818b047a29945a98471155e307c16882cf135a0e1c145834918fe2ddc5944b9b817e249423489b908de0c6c5cd8a7908da2ccc661814512722fdc53b48e1997e23845574cc5967226e4237892508d20acc6628a35147d301e08a8c0691032494234818b110224942348411137211bc62b846d062e25144b94c57959600c462b80a7157e)) (q (ReplayFast.packedGroup 2 0x226c5bd846b01462de45a14b7b96f6226a4dac9b511022d4c2388363137211bc1b28c29124a11a45658c1312c52b2e5a98b4291032d4c44089b506ce2b2c05f88ad07962d0c1b2892508d2062c1b189b908de0c6c4618b2916f926d64dc846f136a250c4928469195626d449289b908de11a41318b531815) (ReplayFast.packedGroup 0 0x46b136a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00400a00000000000a000000004000800088000000010080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00400a00000000000a000000004000800088000000010080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00400a00000000000a000000004000800088000000010080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 87, 91, 107, 122, 157, 159, 205, 207, 218, 229, 231, 234] 0x4a00400a00000000000a000000004000800088000000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
