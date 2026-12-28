import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21642a849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820c416829) (leaf 0x6a054)) (.fork (leaf 0x13a2444688b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e639c718a3)) (.fork (leaf 0xda1ac3282d) (leaf 0x125643274))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbcd722e2)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe619c31823) (leaf 0x133836))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb215c2a853)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c4778d1)) (.fork (leaf 0xea1942a835) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12589a)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1c234467891)) (.fork (leaf 0xba1542681d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1aa2744a815) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1e23a473869)) (.fork (leaf 0xee1cc31833) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcbd9031e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xd219c32829) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x128820)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x11018f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea39462865)) (.fork (leaf 0x10116f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc4581300)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c6985b)) (.fork (leaf 0xde1a433847) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x106a0b) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdfdb836e)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635469893)) (.fork (leaf 0x1021842c821) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x1722844c889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21d439865) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x123816)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2023846f8a1)) (.fork (leaf 0x1d61bc35863) (leaf 0x1388c0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11a804)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14624c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xeadce252)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1b617c2d853) (leaf 0x12d82a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x11620c05803)) (.fork (leaf 0x19e2444788b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc0d7a2f2)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a859)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc33863)) (.fork (leaf 0x1ba2844e895) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc39857) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdd5b324a)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae354698c3)) (.fork (leaf 0xc217c2b81f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xea1941a825)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x122814)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d21a432849) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3ac738e3)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1742d84d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xea1541a815)) (.fork (leaf 0x16626c49883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc7d8830e)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ce1bc33847) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1ec3985b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e636c69893)) (.fork (leaf 0xd619431843) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62744d893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ea1d439865) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x124818)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb7d68236)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7)) (.fork (leaf 0x1922a444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee5d53a8)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a232462889)) (.fork (leaf 0x1b61742d853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1da39471865)) (.fork (leaf 0xfa1b43284d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11d88a)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda19431825) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x20238440861)) (.fork (leaf 0x1b62ec4d893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xf21dc39857) (leaf 0x14167b284))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdc5b124a)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c48851)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcdd94242)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d21c434865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe65c5388)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de37c678c7)) (.fork (leaf 0xc21742d84d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a224447889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c437851) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc658523e)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde19c31847) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14227c4e89b)) (.fork (leaf 0x1be2844f897) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e434839) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe0dba372)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635c69853)) (.fork (leaf 0xe619c32863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17627c4e89b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x10e1ed)) (.fork (leaf 0xfa1d439855) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd55a3246)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb5d64234)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15224444809) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xecdd2254)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1b616c2984b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x12222408809)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xde1ac3382f) (leaf 0x13c848))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc2d7e23c)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023e440879)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdedb624c)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1422644b889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd1d9c244)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb1d5c2b6)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1298a2)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xc21742a84d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xee15c1b817)) (.fork (leaf 0x1aa2744a893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61d439863) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc9d8c240)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe3dc024e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba35462895)) (.fork (leaf 0xe61ac33863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1942a845)) (.fork (leaf 0x1b62744d81b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf21d42a835) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12363f272))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb9d6c236)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x5602c)) (.fork (leaf 0x15623c45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf05d9256)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c63847)) (.fork (leaf 0x105159) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2744688b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e63ac718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xbdd742e6)) (leaf 0x1ce2dc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c4b857)) (.fork (leaf 0xe61ac31823) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee1cc2b853)) (.fork (leaf 0x17627c4d81b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ea1d432835) (leaf 0x1428d4))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdbdb024a)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e234467891)) (.fork (leaf 0xfa1742a81d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e2644b893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61dc39833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x121892)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21a432849) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe5dc4250)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2340e80d)) (.fork (leaf 0x14224447889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021c43786d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11f80e)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4d897) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e43b869) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe05b9370)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13e2744d893) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd45a1246)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb4d62234)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023f4768dd)) (.fork (leaf 0x18628c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12a824)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x14620c11803)) (.fork (leaf 0x19e27c4788b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239462865)) (.fork (leaf 0xe21bc3582f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11e80c)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a859)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1d239434865)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12681c)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae35469893)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xde19c17827)) (.fork (leaf 0x16e27c4b817) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd0d9a244)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb0d5a2b2)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe7dc838e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1742d81d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbe15c0f817)) (.fork (leaf 0x13a2644a893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61d439853) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x120810)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea35469895)) (.fork (leaf 0xe619431843) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba15426845)) (.fork (leaf 0x1b62744d88b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3ac738cf)) (.fork (leaf 0xf21d432855) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd7da8248)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb8d6a236)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x4e01c)) (.fork (leaf 0x13623445883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12b826)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e18d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xda1942682d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbfd782ee)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c64859)) (.fork (leaf 0x1ca19431825) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xda1ac32863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf21dc33857) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdcdb224a)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1101d1)) (.fork (leaf 0xc217c2d857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xda19416825)) (.fork (leaf 0x16e27c4b893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61ec39853) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xced96242)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21a432829) (leaf 0x11862926c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac728e3)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x102a03) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de37c6788f)) (.fork (leaf 0xba16c2a84d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0xba1540e815)) (.fork (leaf 0x1a224446889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021c434851) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc758723e)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1bc33847) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1be2844f88f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x12789e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c69893)) (.fork (leaf 0xce19431823) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf61cc1d833)) (.fork (leaf 0x13e2744d81b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23bc758e7)) (.fork (leaf 0xea1cc32855) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd5da4346)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61ec35863) (leaf 0x139842))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb6d66234)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5)) (.fork (leaf 0x15226444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xeddd4254)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1b616c2981b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x15222414809)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da39462865)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc357f2fc)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c698cb)) (.fork (leaf 0xde1a433863) (leaf 0x110619268))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee19c2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdf5b736c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635469853)) (.fork (leaf 0x1021842e821) (leaf 0x131832))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422644a889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x140850))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd259d338)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb2d5e2ba)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x10ea1b)) (.fork (leaf 0x14622c41803) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe9dcc252)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e2344678c9)) (.fork (leaf 0xc21742681d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2744c895) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61dc39853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcad8e240)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21a433865) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1141f5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xe45c124e)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd619c31823) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba16c2684b)) (.fork (leaf 0x1b627c4d893) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c6786f)) (.fork (leaf 0xfa1d432835) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1b435865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbbd702de)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x5b036)) (.fork (leaf 0x15626c45883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf15db256)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x12c828))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x79072)) (.fork (leaf 0x15a2444688b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e639c71863)) (.fork (leaf 0xfa1b43584d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbd5732e4)) (leaf 0x1ce2dc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe61ac31843) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbe16c2b853)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ea1d432855) (leaf 0x142854))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c234467851)) (.fork (leaf 0x1ba1742a84d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61dc39863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121812)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1151dd)) (.fork (leaf 0x1d21a433865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14585a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1288a0)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be3446788f)) (.fork (leaf 0x1b616c2581b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xba1340e80d)) (.fork (leaf 0x12223c46889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea39452865)) (.fork (leaf 0x10616f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc4d82302)) (leaf 0x1da2f4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e43b875) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe05b924c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c698c3)) (.fork (leaf 0x10218428821) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x720dc1a833)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x123896)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023846e8d1)) (.fork (leaf 0xf61bc3584b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb4561234)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023f47a8dd)) (.fork (leaf 0x18624c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xeb5cf252)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1b617c2d84b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x760d419813) (leaf 0x12620c09803)) (.fork (leaf 0x19e27c4888f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3a472865)) (.fork (leaf 0x1da1b42682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc157b2f4)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xf61cc35863)) (.fork (leaf 0x1ba2744a81d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1cc33857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdd5b3364)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe17c2d857) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x122894)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d21a432829) (leaf 0x1378be))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe7dc8250)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xba16c2681d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xc8589310)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ce1bc33827) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e27c4b88f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235469895)) (.fork (leaf 0xd619431823) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x20230440841)) (.fork (leaf 0x1762744d88b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xea1cc2a835) (leaf 0x141852))) (.fork (.fork (leaf 0xc214426849) (leaf 0x124898)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb8569236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x87)) (.fork (leaf 0x11e23445883) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeedd63aa)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d232462889)) (.fork (leaf 0x1b61742d84b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x640a813024043084)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ca38c52865)) (.fork (leaf 0xfa1b43282d) (leaf 0x13b846))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbf57723a)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xca18c22825) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd219c32863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf21dc39837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdc5b1360)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x10c15d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7a0d416825)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61cc29833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xce595242)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239c728e3)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be33c6388f)) (.fork (leaf 0xc21742d81d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0d40e815)) (.fork (leaf 0x14224446889) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c437831) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xce18c23827) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17e2844f88f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e42c839) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0xce19431843) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1161ed)) (.fork (leaf 0xfa1d439835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd5da4246)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61ac3184b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb6565234)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19224444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xed5d3254)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 17 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc357f23c)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023f44087d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x144681286))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdf5b724c)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635469893)) (.fork (leaf 0x1021842e851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722644b889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xda13425845) (leaf 0xd1d9c336)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb255d2b8)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x12622c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe95cb252)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xc21742a81d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc39863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xca58d240)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21a433865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c678c7)) (.fork (leaf 0x1be27c4781f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea35462895)) (.fork (leaf 0xd619c31843) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xee19c2b847)) (.fork (leaf 0x17627c4d893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfa1d432855) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd95ab248)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21b43584d) (leaf 0x13a844))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xba56d236)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x5702e)) (.fork (leaf 0x19623c45883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf0dda256)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232463889)) (.fork (leaf 0x1b617c2e85b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744680d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21b43284d) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x11d80a)) (leaf 0x1ce2dc53827)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda19431845) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b627c4d81b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023c4688b1)) (.fork (leaf 0xf21dc39867) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdbdb035e)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e234467851)) (.fork (leaf 0xfa1742681d) (leaf 0x130830))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1422741081d)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc31853) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcd593242)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21a432829) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6b8d3)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe65c5250)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda1341680d)) (.fork (leaf 0x16224447889) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de39c53867)) (.fork (leaf 0x1021c437869) (leaf 0x13d84a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x11f88e)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ce1a433827) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4b88f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021e434859) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe0dba24c)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b635c69893)) (.fork (leaf 0xd619c32863) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1cc1a833)) (.fork (leaf 0x13e2744d88b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfa1d439865) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd4da2246)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb5563234)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1b617c2d81b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x18620c21803)) (.fork (leaf 0x19e27c4780f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11e88c)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b23544c859)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x134838))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c440871)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12689c)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x620bc1682b)) (.fork (leaf 0x13225c4a889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd159b244)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x102169) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb155b2b4)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1021fc3783f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x129822)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ba1742d81d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2744a893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x120890)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce19c23827) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe619431823) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de3ac7386f)) (.fork (leaf 0xf21d432835) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd85a9248)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb956b236)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x4f01e)) (.fork (leaf 0x13623c45883) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12b8a6)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b61742d81b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f18d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1da3a472865)) (.fork (leaf 0x1da1b43284d) (leaf 0x128649276))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc05792f0)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1422744d895) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdcdb2362)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xc217c2d81f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x15a29416825)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xcf597242)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1d21e434865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc728e3)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021f42e83d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 4 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x13a2540e815)) (.fork (leaf 0x1a228448889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c434831) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da394568a5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c698c3)) (.fork (leaf 0xe61ac32863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1722d41c835)) (.fork (leaf 0x1762744d893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xea1cc32835) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd65a5348)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11b806)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x85)) (.fork (leaf 0x19226444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xee5d5254)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c6584b)) (.fork (leaf 0xf616c2581b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x19222424809)) (.fork (leaf 0x10d18f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da39452865)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc3d802fe)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xee1bc34867) (leaf 0x110619430))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdfdb824c)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021842c851) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722644a889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xd2d9e33a)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x116a2b)) (.fork (leaf 0xde1ac3184b) (leaf 0x138840))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb355f2bc)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x110a1f)) (.fork (leaf 0x18622c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xea5cd252)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1742a84d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61ec3b873) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcb58f240)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xd219c32849) (leaf 0x115623444))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be36c678cb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xe45c1380)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe619c31843) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xda1ac2684b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x114a27)) (.fork (leaf 0xfa1d42a835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12581a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e639c718c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbc5712e0)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x6704e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf1ddc256)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x271c4f544859406268c4df847e890720cc55d8836890326bc4d983b088ff2664501447d91fe2404147447994061d3455a828f11fe266a23bc9ff103225d441744759396280a237c69d13e911a635089f488cb0d341444463823a047c1494461812e099a22fc83513fd0e361c8838d0511117614e89f700de01cc149805300ba046a22dceb51d890d1e1a38cf8889f0d1c67b444d868e33d2223c34719e510f61a38cf086070c0c607443b8606303221ac303181510ae1818c08884b0c0c603430d861a300220fc30d17fd105e1868bfc882b0c345fd440d861a2fe2188c31117c510061888be087ff0c445ef43fb86222f721fcc31117b50fd60058bd287e70ce45bd43ef86722de21ebc33916ed0f5619c8b7487a30c3c5ac432d865a2d221e3c32d168d000e0018b3a867b000c59c430b96560cf41858b1c877f0cf458c43bd93de1faa1d5c9f30c390e964f9861a874727bc30543a193de182201fc9ed007d0e7e4538abf11550e764e58399900624a21cac865119622921c9c6830f550e3e1cd8288870f04544fb43719a1634341adc80513fd0d1e676800119dd0d160ec89fa809f27dc088804f022d0d0e4ba89fe86832414483828e80b30d9c02c836e867727e43978a9f0e590cd64ba893286272d445a980878c82021c500409d8caa02744fe431197ae0aac5ec430d97ea2fdc0bbc9fb02ee1c1c4fe430997ca293c5f343079822304c182c1af13f50c0e60182d5180904365e18bc1172a291c5cb410b9756042c5d6400b80162ef45d58bad03f2002c19b8339177a04345b58b7b171a002c19c830f177a04345df8ba3174a2e545cb8b8916f20d045b441f996fe290c5c0410d975a2eac5b08a3716c5002e1a1810d06722df419b8b6f066a2d7c1968b4f03f20c141838309061a0c0c0058ec31d822b7a005c00b15d90c0e1818afa861b0c445824309861a2c4a183c30916450c161828b3283f30c4c5a0410d86720cdc187832d00062e445c98b7f17022dec5b58b6d16c22d8c5ad8b4916760434185830716362c7458b8b0b03f22c22086cb2b164a2c9c086833a86870ce419b830f174e2ea45ca8b97067e2e345bd8b6d06832d645a88a2f16a50cfe5cb8b9516fe28fc5c0433d867a2c1c14d8b08867b0c1c585433b8d6227da19ccb71055e2dca19bc30f066a2d72187c33706720c3c1858307165a2cbc5938b1b163a2c5c58581d716110ce60018b3c866f0cb45a54335866a000c1898b3e866b0cb45a64003966a000c59b432d96860a745a24313860a0c3c598430586120c145904309861a0c24588430d86220c34581431186220c4c7608ebf15b90c4e0058aea86230c0c57c430f860a0c2c58f430586120c145874309861a0c24580430d861a0c3c75f8ebd15b50c3e0058ae8861b0c0c57b430b860a0c1c586430586120c1457f430986120c2c75e8ebb15b10c2e0058ae686130c0c57a4307860a2bf418383091d723adc56a430980162b8a183c30315e10c1618283071d763ae456b430780162b92182caf3060727c4577400b93da2b82004c009153a002a17fc0091536002a171c0091532002a16fc009152e002a16bc0091512002a003c00914e6002a002c005143e001a16ac005143a001a157c0051436001a001c0051432001a000c001142e000a155c001142a000a14ec0011426000a14dc0011422000a14ac9f313de282a149c9f113da2822147c9ef13e6281a144c9ed13e22812143c9e500150a0e4f0800a84cb27640054253930e002a127c9850015090e4c1800a84832034003423d900e001a11cc7db000508d63ec800284571c2c00342298dd6000a113c6e900050896373800284431b94001421b8cba001a10cc659000d08563188002841f18ac00342078c46001a102c5fd0005080e2fc8002840317dc00141f98bea000a0ebc5f30005073e00385f1000906e600385ef000906de00385ed000906ce00385eb0009063e00385e90009063600385e70009062e00185e50001062600185e30001061e00185e10001061600185df0001060e00185dd0001060600185db000105fe2e7800882fb16a4004417b8a5e00220bcc52d001105ce295800882d314a400441658a4e00220a8c4630011053e230800882971174004414988b600220a3c347000905161a2800482870d0c002413b8682001209cc33d000904d619d800482670ce4002412b866e0012087c313000104261878000820f0c3400040ff860e0022079c305001103c6181800881df063c00240ed831a0012074c18b0009039e0c4800481cb061c00240e3830a0012070c1830009037e0c0800481bb05fc00240b182fa0012057c14b000102b60a480008157051c00040a982860002053c0b1000902960578004814702b400240a18156001204fc0a900090216053800480db028c002406b81420012034c09f0009019e036800080cb01ac000406380ce0002030c0650001017e02f800480bb0174002405b80b6001202cc0590009015e02b800480ab0154002405380a60012028c0510009013e0278004809b01340024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x27da088c11113ed192e36289f68c670a7431946278d9227da2ecc6bf13ed0ffe36389f687af1b0c4fb432d8012176205ec3ff017a2f2c5e68bc3178204341eb80bd179604345e08bc3179a1b4c4fb8bad17622e6c1968b7f01aa2e021ebc9f5024a27dc5d58bb117360cb40fccb7f0d0e2e0205ec62707ae2eb45d581f907ae2eac3258627017a0cb45ce8b8307aa177418983c7067a17d41df8b15144a2c5a325c3d71756189c4fa8b97173602f419641f9972a2e6c0fc832c817b2dfc05e8b808c930824321c2ef057d06f60de89f88c8322e433b839e8c77280c4e687550b5d18e606880cb051118d64fd816b03ce078a318c9f705f6012408843bb870612341dd462f88e60a22316c0090b82176208bc11713ed18ae02e82928beb17d459443d787ae2ed2293c5271d1118a62938e868c4f0f5c5db431386262d522eec5dd16c9162e13c827705260c842c5836e8c4b27f404c82fb04cd188e4ff896f12b2093c22f461f84ba2944130461d9cc625dc732461b82be03bc12f4619853a0e442eb4617992e1e3464c460d809e0a4a305c36702720da2304ccd305e233422ffcca5194e325c64c8c8b14e2320a2fec77713f903de4fa80f9147603da2fdc36f14460daa2fcc325076117de1928a0087eb27f42ce809104cd012e025861713ed0fbe4b185c687a32804246833f94020e0c21683b883c307844fd43399352268c5074337935e26cc500832509210c46192858109210c3e4fa8101144603f2186c1a3058e0aea17cc7130e320a3a178c2f105f227f43e989f686131c6c38e828e86070a6c2ff411b90b6215c147410b93ee0e1c51a811a820b0fa41f28a0c81b722a456188a480170c242fb8303061a0c2c5f9831107de0f44005830f066e0ce45e98bc117aa2dfc19f810517022dfc5e18bc116a22d4c06d868f13e904165ac8b6d02162e045bf8bc317822d845b181050d4a27da085cb7b16d22de45c78ba302162ee21e8c3d117120fd40868b9e87df0fd408683ef17462eec0058bd48bef0c1c60e4309986230bc2fb8c1f061230822fbc30b17de107c21d8401860e306a185c4010bee0f5c5dd830b07de2e922fbcbd107ae2ed45d58bad179e2f0c5248bc087af0c2c5d08b9f067e0cb60018b848617000c1e88b8a80070f5c2fb85f9065a000c2fa830a8bf30c4c5ab45f78bba2d9a2fac9ff0bea27dc5928617164d17d6592804b164d17ce66f800719c117c668c80051a3517be693881f1a5117b62f689f71bce11646f245ed9bca14e46f345eb9cb2143c72d45278a4e280a2f4cea505fe3a9a1f9cead00123aba1f7c3d1171e0fcc2ee833716d50f461f785e906260f422f4c5dd16d10c4e5a8831313ea020c5a945e780fe01ec50088b913e9099e13389fc8bcb135c147880f1149178e23384b08bc3280c29085df89ae26422eecb6101362d8a2edcbc117861b7c36c82948baf01e403745d594020e1418c83b883bb280c4cc899b10de14820ecc9fb03b203740ee45d3852a0abc14945cf940621642cc45cd902a145a2e4c00106960c6c18a45c792ae2b044a845c5928a24ca2dec6670c0a17fa2ddc6650cce0a3a2dcc38106ee0a4a2d9c51300b116c64fe856d01220a4a2d7ca0313222b144cc438f872e0e3a138c27113f916b6034806d04b516ae50189cb11ee2642099c3d902660f7a2d4c97513fd169e39589f8843327dc36182190b4b1b3414a458b84ea09dc13d829306e6162c50645a384160834144459786de016424c8491028a165a2ccc9ab11ce266a2cbc0e70525165609582928b271a7c4fa45919462097a2c6c27702b609822c5c4fb06ea0dba2c4c20d00dd161e4088817051d012e02589fa8aff140423884908af312fc26082928ae702fc0618288843327dc36182190d7d15c643f8a008adf09dc137456d84ce09b406f856b84f20a4a2b4c08101f1159e71c893f1c75159612d8a2b04bd158e0ae8502819b27dc04a80cd022d158646288cf141d157e43886891149157637086e3141d156e39b873b141d135e43884d68ab33a2c2cf8e8c8aaf19c443888a68a4f3a0c7428527136228022aac5810761154e47d88f9051d15466268c628a9f325c13e8c988a9b234445845498e0a152208cc11913ed152e31a84f4891727ec0f18a55091515264e6847d0a8f24b455d89308a8b39b416f8e6e8a8729a415a41159b5a0fb46d7409d93ee28cc08a409b813602744fb45419b02365216bcdf305ae37d229dce8f0a7514fe3c089fc8a7b1ffc11c892e85c70b8c74c453b85c63a5a294c529140114e646e89fe8a6f19ac34d4535938e26fc5074533856e2994159452f91ee273438189288a5b271c3e789ea8a5719943194529876a29e41db44c39c72130c71d45279d06160c74242e39d260b8c74a45258eba1d6c147452388fa264228ec86d0a3914863ac8757051d144628889f48a3f23dc49489cd013227f228ec86b051d078e0f189fa8a2f19ac46888a88a231a6455486968a171f0c24e4503892a29e424b44f590e21d64338863289b3219446588ae89af21bc14744d5940623dc4ab44b785c616b225ac2f3057912c6248849901ce12fc14944af93f605d428c834488cb0d4c23244ad85561d3437986ec894b26bc4c944a193fa05ac138449f85561bcc38986ec893b082415e448d87d60f9c149448b83ba27ea243c00912f6)) (q (ReplayFast.packedGroup 6 0xa4a3b0c08107611d7e069875188aa109a3a5c3250a1a0d9a39dc9f9006e07ac33143ef8e2e0fba371c9f905b205540de46df940626ac476864e836300bc0d880288dbb19ec31946db86ae0d6414446d791e623d414746d58ffa1a5a364c8bb08862802080c9f5020228b407d40fd80fa03f2363ce151c51111e7038ddb088d1b166d98dc68d8736246d146c19b12367235fcd391a9917ce69c8d528bdf17cc2f746bd993a32c2322cc9d196d18862a58c868c1331c4643460798e23232212c42518c50c1e1838c3e8be3309461f45ed860e30e22f5cc25187117a621e8e3d0dc6389a21ec4150dc638aa20ac43d082a1b7c704443d8bda385a20ac415088e1b746ee4415882a1b6c6e44415882a1b5c6da4415882a1b546cf4415882a1b246c54415878e1b1c6bd43c7878e18246b243c786e217c46a7437186e20f1c20a843d1a050dc61b88d3a878f17a41e386c5199117a62e986c31965174e2d086c1193d16862a586bf1911152e2a586bd18e5152e212860718c910962068425189d1036183840d18750c1e1fc8307184d01be14e80bf00ee087c0374377870220fc42483770ba515260c381830a91151614e86450a95107e46f87f08603277c310404186020102202c5a10809000e001841e867b000c5d8833d0bd62f221fcc00307f217a45d945278a8a149a375c5450dd51b9e37386ea8e6f38dc72447319c6a3922397ce351c8d1cb67078e228e57383c71047299ba2113a392cda91b811c7e6d48dbe8e1f36046cb470d9ab635c2385c4351a890d1e65e83468e1332fc1a34707992a32a237dcc9519551be66358c7c8017002c62d443b8016316220fcbb107f1000e20f8003170d107e5c18b9c87e73a741f944019d3a3a8205ec0bd18850efe05e8c40801702f40058c4486170efc61440bd8df2100421d841f017a0c2c5f846f9877e30b2376c3bf18550fce74f83f285c73a4417145279d02149a375ce7f0a4d18a673e86288dd339ec31445459cae1512373ce550a8917d672985f48dcb39442fa45dd9c9e1772371ce130bdb1b7c702444f9bc6113a226cde108990b5e6ef82d70bda37b216bc2d71bf51b7e36e86df1bb217b46f446df85ae37da36ecdc50db736c436bcd9b0dab361c364cd770d8f3584304cd4b0be30dc469b44359a1210d2215cd070855105e68284168bdf340420a4371887a17bc2f88cff06e2343a2f8c5f11a3917be2f78d2a868f333c1a343fb999a0fea1eacccb07a917ce66383c6887b1b1421e85f3198a182466a45f38be6338a362ccaf0d87326c360cc850d7f31bc35ecc610c0f312c212cc37081b0c1c61143f9978e0cf2183c5eb060e10942068be9178a0fe2183c307182917ae5d785e997062e62189cb170625116e58a831287e7116c1f985e91d550fce1f98eb288b7116c2f585e91d5117ae1f98eb08a8b151473585eb1cc115162a28e748beb17d473485eb1cbd17d62a28e728bbb177473385eb1cb917762a28e70889f113c2f68df0889f0b5c6ff444d889a17b46f7444d85ae37f2223c4470bda37aa223c2d71bf110d621a844706e2345a223c5f11a4910d62f78d32885710ac21a83711a2910d62f88d22885717bc6984417882e10ac1b88d12885717c469044178bde34ba20ac415082e0dc468844178be2347a20ac5ef1a590d1e1a384150c12337220ac5f319d50fee22783fb0c12336a1fdc5f319d10f5622683d50c1233621eac5f319cd0f1e22383c70c12335a1e3c5f319c90efe1df8435017a2fb420b43bf860e306219ec33d085610541fd8bea867b0c1c60b431387aa177418983c7067a0efc2fa45958c0e00ec4fa45399bae375429c8dd50886375a29cc8bb1401116629c845913ed0c56000836f00b2165418a45bd85f2161c14786150b7915b62b689fc8b130a740498588829b0aac0d4816f02991aee163816104bd17163fc85c48d6f000440787ff0fc117de4d689b3135e17dc24c4591855611b40ab814c866f26b419b458d84ee056c2c8858c8d6b0a6c2de46b3853a025c03745638982158a2ccc599140515be4fe816b0add14b614e8077071201ba295c2ab034e05c40a6450b853a14aa27ac7b50a15135614e84f48013002429643358b961352199c33106660cd44ff4355869e0d541ca89fe8d630b2424e46a987be29ec1f045d781920a7404a83890426175a353c3e3146a0f7234dc9f50d362a9423446a5914e2ab445741c1856a296c15c41398272051424a419185aa13040b681e702ba06420dfc9f9037e292c0e0409d813a0462059c2af01651a863bf89fc8d3f1df44fe469d800e1f5a34cc73113f10ec61d88a008d2f00043f045d1905e27fa17fc2ff0ba103f607e89f48d2b1a644fa46938d3627d2243c8cf090d1a4600083148907120c4ff468f907227fa346c83113fd19e6155814c875f0ebc50043b3876628021dac3b514010ee61dc8a00876f0edc500466f853a01ba080c10113e903e607c89f481f703ec4fa4029853600a20efc1df13f50d2600283488ccf0b540c8453185be14c20edc1db13f507160e289f88ccb06fc4fc41bb837627e2331c1c113f1070e0e189f88cc30aac376426b84d627f2136c26d13f909a613489fc84df09bc4fe465f8e5227e232ec2ff13cd196e4ca8a028cb3266450146579322280a32ac99b140519464cb8a028c9f264c50141138226) (q (ReplayFast.packedGroup 6 0x26de2208990936b013408549b3815205343c449b191ce272c4ce499f8132044a1c3c38700d604424ccc68b09ad1afe6a48d691a6a1afa4cbc9cd0cad265607c808501f51e6e1c283190f3617522d2c6cb0b49264619284ff06cd263e0de80e30cc9263650189cd03b90ffe4fb83d7154e0ffa4c5c25901ca09724c3c31f06dd2616090812314191bf61c283310f09197e4fc86fd12c6197a4c1c81312d114b604b852c8097012c4ff498189fe0c424bfc9f902c225f60188979834206f2291ca03139a148a446c00307f222345d5497786ca29fc1b6496b940225ac1d748f99402020447c858112d72a041d8496991a21a0c45244078d92116420388ae92cf0b5414a443d8a72231c18984bd08b610f2394c5390e51111e4638539088d105622d88c70a720c4c25e84151c5d0b5e29c82d68ddb116c37645ef897a17ba1b8c45b097a0c4c1b88d52882f12f420b45d388b60c4c2e98cb6885712f4215470b897a1c2a1dfc45b077d0c2e22d830a860f0c4c22d8306817b116c05e462188b60c4c31045a188b60c4c2d043c78626116c25e83c71af117b6189845b0bd92576189845b0ba632c2212c45b06261092206c45b062610321fcc45b06260fe2001c45b0626000a2a5c45b0626152c64646f980161be2373c61d0dcd149e30e85268dd7187437545f58c3a17d2372c61d0dc91cb6463872c8e57231c395444d8a721132227c5391ba6113a4aac8c71c1525364638e0c929719f443888a480af06f402b81c28357069c0d58288928b2804192842d07060ec24a0c2bb148a0af249cc54f194924de4ae8961141d24b642f8861051d24ae28c8171068924964e6865b9356196a2d3c9f90d322abc2d3491f83b629740f1491593f200e416c876c921b28041c1848d0a510dde6ae83771abd242e01780f890fb22e443e4909992e0a4464c490386960d4414448f9940202042c083ae91eb280c3aa89cf0cad070616481c091e72f0c3698bc08bfb28046c281150bf923c64fe859d02ea09a2471c1ad11c30bb415d48df8626116c61a842491bb22e433a88a691b323b432a48d5919622c2460c9fb05da05d40f048378b0220da111c7430e9227f4111873785da0af2261c61d1c66130c39b86eb0dca0b8c374853b118104363e58753021922fe184894e88771ed404089f48017116c21d88d51866232445f800a91ab0efc00548c983de307a463ce0111fa380a22dcbe502c62f9a189c8c70626165422d48c793f2116c01e83129187110c4fa48c19d460fca45fc30b017922de33e864d0c65226e50189cd11ee11fa44bc9f9005a140444ac16103791dfe0f3877e912721043f58292911f273447b899c911b2f0c0928bc090cf219c498488b809227dc46889fe911319f4340828e893f0a3c2a98705093d221601680289107280c4e7865091032a8c349487f8d9e1b44507487d8c7e15c2043c0870c7e14a210cc9f7052a184c10c464b93ee1b2c323864a808b00ac022802890f7146427c450b8c9a142a43cc94b0cad21d60d6887385e614ca221c443117e2802434c0310051219e11e892890c70bcc4fb413d827a27f232dc8e70cb504f64e6813c90470bb441144c39c8639142618e251c590e061c08364906f020441b41fd988e07f4624485b992e1e4464c48558a12214225bc575096d21462bd82fe8bfb363419ecda11b6d043632685fc8007000c086833c909b01f43b5484b86a20d2c41748459a7a354239acc470e6a312241ec9f9032a20f2420ca0100fa0fac29441ef988e07bc62443fd9b5a0ff46d7483d93f20a4c3b580330fd920ee4fb8099022120e66368c74906f058412c483585f21bba3c9cc970f263262419c161092d20c610e821f051120be108821305111fbe18e8288897b33ec1948cfc897712f425d478785a20b1450646ef8dde198209ec9fd0f0e1fba09bcbc3178204dc09e8292905327dc1798110904f36946dd482585e6208e0d682b29043257c4b28a0e897712ec506481985ea2832406cc751915202e1598a59057120264fa863f0f7a1a520bdc17b1419201e3128801100b05dc494480193fa16740ba86248ffb27dc06982ef02211fee4238843141d1fde4fa86cb0c7a11ba3fac7b10fb61eaa3f4c7e90d6d1fce282803906cd09ae1358a5304d91fc620f81e08fdf1c0c35047ed93f2199452681c48fd7280419183e707711f964fe827702d61e523f1c19f05111f8604d80990bb11f7e3f287f30d2d02ee22a80bb084d1f7617682be8fb71c54388828e8fb311b423582888ad300b42b4477d8512168c3eb40c193ea03043be47d782aa064c33c47d586d229dc1b647d393fa09e4048826a8fa30b5424647518c721d423e4c7b10d3f1c5c3d5453f8a7e2ac434f478b91d21e2a0fbc59f0cad07c60f881f709191efe49d893d05291ee604389f48f5f280419284910932039c1e8479f93f207ac01b81be8f3728c41db479593fa09bc51c82708b07160c327478f8e2e1e364b1895a8f171f9c35b462f88e218ba2b4c9f505b215a23c4c9cd13f9107e17482fd14190ef60b0850d064a0c44545848e864f28041938967077a107c4b5478586321a423c1c02d018a065c014478186621a423bfc15d03851df64fa82d900ea03e23bdc0310e951de618e86908eef079c0f5848c8edf05bc33c476d93f214340b081bb14ae06f23b5c1e703d6) (ReplayFast.packedGroup 6 0x2861d880a107710f5655b83d48bdf2adc2f743fb956e0fea384cab70e110d1e55b8346878f2adc1e34b0393ee11541c180990d52013c2464b01956a195251ac66b14692bfe2ce809107b92bf6195869095f71b2440985170d4a27d442c844114012be647b895992ea256257bc62f09fe13e206ec0dd0162070a57ac2ed05652bce0688049005121361dc83b5063e213242ec9f702030264519403393ea00cc08047818716217450044b982ea12e236dc38f05121b6c3c04427885a0e0c2134af1858e1f72577c38307160e7a252ca0310b21292576c161058e20bc03c825895d7280c432865695d319a43d987aa95cf057c2608496907332942ff861710712b962c0825895c71b242198441114e2b8642c8a008e73311c39c8c4895bf35744248d5e95bb153c6504adb935626c256cc0050529037e4fe82ef04da037c1334ad781ce126256ac2ef04cd29260468a48959709ec13a8a0c8e9b1d343a7828e94b327d408e8a58959328b430d8292958b1c14330488f8e86223a561ca031532195a560c5850cb12af64fd82ed035a12ba55dc09908aa0f6255cca0311da1c1a55bccc305ba330205ec0bd186a30f2559cd751ae60e2c42e8a00955f25d44ff4649858e034c0d18648844f16144d583b481e30964078825a842b0854113828e955b161432c4aab94c6095a32fc9f90f62197a554c4ff06360d9a33fc9f5088200e407b467b8cf619fc1474a4f83da07a450640699496293c03480b2954f2564559894e954b172c0d682be93e727dc22a804e8a8710b41928058856f031c1668543056d046e08d89f295470b8426b88a48fbb08243ee469f8f9619a434f4a9f86121f2c54ec6690f552a0e54c84591506286a54dc03d06052a661c5885914011ad60c286b4952f10c45064a718592031c15a4a67891a28c2383c8590e0d07ee069887483e707cc0fd848c8d6b0be435a4a3194020edc51883b89483206c40e8520929b0ad452082ba8e0f26ac3f846fb8e0e1bec64b8c99191e320c5388c8084371a4c10d86948fe3280c3278ab90ca91cde0d687368a570564295472d93f60fa41f287770fe11ca64fb838f08aa04cc306444f8e521cb220bc44f0e590f561ea8416877f0efc62a40bd817a315a396c94d0e5910d64a68e1e885710ac25e84351a8d27662158d428f8710ac6a0444d9b9e1132343c0d714cd19b606a866d13ed0b8606a868713ed0b7616e89f905c21f0c4fa468581aa1a144fb49b3831624142c383290d2d24ae5018217132d14f62e582c9018e06b43ee423984721ffc29e8ab112651d8650085810ec124962c289d8815702ac4d9477f8efe27e246cc8d9140506a60d4892a8cb7196c50148e9924a280a1ebc6690f8e1b3c1eb47e991d21fa24c9c4ff0a1a143c4fc87170b8d259e50189ab11ce264a0d8c35303611bf623583310ef1127e0c5849e86f701241bd447b869a11ec37e491f907e16e4424896690ab247c4fd410d821a27f22e4c43f10a90e5e23583970662172242bc7450de61c44330478b90ae1e2a54ac217060a1e9415945f18dda17c2549c8b90cd622aa07ec0fd13e92a464fb808d022d2a3e40e881b051d2a264e58654950f155c1a04a85935e194253dc9cf0ca105a60b48a0c94f31d243274a738a422492537c9ab140529b66e6844c94d7161c4ff4a6985960b045064a6781b20a22532c59506cd29764298a0294b727e4302865e8def1bdc3304a298b5e221647b8a02873b23dc4ba839c8c031804181473f81ae19ba24fc18703061cfc24f472b8192033c144411993ee045c514811886ff1ca4395437b816e065c442425d86f60dfc506406d917222aa034c06900da097252cc9f500f60c3a52ac8e512ea1e3a4aacdb705af25546e582d694a7311c2ad8c4884d709ac4fe4a4f8142029c12e4a4b810a028c12e4a49804200644fe82ef0ad9291e4fa846f153e164a521c7cb0f5528fe36488b914020c941d741378042007c5e18bc1026e04a44fa88f313ed28f640988d111491b164098a1a86ff35741bf8d5e86f7357c1bd8d5c888f1b142234a3b8ace38b47088e188bb327dc46885d8946f1c6c47d894e946b234445c88b0838b27e40e28a2703851b6609286d913e928ce4fb82ef022d0e664ba8398945f050c1494a2d84b2027c12f4a2b93fa320430b8c8b194122364fa8b97111928962b088a89447029435444d9872a2aac26c4a1f806628760f581c6943722bc55588a490fb26bc43e456b84ee15aa2b4c9f5085e27d40628568943300bc1b34a178b020c8c2f145ff994e17fc6408c8a942b239c3df89309427272c2cc4a1193fa0bbc13d858f013209b2505c0cf005128263028302940f1164468804e90b7216c3c98294940b21644f9c8b9114d27c6364897693df03244f6436986d629d41b449d189fe27422fcc6c9117217e450049ed812a19ba05ac0b5016e0a224f5c6c9115527164a68e1c833f27e40cf89c493d30c7c14949e794ea0ed24f2c68b0d120a3a4f1ca01064627724f0c1111476044a4efc80f12d1277650083b9145a0eca4edc16f04cd2766500844101020ed24e9c9f701320f7a3dcc7b30c7e1a52041c0830f7127164fc8505138927463ea80350b1526763aa89cd1339271601c81bc93830c942cb42eb93f6011c17581e2937b0e5446588150bc926ee4fd81df145207824dcc2d904b1)))) (q (q (ReplayFast.packedGroup 6 0x1ba62cf85988dbf27f417d87e502ee05bc1c786390d220d6c19589290b3e16c236dc9fd0c4a167c2cc423d847a174a313c2dd0f6a2d42310c1b9036e16943138aa10c95187664b82911931180630883090c020a3a2f4c7bf1266151c3fc8703052912ce0aa867880871c0c2a3403d89c2136c27484e5007a280c2598043117221642f48a030086216445c866d073e27fa2f4c61d0bd225e4327461d842e0b1c15a45ed855e0a522f4c9490c9d12ce0b082e883a7204c51a40438086085c50184e109b6058410482e913fa074c42c8a0283a727343284043808600f427484e5058e0ad20e6cb5908dd010e5018043042e08244fe88f7139a16ba021c03d09ca0c34163816101a627dc06c80d71406138426d84e709d22abc2598a9910c2217c02189ff13f60bb40e681d313fa070c33c89cd0b7a1a1c0c1869106b617a2259c9ff0966034c51a89f68967204c4ff40438966164436d402b8056010a2f4cb67051d17760b181c28ba727fc22f8aa10d1d142e3a0850a8ab320fc14a453986b624bc5588332898705dc2a341698dd20eb20a4c36706d605240b444bd909e2334549403d8cee00f2174c5851356124201ec03d14061d240b0885905d100f650188590079116e2ac84c281ab294406a88de887b294406a8ab3156e10f2189cab314a2035455b861d08b6231c29c84bd062617a42ee44159566294406a8ab708290dc652880d5156e0dc22d6c0d514a2174a2d0cab30e1d15065598540860f0354183458b81aa2944310457d81aa29442d0457781aa17b22b8c0d514a22572212c0d514a21092206c0d50819000e06a80028aa329442a8454b94a203542a5453b94a21be2005ca51001631ac63f42e38ab20b8a1d6c5590a7509be5598d7c84b7294463441cb94a2319a078cab31afd00f601e851513f500f6501816109c2136c12d81cb1406058426d84e9007a0b743da81c309ce085c3ad87550eba1e5c4fe83ad0b0a15f42bb80f113f5072e501816109b6138447b81ca84b7281440d881d1292149416984910dbd072e169825a81e327f447b851b039a072c32a80f10b3e09ba1d6c4e109b6139c55784910936097c12c817d01060eb42218a6b0ae100f62c58a0302c20ba401e89fa8b1719044ff42e989c2136c47b825b05a71614327425b8922259a0bec36f00b205142b540f184ea2a1c02c858a807b00f4041821714061d544fe89ff0eba1d6c2c384e70fe6058426d84e9155e23dc28d80f10b0a15f42bb86550b3e271c4df817d0e2e256c393896512be1a6c43f855d13ee1154312809905f60754089417d93fa1cec5b58a870b1609ac04c82d281e3146c27084db09ce13a455784910936096c12c80f10f1e05f416d8a870e76162a169ca3513ed00f610b8a030eaa139c0b084e109b613a459482d309ce136c10b8a030eaa27f44ff875d0eb6161c0b084e109d22abc47689ab0f1e19542cf89fb165227f43f9851b0e762dac5b6849b028a15ac13585ad0526133401e42d3892204e44fd858513fa1fcc47b851b0caa2db42cf82d303d20ba40e387e5006e16c25b7cb2b0e4e06f25b6c57700792dae16981e9038500f65438367007a22e434a457191da26ac4ad891d0ae12d7e5af836e96530dbc22187f316520daa46ac81311a92da635586af0ba12d9e2a98b658e0a24a25b1c9ff11ae18542e84b61900624ca021c04300512d7e2218b2896bb22e45adc677114d2d66221836696af055c33c4af380622bca0b3c1670cf1235645c867711a92d5633b87aa8fe710cc3f943c794a22acc06a8d49078d2d4e2a78c8096a327e40ad81c501d2097a5a7cca318da18225a6ca0310b21b7a5a5c8d11693204c45446458c8a0f525a3c9f900722d025a2c8f70c752d0e50189ad14f12d064fc8157167f14340de4ae582b22b921dbc78110b20eda0a3c14701de0a4a3e4c7cb0e7a1f2202ec0a500ba28ba59ec86f0fe92cee2868364950b280c42c8a849673058457245598ab23a2c4eb8e8c8ab315644fe45ff992217fa59bca0311ee19620f9c1f103e6041259aca030b0a160c569865085230a4414682929667066c4fd4b3182ae1dba528cc5d042e317a49cc9fd1906323c49c44958932294424a4b2f938a38c250cc80f102a0a3a3f1c441143116360d287e284c316341304b2d8d7a17ba595c595007a27e2037c097071201ba167c2cf0b912ca601e8694964f0384077879494730c941b744478d82111a130c56b052601fc13043e387c228e41f1488d8b962232405c2ef01a6202a58bc441162d2c963b58b2382ba198a590c0cf0c5d05360ac814c911b034c41143f98ad609c20fcc0d507f2223206acb7f170207e406a89f695bb31dc6458adc95ab026456a4b1f8f863552419c50110652c76144809707b11d1e3a28747051d0fe61fc800311e62eb2443c653110d1f760d687dc96371c6c3304b1980aa01741b5405380a601341b54b1794020c9447c4a978b2611bc523803d05ba06f2543c429152d25e646e8a8689ab27e401689788137026c04c84d513f900ce4fa811f00652c566ae85b91abd2c4e1ea8ca119692c466ae891f1abd2c3e4fc80370cca016e02d80510225103e17086c9081e0e7a586c38505112c2e07482929613055c4814a81815a099a1edc3d915020f6a24ec2c709392c065808656960f08244a0487d90fa2802582c1570921) (q (ReplayFast.packedGroup 6 0x9ca034c07b00d12e5e4098a549727057c149470184ee2e4a377c7010ddd2e4e0af856497231944569864e952327dc08e8a90971f280c473863a956332841fd488f92662ac449743ab911e0eaa5c6c2850ccd2e2e3698102959b0c24566453f8a7e27f25c4c82f15492e1e5018755139a2cda54ac0d305e62a525c1c9f9058e2e0a5c2c85914052e0e0b081c2945327345144b8180e20a2244ac2d911292dfe28081610b02126a200c40107e52df63d98b5496df1d245014b6b86b6200c55d454d8d06153250bc0b9142d2c1e1768b0696c3009c31842b783460ada59fc9ab13392cc65e1855d1781263e4c782928fe70d3c3f94aed93962d82515c2fb01321154430415182a2283250bc2cd032a2cc24ebc0030bd526ce6b583be8127024c33748e1832a23824cec8e7133923ee6368c750c0e2cfa36ac099023115c631c863086f331b42be8b2d16a615c21b9cacb06f20dca339c71b0daa0c22300c67303021802426ca0108822132310c62113ed1c2600a800d15d91a7e3da869e8237060408d46f191f61d14378452b88da0844295442b8e1210aa1a3c34708551c2e384870a8b430d1c385440185c61002078c0f10b410efe0788d9084b70efc12d40bd817a096a1fdccbb07f5072e62981ca8b3f275c2cf89fc847b08f44ff4539866214e23fec7fd13fd074e42c81d28f372dac4fc45138a262dba324c5cb0c911ad60c086b48e0f1c1c50146fd831226ca00ec021003a285a2f7c79b140114f6104853c8b0723f42c1450b8c6e142a055c0ad015506a60d489fa87af0f5c4fb45ad870a1bf21d2c04b074908562d68a2a828f029c0a34205840a0852226c44d0bdd2bce1a88af28b1301e42c446e393f2064c3714381806e0e02038c08900e12bc60ca8af096f7065c0c982888ae315c42f74af3832e2bca5afcb5f13e92b6e56d8e3896eb204c4a747e78e7a1eaa1b0c3610fcd2d7e5af836a95bb328432245ad96ea2b7204ec053163202721b9c3730ad50f562d683d48f731ee44fa4b07858e2c1a33cc9ff100619e25bcc6710cea0a3a362c8cb0d891af62a88606889b162c2a786bc867b0cf42264a21838628843314b0996121cea5a3c9f9059a06745a34b7596ea3282526cbc3025a2f0208dc1870235231624c8a4d092522ce45988c5115d2cc617982be8263064c598412f825e04c25bbc9cd14052dd630b8c8293c327844fb423d8ff208f449947fd8ff21ff249dc93b0ff224ca4f0c09905f627825b9c4d109312b364098acc96e310d47184b6d96561a521d5c04b07552b7e16182be8ab335746af8adf0ab12d9e30983fe841f083c34a43db86b60f6a35fc9fb186a07bc2be426f8d7e09ba5b1c2ef09392d660938a0c967f28ac2a78ca0848327e401c8b3e847b090411e428d851a199a4bec9f90a1a25f2517ccb907f50eee03f83ba85a723f4169848e80bf017c5174b4f98a2072a566c953159a253a58ec38f163912ce41784b2812302441394b459ace09ba1b9c3731595046e338811a9653298c1344b1b93fa082c0b7862495b7238c71d4ad58c7227b255bc55118ed2ace1ad8928928f15443044647968a280a314c703128e151a310c6470c410eb631483ac95273684543cd6704de363253cc9f9058e06540e2485b8c3a001442d4a2b98ee28aa4bfc9f9058e25fa4bec97d13f100c601881bc945732045158c8b169d29ae65a83d480e301c43374a51812e1acc09980710525290650188f7139a29042d74a2791c6123a4bcca030e9a1292098c1311419257604c863086db0dbc513836c91df041c2d148e389a2134c149487381a621ca0d8c08f023102de02480b7036119ee33d828f0c2a0c0a378c6f10e022c6a447c3010c1d20fe4d7888e805300bc0144825818e02e41708a3d13ed1ff641f85d28dbf10cc1b3430f93ea17ec187814508c51b6e50189af14f119e62c38b62807b00f433b803d0cda139433c866b007919e64fb887513f516f6409895a807b22e401e44e98fca16c226dc0050b490236046829282fb26fc32a403d940600f40be89fe81a3082449589fc807b280c42c89fb007a27e406889ff09ca1ed40fd81d313ed0fc60ac867884f72a3c5024275811e049c1f880b2836f2b544fe40d1940627fc0be88f7036e280c42c80d0836f238c4e6820913f905f642c839e81a3136c27089fb036e125427384e909ca21ec28d8515140623dc01e89f9155e09ec41282f302fa034434f8aaf09d2139426d84e711ee27fc270887b0a36145436d81770cae24a43ae875b0ffe09d2068c0d10c7509ee3fe89f681a311544fe86db01320754088811301a22c6436f42758b7a0a3a0bec9cd13fa02642cf826b04f609d40be47fd83a627fa34fc7550d3d16f614d85bc8db727f43ca827b11dd06de50188590db506ce0db81b28db7280c4d584e511ee1b6c0e989fe8db727dc22a8825133a27f436d809903aa1ff2477c9fd0f2a09d40beca8702f9238e10b85ae91bf181410d468d8ff220fc346482581a6209246ac2e505820aea3c7c8e50f1d06ce0d9864a841f083c23748c7842e1d5416382b490c304cc2b6484f91721a5236ac5870da91f9e1b181be8dab1f9c47786d48f7f036441747978412238a3a0c3fd05260fde6d683f71b5d1c3e4298ada8bd3213c46a41b3836606e42f4464b8c96086237cc561116106de0c781b70bd1) (ReplayFast.packedGroup 6 0x8f62a589f8829b11cc0a641df885a1dea0b2c07f13cd05565448a02818327f42d183f88147280c4ff8209069e27ec2108423103e028c060859f0b3a25d447b8bfb15f2253c11e89f90a1e2ccc57a8a370e3a135c5dd854d13361adc3ff8287122e21dc19385d2818327fc05188d1069e08244fd840b08421064211881f12ea23dc5fd8af9129e27e42878b3315ea1a0c51b871d09ae03040e98a010f3e11dc2b58619120605bc0aa879b132e1e5413587d305e20bf43b582930fc2198c0e2866700960d7416d81df1462059408240c1869e27fc40f89fb17f627e457c850f06960d4420589f500720302193c24f064d03064fa89f90dc60304144447794020c7c1f38a3081470d3c4ff8209084227dc4058423082627ec36a8419069e08244ff881f16ee30644fb82fb0caa25cc05180990222012c2d48b6b11ee2f3423b813311420a4c5e289969017202c5fd89f88cab27dc04c859f0b3a16a447b8bfb146e253c4c989f90e3a135c5dd84090caa304437e8585125224cc0bb816118020fe25bbc9ff11da2ddc2cf85a915f228dc5ba871d09ae2eec46c89170d6d2dde4fd89f705f60264088804b0daa30642d48bcd00d604cc5af829292e727dc17d809904d609cc5ef81770b522dac47b8b771251234e46989730011306e28780a492bb25744fb46d58daa27da60cc9f705f6303a5ddc4d71775305e2cf8a84982b166c2c78a4e982712341f14619812e1862608c7ff17762daa607c9f7013227ca564c161058e03445644c0d940627342f04c0782c2301a605c81313fd30264768b42980f14341884a819502280a602c4ff00b12a06290852287630ec450040af815e2a02204c40914052ed6190859696172ed450141e183c22fe458549db93fa0bb44ed4b919722280a3e0c7c10cb9300e50083250aa90f7e2c0831d07bd0ade2e582b6980313442474aab82c216045558b3896ff119c149857906462dfa50ac1771429261e3a489ad0cb1050e500831f130e050c5184bff94020c943b043b186320ec207ec11d01f920d6500842f00ee0ec237fc6ff10692e261648b888cf327fc4ba867897fb25d44728aa697f723dc3b74bf983c201441a24a578d06254e46880da814b02944a941db9736295c0ed43b580fe0fac1da4bf782ee0d1247ac8f514052fd64b1803913f12fce03b89ee97e3028402f83b887f30fe44fe4a7b9406219447aca7b159e23d25e4c9ab17912f8e54c8859146117963348be30c0a17925f1cbe3143221bc33d4a3989fe28e23b7c97510262a9a34dc5850cb110de34d84690d26020c21b83b0834f08240d381590edd2fbe22c84551151037e06f8292916f1d6445b43dd86b6200c1ee4bed94061d0c4e6847e97d7280421f857b064a0ee25f4c9f70246114408b444b8e22112a258c293064212c25f3c9f5006a047c07d4be59b720b5a5f1ca1912d12f860b581e101d21e525ccc9fd013209aa5afc277173127a60f981e2929b1b241cf40e380aa013408940b18162038c42a437d90b22804191894c816b27dc05a82890092042a1bac5fb16bd0dce13b827906e60dd41be82928bcf1b24500848d13ce0ee42f389e8821b05dc0864bdf82ea0bec1394bdd88a228325edc9830e361c7426b4bd988fa0a3c26b86b697af216432040a7813e029a426c7771099152e0cc854a97ab079c5ea487d9402216443e4bd582d60782396c9fb0e5a12325e9c5011609231646285010922039c2464b6d87620d9c0418b6c95a302842cb49b18d92165a2bfc9ad0afd1cb60b5872c8aff21944d844878f9a121a1efc1610afd0296568895080d7029403583de93cf28044f383b2814f280405389e7179520e663a8939192220e25e8c01f0032023c24683de979f27d431f88b908dd2f364ff88cb1026200c2e84bcb814e027c1d940b387d6023c08e80b28a9714043bf43d58b0e19ea10ac1f90dda30f45a78c770a9608541ea4bc9940621643274ba792c625420d8c9f7023a06c2510ca2113f126e603a89b8918718bc5d34437886e230a5e3ca0309ae193a0fec0790cdd07d66238c4913f607f40fa40e181de03841344bc593fa05ac312499794061d544cb4bbf8162038c4dd4bbd885a26425a9c9cd0b3e27f404c813288131d5432b43af87661e041d983af147e10244534b23940621942d54aeb9406272c575494d95320f9c4ee48fb85f2256a0e0c2170381225e1ef84590ba1225644a89f88b6f27e416c88968afb27e42468777164515462db85c3141908ce123823312990f560fc86ed187a2d3c2f5855111f631b42be83d516a619123f3c6830fcd13060af84c109251b5e50189ab0dad2eee29281f692db283c410896c80d31c0403441e582be079424749b982c226e236bc6d70c9d261626284cb13092b5e56b849083cb03b407081e4977311f4562444b92021982020c04108952e6e1788b9a92db25b44ad47e78f961f9a3e4c6830f912ede3e5875515392ed6292864e967f216459f4bb38a821c7a5d8c1990ed6079240cc2e510311e1e3c382be975f280c3a484a49753280c3a489af172101a62b5806905250536105814c974f0a242d1814c953b1ed454e4ba585f627f253dca030eaa29ea5d1c1ad0b9613e20fac1f505252a4e16b8a931b6d284e501885314252e864af895a973f234450c80da973b038407689ba973705dc1a24b9982d6))) (q (ReplayFast.packedGroup 6 0xc244fc877f00020f443438789158108f622b87ab13fa1f1c0d386870ef225d41ad8b6912b6174c3498437049e0a1c421823c821b27ec14f82a7055a059c40d808714020e0c3ae842d064a27fc47b899306de150c4fa810d0d0e1de41ad89750ba6210c423874b13261c5c52a8a9d12b61ebc3e3896504791d2e3bf858107a108f629a8ac0810f27d44ff8a0113062f6c57d88d110e221bc04389070bca1d2c1ea40878d0a27fc4c1887110de28041928afb13260d9c59583d500b20dbc54c89f5169622d45ed89751512256c3fe883311a61d6c4fa87b315d21bc44fd87c70b4a12140e68821010e08f424648338b020ed42f3859712c62d423a5c9f916561d2a40dc1670bb91f8622080390e95189e50083250b021ed431389f90a1a058402b83d08fab020c51f41cd88d207323d4c36b165617ec349478982621e223b1c325067d1c1650083830fd51b5e2868325167216040b0807f0af2126a086c1a709aa04341f845538aa62b1201ec4ff007a13e226dc4db05250c5e18b8afc8a9b00dc50e41679406059c4fa854d13ee034c5eb89fe8a9b059c50189ff10b227d445c8c0b0a990e4e3e3839282cf031c05c89f713fe204c52b415382a6059a350c81d06051a6e1918b728cdf213433242d185e606b405c82d1057d198e5008585064a25aa330c17702de0a2414e87db051e11f4256462b8c5627fa316c87110de1f6a315c81f069e25a2076c48f02d603b40f145ed90b2259a018c9f90a0a18bc0b080308bbb2c5c50041a5834a0d4c43445319406239c5a1452d8b0a16045008859172113ae39a85ed03e913560d3878888af1d545214407903620744bc4305860a1c5c4fd82ed05790dee4ca862b0fa905460bc815085ff0b4417f42d392ea24ea152c1e102da0a4a044c073011219ba148c0470215095e1ac837a838f0d3c5d1419788ae18b209cc50508ca1f82091c5150a362832075c12b0a61037e2cf89cd0cc62f4406f40b3851218bc5ab403381d6280c3d386850f461a0c344868b0cee27dc23e89f5059a285c0cb85010f4e1a24501868b08fa1a0c4fb80eb0cee27d450b86850f461ea45d780330d12280c345847d135a2fb410489fc806703444fa82cd13ee280401982f31406068c3c084d7055602cc4e6820913f902ce32c8ac106fa02cc38289fd00de048c18e84710271065e57880d113fa216426b89cd0e0a280434d86a102c200cc040825706fa0a4209cc8c513b9048e4fb80b50512065c23140b39402198425681630ec61dfc26a883d0d4220c4059831d179503ae28085cb0f4e1a24501868b08fa19dc4fa868313ee0aa415285c10b6a0a8434287a903462b9c075868914061a2c23e8baf140219dc4fa868313ee1a1455a810b023a048c09c876b149e1ddc0e3838b0aea278a0e3ca01140611f45c885231686195c2c289fd015614b419189e309960e1424c828909d60dea09cc68914061a2c23e8baf140205dc33b89f50d0627dc34285dd133227942918657000227f4055852d016e0a22075c0eb0cee20dc4fa40eb9402216436b85af0c76167c4fe87e502c2026450f89ff0b6203ac0b0850109d6280c5c8858510660ba2075c1a3093a2a7c5018bd713ea068c163820911760e7c344868b0b7e1b5c0758407103e14040b0803906420dac09c814505a503ae280816103460b1c0888a3301d628ac0e34ae793ea280c23e89f70b8216d45738b85140200cc41b8a011406135c0d18aed13ee079c2ee870513fa1e544dd809904fe0a0428a8b2895db123450184d7055627dc500838b17e6280c576837d13ba118c57a4b5393fa02641fc4b2997d22832573ca0308fa148c573865695eb0c7405a4aed8b0a2b045f68ae78b3e06da55ac1770d12280c345847d0cee27d434189f70d0a01240e485dd133227942918657000227f4055852d0511177633084ad0bb92a7e28280390c1528ae0e489fa906704ec41949eb8b0a1962308ca0315320e0c4748a00832f27ec0cb82fb009218d2052c50f09fe0292301c6030c220c0a4dec97515d9232e21689ea86ab21944658815145622c440a89bd15121b2440188cb12ea0d542e84a8991ee29864ba894e937b200c4658203102a25d42e842679652099a45fc1850302104647b8975117d0f4e10b865686ab28ac0c18181137a0d542e5804b0c2a27ec4fb875f13ee034c20883d3105105564e58155156a195a528c2c9105e0af2515c20112ea2f32510c2d7022a36da4bdc47d1026157a2dfc2e10f4e0af2004c97b00110cb62df832c91b70d3c2a1400991b600224cdc34f177911a6595846892e70d4c3bd445383ee135c501432d88a60cb241bc2d9106d24b62c28bc6922f27e40ae81e7144122de02282888db7280c49686da9017280c28e85aa8fc3066443d44c195ce29dc26047938a9e1e4c4fe47d387722774364842d16b627d22cacb9d177e123a15ac2dd0f660ad212dc25b188e02f41858c21183e29846244449940222ec224403f93f2165401f43a196560e821d1c9f500760e8a3cdca2b13f91bfe1068a508dc7031c5c441cd839a27d2346c755153d0f5618483d4884b061c37f4215884a085233cc1831771189e3d986268c0306143004667830219e21dac3b51401198e4e58b5288971d6c225465597aa27ea30cc97513fd152e34689fe8833266c50140b380fa02ca193c871116d) (q (ReplayFast.packedGroup 6 0x21e4fb81670b55009604387990d0a009405f806701ae018406489f714061d243ad89f5053a09ec5478a0118061604384844313f21a9445484d70d6a18143568692804b009c01280d90c5e021c3d288fd020e27fa0f0c587151107160b08056804b021c501875d0eb6009c3428a8f03c211c423984ef0c5e15cc14d802513ea135c13d88a7038a28020f0c0870f4a009c47e810713fd0716364899082cf1e9401388fd019e18bc4ff810792ea2dd2043c2ad053e041c38b89f913f6021c286877e810f041c4fd871713f20ab4286808703d62e0a043c087004e041c4ff80d313ee031c4fa871d0e3623f40b381d31405059e4968a01064a0f42087c59f1559041e04380d9004e035c501862f02ba27fa06dc1e10f29021e013808713ee033c064862f1406036c5fd89fe81b7021c4fb802711fa0ab41518685053e059c4fe8099038a1c6c38e845313f602bc395810f020e1a9c1ec80a708b227fc06d8a00838b021c4fb80cf004e0324501862f02ba27fa06dc81301b5059e4fb80cf004e0324501862f11fa265c438886f061227fc0aec8131511021e0438a0281871c5c54e4087810e204c4ff4087818627d42968027054e0a8c342829f140a2804043869f13f61f940ae89f50d0a059c38b8a9d0f8e234c01388fd116a22f4242896c82cf2d2c4ff415d82ce12240ae848d038a13bc05489fe838b1a145028a01064a016457d89fe82bb1c5c4fa8a9d0d0a28145008325075e020c0ae86c917c6260c4ff416793ea1a7c4fd87e50e2e2a745028a01064a14b412c808302ba1b240b3832511fa12340e2897513fd0716553828709de01620b3cbe3130627fa043c52d010e02a44ff415d91521abc52340c3804e030c05f862f015227fa084c9f902c20902053c9f90a1a029a054c81302cd029e0ae89f8810f009c54688fd055a0a9c14f89f900622e0c0b0806700c2015c131825901d22ebc026ca01091a279a013c685010e207c05389f70172034c0268027140101360e289f4804f27fc05389f7017227d40698a0317ae021c40f80a713ee034c1538a03009a1d2419280b913ea032401382ad05460a7c0848087014e27dc50180c917f61194156808717f629fc02682a717f61d244fd83f1015202ac19b8b36821327e42868975021227e4286874902ae0cdc4fd8789166d042614484650002042445f8a3711ee0a3c4fd8aa309ae24b431b809b0efe11643e98b0f0919051e4fd848d17f2011c28d81f310a9013605389f701a602e44fa80c9010e207c15682a70d0a071450083250b02280c026814713fe2fec53f846507e205640bb83110936239c49f8975126213544fd4147809a0a7c34282a7055a021c05389f701a6207c05c89f5038a28045018581064a27e42868c0702c21aec24d805711ce06f449f814706be28c4084872b07e227ec0bb84d50a8e27fa026c29f0d0a0a9c1568087014e27dc069881f017227d40e28a0114060324151821b13fe11945fd89f9009a1b5a10dc52b13f507165028a02814f27fc5018087103e1a1421188d114ae25a44548a990d92029c0b3846500c2300a0b3cbdb151105763bf8777091a00dc3f640a793fe23443428087103e108c50188a90d9225a443782ad054e0a7c15584d713fe18544a588bf0906059c52b8a01014e0aac52b8a01064a25a454c894b0fb6115c2f2867b13fa27d45958153108205720b3c2ab16822cac1ea415d8b7225da06ec63d0529029e3d8843b15c901364fd81eb0fda0134245408782ce28042c089ff1406021c4fb80d3017227d406480cf02ce280415682a7053e204c26c832511ee264c10d89f901ba086c4fc84a3010e27dc0698a0311ee264c15882ad12ea0a7c0b38a010b920c9405c89f51026136406480cf054e0a8c34284430872103c454855717de2bbc43783091512256c57b815d140623dc4c98a01064a1de40538755113614e4141891b04ca090c4fd849905d61582053c35b11ee280419289f713fa026458780df066624a4487817709321e5405388e282bb1cac05982ab160a2d040bb84d7121e2a6c415892e81bb0db402c815d13f228041928b0502ae2d5c0e2849b01ba2fc40a2838b16862b220aec289070a1de42ea80a1079212341e0823d16de037c0ae8337166d0bae26780070245086e251808713ee034c50188f713260ac41568975053e059c50085c9064a02e44fa881309b2032406782a705461a145cb8bfb0922126457b80e7043628041928a0311ee264c5cb81590921086e1448001070a2bf43bc835b05d62e5c2488163093227d43da8717140623dc4098755139a2b142f0852f0b8a18043028295055e26c410d42eb95a2110c21c8bef13ee27f404c8a0113f60bac0bb81d51252044c58c80de85d727ec4fe86250f2a163c0538123052603fc17544a3810e27dc50188f71326059c50083250192033c15882ad054e16b439585d3172e2fec24c84a315ed186e27f887a8ba727e45ab817113f50d9e192836f1472306a143c50f09fe255a11ec3150c3604360af849a810f280c4ff881302ce2804192881b13fe0ab4153829f010e10b447b89930a860d9c595810d047a1d6c3aa83d513fa1604000868702a60f4211ec29f054e0ab40b3881b13ea021c313810d14020c9421689ff11ee264c1b38b2b06de150c34289fb070608f40b38a01064a0ab4153829f0e2e) (ReplayFast.packedGroup 6 0x27fa3e8c2f10fa2280c44389ad11ce2fb42f6859f13fa210c104838a910f301c50047d193fe28045cb8c068b6f27ec0ca8777091516c601288288adf167c2b785b08b1b116422a806c89e323f459984f1129d0ebe4fc82890b1a16da10cc7f907ba1f4410c4125824a0eba440cc8b10f7153c589487398da196242ac3b913ba0ecc4fa808308861ecc34a461792ea2f32209c81f08b2104c452440b903e1b2420588a68aef185c63688388a2315dc50042b593ea020c03182b50a2117ce69f85f2909f2064299484d88820bda424c38916191ace364842d115912e610686b280e30324109807085730af452f82b8832f166c0cb43f98a3212e2046c9fd011a0fe2421c9f9033214143cf45598ab227fa41ec34f0fc120ce14487d902b20c421dfc3bf1a9235420e2c9f9058e07123eac9f70132013a266c2890c5e2f4a25bc9f5165611a43ea859283fb025c1c481fc85030a0426684b6903b01f44b5405193f606b446080511579154e40e8553151d0a461b989d0823f27dc08f82908f7f25043df853290371fc4327821710011fb64fe80991002298c47847e38b0e2a9a0fcc1f9039630d42d542b381a60bcc15941bf93f214340df47d78e2e1d8648a89fa8c8b273432246598d7a2c4c3cc854f0f5915de21787608a6b27dc5d588f30aed0ce619c85350cb11f4e4fb82fb133d1f0e0ca8b068f8327ec0f989ba8f731bb449c47b78b56251a3d6cc81128d125e28c8bb08927125c53b84928e9727f4641854f19162ac2001c003039630d44eb45e18be22adc3a58c1e8a7714ec2f043478c0e1bb437d8939068d0186475806081bf272c06f47818fa62802183c781060d0efe6b683be81e335b407845ad93b216b23d2c9d91aad1e8e3e185ac87f7328c1fd4799994629aa12dc25b18f11c3612d8c7a8017096c00540bd817a31e2376c0bd18f5181e05e800a81ab0354303460981aa18222f8c0d518ed07e60fc85f08cbb07e43764003800617c210ac6390e1905960b28a0080cf085403342a5854a27ea049c65d1405003600680928c37119c30d479190b220fa1f1c86507c513ae2e584ea8abf157c50140bb870602ea331cbc91405009e01389fc8bdb261c50142f7935e198a07ec0fd13e9065e17b81968b7f085c2df44258bda280a0c5c18b084919e62cf8b988b231d5c33c45899812280a0c9c591140505c60c981708197032c2c4439b9602280a015c0cf06a606d401540138736004a2c9c59313e91d4e4b288bd0f811b7632687530db90996105826487a723f41e946678306199a3c4c8e717d9178637d85e0868f28bc1a345e18bc20d1a35ac8170d6909de46886830e2e204c13b8b4b0d6a252c3e788b5117a0d044108a0f12de256a3c0c0030dd90fbe47683ee8d6b185435a448993fa320c2a784888c2f27f4640861709111cfe39e81870e221bcc33c459191ee265a156c585083106ee547895a8227239c156405b81c6016c0dd406b93ee023c035811282e305c42c84589872216222dcc5b9167515962bc88e31379076e4fd82f102ee076a21ec4ff176903be0778564882b105421e8e408167163405940bb885e02ea09dc13b092115ae500838308ed022e039808b0722087c39f407b80420064164856b00f6082430f469d8f761a7218fc9f9063e14144c7477f94060d04252474b83de27ea386c38f1701015602a89b48def2a6450146e385c219dc15946d7940211045ff46bb93aa221a2aaca0100f2155200ac9f501021104164890a802700540098ad48d5f27d433b87b88d5b280c5d78ad315091a362c28bed0d0b11f4501467b8b9629c232ec9cf0c8b148432b45939102164a09bcbc3178204dc36c8b108c83020c03a846e8c6f007c00c8a01085a243213ec79104fa27f2049c8310125189e221842d1695182e40989588c03065443945eb85e61b8a2f2c195096907ee2e581fa8bab23dc06843e38f0221642ea83e28bc320e451745df8b962e1432044d593ea19dc26a449f8b3e195a120c18503020902173c2e715bd0a1e468894a84bf27343a188f7093e177a0adc9f902b60a1c12f4165891a059414945d587ce280214fc29f13f1174e4fd8be113f90c062cf83008b7b143438b89f8851b079c0ad828c8b5b1c346a48d548b5707e42f5458b987a2d3a2afc8e715d502ee05180ba8a8f0d4c3f14537852a212451c437b935a239c15640fb81f6182c1bd44eb8346034c463864913f9135642789f4897b27d42d28536894725d42de410193ee115408044a18f462292244cc8f1949115e3ed8bb688771ce427544238706304a1eacacd1026157a1e4c30903c10f063d2875d0eb607821d7c8b90c7e1a8a1d2c81313fd0c9e3d9868d0c6e0c9a1c9c815161501b642c806c871711dc2744301939a06da175c7ad07250ab62cf8658854728041c1842d08ed0a7e01b81eb0cc90a1e07280e9038505560aa8a02850729244fe42778e2e2d52132c16f0fad098e011801f13f2056c3b58a78848729e40f589f884830c24083423d86020e9210dc50f12c61e7a0b3c9610f6e22f44d2865c810f22a456388a680cf162c2a7864480c32fdc37b4025804a280a013c277094100960128685004e02fc03380d700c203244fa89f710ca233425e88ab0d92300a013c027010e0364317802511fa2bac3d2810713fd021e0128865010e0094432898313fd))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c1c182a30ed6022c57f833109521df20b8c749178d01ce3a481d701d2012c0dc805d01862ba40d782a713fe074c53e8a01070627e415882970532122c2db817103d6079c294890300e611dc14942b194020c941c180a714610a9e3a4805d15d22f6c4ff429f940227e401c866e84fb27e4286891714020c943f0842f0706224c41a8b08840f1d2417541b98e9206e443788710612073c4fa88590bb9073e02e8b7c837306e407481d6837323dc4fb804b074a075c1798997086e0a9c400418f993209f464b40238046008458a418d831a063c2ac401b8372073c2ac40198032006c58a41d783ae1c5c0ae89fe83af24544fa406180c206b4501858900c221bc4388309032a27e432f83ef040e075a030c06113f227fc4098a54825734d4058406180c227d45018589114621bc4388859140227fc41e841080c301844fc8b9713fd018650183c513ea012c4ff82b1140214c4437887102561854550829f11ce27fc4ba881317b601844ad84e717ea26da14fc97507a904ae501853113fe1d241588a01078a0dec4fa804b13ee278417d84590c6a21c443786f70e9215fc47389f5172e25d4409830907aa256c2878bf508820b3433f829f0cca01f4246876b063e1a9c0958364878b27f41d1ca03139a17b2158ca030e9223b4331425595b207d211eca011b0a045422342038072245c19285b883af27e438b865f03ae08f41d140618e8e0c2414782ed00c1080610182010f5508ae26b88a6845327dc17980250215089650188f703b622fc36d40b3906205bc059421994061b44367833883e327dc17d883a83b3320c15889fc82e7200c4ba893304560e6209ec137168903a650186770c1e16c43d987490f5606bc3568a01085a27fc1c1832504aa03a415085cb17f6029a074c7b30b621d2433b87ab0096183c10180e9139a1ab4500838313fe04f43a486ad1402183c2d887b30cee1eac0d78203009603a42168383064a09541f580250b7a27fc17680a30d1a150c1b784270ebe12341e183c513ee188431a8219123e2abc4fc868f03d21c442858a18827b04f40c988a31142135c0ed8229044a07b44ba88670c9503a63a486ad0f6619dc3d589ff13fa0bb44fe80a314020e0c21681af0b7a0c942a1825507ca0fa4246816b0c6a07640f189f902e603a40f88bfb0aa21e54091829910a11a3622c88d1107509562948255077118fe1768025057d18660bb86248c1f16c4025860f14061d245be820309ae064c4fe802505da27fc4098bdb086d184e55b874a8c1f1d1438d8b7c8b631e7402e455b891a0ee22abc71b1015147e5958854899b1c5c5d044ad90261362250c083076102c669e80b0877f25d43f142b1956e220213bcab70d79044601c846881db066c0cc8a8881bb216441f40b18f4a0efa04dc7ff111d021e23e863a80bb017440989fe80bb021c4fc8a0300ba2fec4ff405d810e1ecc4fc86770e2e280c04d8a01009606b419284ff00ba1f1c35586b913fe23dc24286270c261ad44ba827707060d3c07682b106ce299426b87fd0d461bc406e405d93ee280c33b81ad010e1ecc4fc871701362804178804b004a0c9427f88f7090a10dc37b805d11ee1c5c45e88b50222009433b81ad14020bc42d4878f0b0202c2088c9fd0f8a1f344b6405d97de20ec08889fd012a097c5c3829b14b61614317805c886f27dc0c983a1107627f2158c9f905e21e843e78a030f6603b443884d708fa0aac25686f3090a05dc0f184ff14020c944fc8443117a22d42ad869914ca155423240ed89fe280419286770c5612843598b35132229944a280f5086d017602582f1021627dc50086770f6602c456b89fd00ba1cfc26b81d710aa0f9c2468463025a1a4a058c10b13ee20ec5f7805d016203b202eca0108860ee4246805d05610e8622c845514350ac602a89f083db0d3c216875e824b0f0c1e58110813719dc45c809b0d7222c442c8a02813719dc45c863f05e2012c4fb8bef140600940858111024a026c0eb877e83b725d451b4087810e1ab2092c8b90cee1ecc09286ae810f19dc500808703b6110c57789fe83b7076c40989fe83b7280404386f705e2280c1c18a1b0d7227dc47b8193158627f40ed859f0132099a0edc6f70706064c4fe816f10921dec0ed881f1435076e22c86b913ee02645b041a9864a25cc266408794021f442168087102627fa043c0870fa2110c50186770c32183a043ca03074a221c4fe87cb0fa22804220843f14ea16c43bb81ed088619dc17888a70aae021c0d484d70d1a1cfc0ed885483d321c445641db840e0e820d4c9f7140219dc3d9804b03ae0ac434988550b82042c2ba812e810f27fc3e884430aae19dc45388a9140210fc53a84390b621ddc0f4882d1056021c28c8123115a075c2ba8854810f012c0ed8677088622a441687cb13ee2fbc04382f10a3e06a423388ab0d5122b64e684d708fa2d92455c0950271221e33b87d1088628042d88439087e27fc5008777182a204c04388a908b21ae44e945b18fa22804178804b1406065424581e3155e05dc4ff851f885a19dc221804b0c4e204c5a489f717de20ac28f85b08c1f23dc453894f146e080c26b45ed9406239c2f6423d847a183a1d5c46509f10e861d583a08fa31e843e888fd110e012c5008325004a11cc23881a50aaa0a22443c10713fd1f463e88a0302ba) (ReplayFast.packedGroup 6 0x19c43880dd13fe05ec37984ff0a36145422581770e920cbc23e84850e7e2a6404c82ed035a051c0b88be30b1e1b2421c8b490246001c2b04147813204140a3814995ae09fc0878268825b1d240b8810f10a9044650181171532019c04282fd13ea03a406e87490d5a1ecc4fb809913fe27e42808975025a145428d8325059e05244fc82cf064a146c28a81ad13fe14044ba8a9905fa27dc04c8025069a0d4c418813105ce1194082800d011205c4041858f092a048c0ea84510ed61b540df812f0221052647b81b1058604140b8858f021e147c0a441b1864a019c4fc85010e9206b40d8422980ce280c54c81ec825b019c2808a03022e2a6404280dd13ea1ecc4fb809905da00940d6819709f20c941678353069a20c409882e708ca00340448083092a075432a829308ba04b402a89f108dd07562658135098a2f741f1411780ce280c3a486ad13fe2e4427f829704a20cda04fca030e92019c5c886ad13fe13fc14b8251066d02164fa80dd00ce280c3a489f7013227fc17685cb055217042da84ff045603fc2718085064a05ec379873f1202112c0bb830104e22b0411f8490810b019c27f80dd14061d2435689f50f6627dc04c89ff05da009459a8b91073e1b244c889c106f60fac14b84b7010a027c08b8229079e0754139422b93f2019c27f85b5054227d407480dd14061d2435689f7013227fc17681ad11ee204c4ba822b15320c940d8422b902623dc15485cb004a22941d08657140e06a406f417b90e228641a540ff80ce13fc06e8a030e921ab44fa89f7013227fc17681ad074a0c94409822b06961bcc225817706021f044dd862504e22cdc5f1858f01fe17dc21c817a874b2e4414b8251066d0dee1928ad707722b4424684130fa90cb659a88a5140e06a424683250f0106c60538171021e0ee442a84391656305433240dd865a280c4fe873f0e920f141968a0313fa019c17e837b01ba28043a481b109fe110419289ff074a00944fb82f3023e064c54c81d70b0a2e1a1d2c7cb12d20a1c59e41d795ae224a0d8c1b1065a037450089fd00ce0e0c0f681d683630cb450189fd0e7e1d241e281b1102627fa0d8c3a5065a280c4fe806707860dec06e8a01004a0a844e687490362110419284ff09e623dc4f58596878b1a2434589990a450f0e4fe873f139a1ec43a487cb0fce1c5426b85230ca21b7432687650a7d0e96501832d045627f207ac07d01ea0a4c0a289f086f7280c19689fd0e7e27d417e834b03250d4647b84cc869719dc3a4887110de135c3fa805d065d0cc64fb83a1022d0cbe38a8a0884571d2438b822a83cf1c5c0f3825e8457097c0e781e6836327dc0d8822b01f90cb64fc80dd180e28020e3c4ff038d03764fe80dd14050c7e40c8786816b280405a831d13ba0f0c1e5811885fb204c4ff412993f200944fb812d05e62fbc08b8b250525045e4fb808f0252045a17bc2fd06590bae233859d065e12fc1fc406181d20182158c04b095d0a9e23287e085472e943f642978b0a25144a682f684fb2284500832513fe028c21689450c6e0db459a891f1146120a09bc137089906a654c8389070a2bbc59a8443035109565ce849a84571b245f742258e6a1ce412a406780ce280a101c3eb02e108064fb809908aa15c2096c9f7008e04b411441b9869606e2092c9f7091a011c09241d78f9227da0dcc0390a1a0c6c36f406793fe2fec4fc819500cd055e104856c80cf27fc409806680e71b2c31e81cc80cf0a5c4ff8a8900ce2f6c1c182010cd2002411289f90a1a080c3d988f700e60c94313815703ae16144d489a309020cfc1e880830afa0b54234887f037216920ebc9ff11ee22fc4ba8a370e922f1a0b8c27d13fd055e19289ff13f214344ba85430e760e041a5835102ae117c14487ff053a1042033c1d713ee026417d8bad044a0a5c4fc8203172a08040f78c2100e61d2419282a70b0a26b44d489a31c22019c4a2833f0496029a033c30b0c0e07e437686fb11ee30d42d58ab70bfe34d438583251cee27fc45f8975146e2be46c281150a1a35243a48e4b1b32370c33b817108a608ac0c986570546110c6418613138e093c1c087a316621504033871f1a7a04ac1bf8d511b4a36ec53689c508b6386416b85fd168a008c068856c854f27fc45f8975146e23dc5e3422593fe204c4ff8224852f27fc4098a0113fe0892101c9ff1026075c0398749052e0a9c3a488f713fe25d4101427d87ba225a100c9f513f227fc1008a0104fa03b44ff874900e6075c47b897513ea080410182a684fb207c3f0420393f2143448b8a01070610bc420827d0fc2080c087834b06a2120c22f845906b6108c58e81570e750a9e50089ff13f214344ba88f702ba204c12081710e36066c5ed8453166a27dc04c82a304061104192881c840727e422082028547120c22f845907b50a5e4ff8224840323dc5d741e78c0a1a820ebc9ff13fa05c40c941b98ff2188a0b8c8f702ba090438d84d6818722d449b408b9a7e3544137407380e627fc04581b903ae27f40618905064d030e0dc81d713fe074c50082a7085a0e0c3d9874900ba2ba40d780c313f21c6c10080e900960c941588171052e16142db83b88117075c0dc874900ba2ba40d7804b004a030c4fc88690e92075c02e81b905da2ba40d7804b01d205d41a280c313f2074c50085b70916)) (q (ReplayFast.packedGroup 6 0x1ecc242803308b22afc44c8a070232083c34a846f165604a42ae86d90afa00144b883e1052a0d6c297407d9026280c3a4800711fa27345618067074611cc23889f9004a017414481ad0d5a2fb42c2806301120c9454680e9006622a424186c90fd60ee41c0829307d20f94091859480c70a6403180a713cd01ce03384ed000d018609a80ea80bb01240d2400794061d2400386ad0bb9001e4fa805d13fe036c033807300fa27fc1768007035a0e8c0308085172e087c10e813913f1018603e80671406017400385ed138e26fc298886f10e22a6447381ad13fe27d433b84ff00e625d417e89ad0e92044c5eb80610176001c030807d00ce280c298886f07460bf44d68749022627fc17689f50cee027c039807d004a2bc204fc9f902f60cbc1a9834d05561984418809e817713e45cb80bb0a2a146c4fc89f701320b3c0d880c302e1036e5008bd71405030e1618104813f1184232407380ce06b403e82ed055201cc04289f500ba27fc50180070bda14c44e389bf10de21c407480bb013d021628c817505d6021205dc8e70cee204c4ba83091696256c10380c2813f27d402e807d13fe280c0038bd713ee02640338a030a622a6447385b5054227fc33b85a910262e5c0d8408587ea036a03ec9fd00e7001c1d1405d93ea19dc501874900e60e0c0338007140626b43a489ff0b9627d40d688e700ba2ef421681ed0c362cac17e858908fe22840b38a3913ee018444f89c70906211c10c859280e72804356405d814627d433b807300ba27f439e80070c22019c4fa87b3140626b447389cd167e2674560889f09fe10b41928b6c80e7280400389fd167e280a02ec34f00cd001e003867713ea1a0c4fb8067016e13fc06e82ed004a02645f4811f006627e4345868914061d2423e86ad140201bc220832500ba027c03e8a99133221040eb873f10ae03d4039407d80ce001c33b89f514061d243568a0100ba027c192844101ba01bc34189f7016e13fc176802501322fa408f8111035a2e4459a85f7109a2b5c03e829301ea1314265831e80bb280c3a480070d5a2804192867713ea110406e806f0d121a2c23e806709fe1a0c1768025023e00cc4fc89f705420aa407e805d153226640eb873f00e6215a02ec32508fa13fc59a8523093e165c02e862480e7043c30c405d82de1192003ca03000e1d2435685dc800f27fc0038a0313ea0bf405a8a0101ba019c4ff800713ea021417e805d065e23442418a0300121ecc3a4832512ea17443ff80bb00ce03744ff800711a227d404282fd1406120c02e832f09fe25d42e887f9064a1d2435687b30146236c21687af11ee01cc38b892d0dde14da05dc51712d20a1c4bd88b5117a05ec3fa87db090a1bcc3e38a0f0ff6094c12789f116561cca05ac8591469017602e80dd004a2bc44fc408585da019c0d682b101d1017606e89ff13ea001c50182ed010a204c4ff80670b9600242ef8a01064a0aa44688749035a145c4b482870d9222d445e886f02f61fd43ed84570de624042258be30f8e0174242833902ee0f9c1f5848304a6093c06d87fb0676138c1b6408580ce27fc4fa85df1402301c4fc40079406001c50088591751001e0338007010a027c06e89f701760bf403782ed013200945f4811f14061d243568441064a02dc05a8a9100fa0fac22c83b7114902d607a80b50a3603fa05ac00713ee019c0428a0301ba027c05b844109fe1d24356806f05da02640128be9023e06b407a8643058a03fc28a8123020a163c140857505260df405a41118a36065a07fc4ff00de06b427c88f708ca05bc0a98301091a2cdc561892481eb0c9427f82ed035a08744188465109223dc57b89c1062a16142ba816b17da0524091409f89fa15ec22282fe810b280c07a886f013e21c43ed8a99000e019c06e89f705da009408f80850e921ab415482a113fe13fc220832501fa075c2c280ff02d60c0459b40ff852612542798813028a0d9a07ac0dd00ce280c3a489f7000e00942e085b5010a0aa415085cb00de27fc0d6839f166a1b2407e80b509ba019a05ac0b50826270205ac9f712ba1b5405a846315ae054c3f740b58646261424c409f800e019c06e82a900de27e409882a6810b019c06e89ff0bbe16d415485cb000e01bc17689f7013200945f4811f14061d240d6809f010a2a640bd82ab0de61cfc480844b02ee18942c7810f06fa02d408e81210246036a04fc06701ba0aa4003806f13f204c4153408597220e7c59a84ff064a0a5c2fb8ad701e9001e06e89f70132280c4ff82ed0e9200944fa87b301fe27d406e89f70132280c03389ff05da1d240d680070a321674175808505fa027c54c887110de05ec3fa86f30e7e112c02e88f1124e014410182a481ff28045eb8859179e305c2c68209034e2d7c17e833112ba1ca2042c06701ba0bac0ba859d14061d2435689f7013227fc176802513f214042b18b0305fa25d41968a9910e221bc18481cf02e20fac2468047092d001e0338a030e921ab44fa89f713fe03a404282fd022e2a64438886f02220cbc3ed847d01fe13fc114832509ce128c4b280070b9205fc2bd8ad081ff0444501806701ba27fc4fa811702f61bcc22581770e7e1d2443788710fea2a6404286ad13ee0bb401281ad032e2e6c02484ff09f20d3441880ff0c4a174c0928bea800f280c5578351064a) (q (ReplayFast.packedGroup 6 0x260f58008828f1e8c058814682eb087c42740918b3a0824176817504f20242010c9fd05b608b420f8b26803f28042c0801f0042059437b8ac88443269c3a9421d98da307c0fc8c7513f2018c206821c843f0b2c2e4421d96262424636865916261e4c112418f94020e0c2c083b50e0a0a4a0adca2d13ea056c02b84db152d05be38e855680372d141378023003610ec1bc40379402160403f83eb07060eca002c037058e1db2001cc6d175a000c63a8c8b13ee2e540b78b130f32001430e8a4d0c1105be0018c75172a27d46458b130f32063c0b741df9402077c0b342198b0a160457087f082cf2804192842d180e059c317420f920e0d0433a827a81cb02f4072420d8b020c942a189c115ae0eea103c2dd0f6a070a0c3c1870eae148a101c42d02cd08060a2849483fb27d4157854513820a3c364867511bd07d647185810a061a6c5c941ed93f20b1c01841e790b2252408d88dd0681078e10482ef061905f64d0817c83af2e5429a89f483ab13440b241cf8b020ef20dac9f90a1a06d20e5cd991b1a36844aa8be507fa0fdc36081f502e1022e0458d8c838b167c2d741bf842a0a4a0dac21104260e5c4bf828881b3172c0da80d90a6506de4fb82ef01a6303a0d8c521110501b63368a4500da2afc50241a993f205a460341a78706172c0f640eb9c3603aa0d2c1a3058e1604280815b03460b1c0b081c5145a2dfa0cbc6b70ffe244449a417f92421ada0bdc72b0a6505c669a83c682df176c304416993f213fc2c0897f0e1218ba0b3ca01072215520aac8650d89054e4b188fa823b04741668195140627fc47b85dd10b212944128222828f150407acd99022a03d208ec1470bba280c08e879113fa0bb442c89ff104a1ac20a4c5cb154d051e50181ad13f22fec4ff41399406219447b815481eb1c7c07a413591a219ac32540c3882a030a098c0b90969043e08781f8825b392c372412990262982090c515174503d61bf80f4823b001c50187491645045e17d81eb008e25d427881e2821f23242c540ff88ca2b42019c003119200ca07ac82701e903f669a87a281eb1cbc53680e1165e100472186e501b503ce3638e4081d710d471940e99b4a1c92072c6070df5002e00586fa81c339dc37340dd9cee1baa06dce7702d10356041863281870c4c12d830b187a16ac0e58c750bfe28bc58f89b31b4a36ec53689c51c62322c5898d3d1aa22d146c68da11b6e0b5c70c8e2d1c8a17d41d6800b0df61c2c3d185410e3e0dfc398852707e60b8c75140bb801e12ca043c0871405027e3228a028113097c50140858b360bda008c011040101f63b18a0080ef16d4168407384ce27f2037c20d03f9018e03180d480cf061c2c8406383f217c2019c307169d003630b89fe8013011c0f1400780ce001c2338a030e92002450086ac8013019c0038a8d00120034037862f064a151a006ca03006627f439f8009000e019c47e8bed132e135c14d862f00ee2132004c9ff13ea280c33b800d00122a641c18a3c801327d40198a03001a001c03380e9011227fc00487490d5a19dc54687b111fa018c438886f02f61f6c42b8221040e1bbc313832513fe23444fa807d064a27fc051889f114625d4039407d80fa207c44e897514ca28e42a584bc80fb12144ff88a9090622d445e87fb06720d94127825316561cca031c32513fe23444fa8677151a160c31588cb01421fac4b589751472301414980830a960b54031407394ca28e43fe84bc80c716940e6400d9406001c03389f5011227fc239802513ee003454c884912ba204c1d0400d80ce001c0198089140627dc4fa80850cee1d244ff802500fa23f40f6806302f6215c0bb8073087e10e4364881313ee026408888fd090a0bb44fa8471035a22a45f788cf14662574418862f057e0c040db800d01e611fc2c78083141a26a452382df0ab901ce00388fd00ce27fc0bd885702ee0c944fb811105da11c45468025035a2f8c03982ed053220c4428804913d101ce15f823b0f29018e033807d000e022450189f703da0c9404c89f5010a19dc3a486ad13fe0bb42388a8d004a23f42c1853103ee0e7c039881f00c603840b5848f01ca09a2039c9f701320bb41d08a1b12ba20c4039408993ea27f4042ca03006603a433b81e680fb019c276800680c70c94364889d180a160c2ad4033800e019c019806300de27e423982a680c727e401982cd14061d243568067000e23f40d689fd17da27342c28ac3151a0a7a019ca030e92019c4fc803313ea018c54c8531035227fa031c9ff0112204c4fc806313fa02141678a0300ce00cc3a4800711fa12144fa80e913fe23440048325004a14143d986ad035a120c04f86c9116a22f403e897307020f5c31783390ff6025c16f8971147227c426f8b2b0e5a04b204fc9ff11a227d43fb85171162266c051827d03be2cac15a862e8113019c2768006810b019c4fb800713f2009402e847100c627f441881fd0c5d01f623889fd00ba20c40fe862e80e7116444c8a0701be195a031c9f51406001c47e899710de0c9c5018749000e23f44e68ac313ee019c239847113f2009402e8289035a1ab45f6858500c601cc17381ed13fe0b3c4fa807d14061d2400388fd139a2b0c4fb806708e611c44fc802500ba0a240d686ad17da161403189ef01060bcc04a89ff090e2a344d4899713ea) (ReplayFast.packedGroup 6 0x27ec027800511fa27345008755158616040cc84e1173a01340f6404f82ba090438d84d7132d01264fe8c830e96153c64587a30a8201240d48a008093392c0ae819b186a1cec2d58049128e2b7405880f4809328042c08adb009201fc1f58a3f15dd013603c804c809328042c08e3b15b6134c03f804c808327d44ff800317ae280400989f713f608a45fd403f872e098c121852b036a06fa00ec9f713ea27fc0018013180e28045eb803f08aa27ec579850d02c201044fe8265071e007402489fb13fe27dc001801302c2301c50089f517ae23dc0208af313fa099404c82fb0a1a167c0e282170fca006c24888590559012602389fd13ee026417d807302d604cc27482930b4601ac18d81d10392124411781c2808f27dc04c82fb08aa0b1c02d401d93f6004c4fa89ff0006301c00e8a008083000c0098c071402191a01fc013180e000c4fa89ff0bd22802015c34f09fe10b4106401b93ee115418d83210c720854306401393ea27ec4ff89f7000627e400d802b007a27f410488fd17ae0bcc012803f013201044fb803d13fa00945eb845512ba04044ba820911fa1ed442c862f117205f400986771026088432084cd0dc21be2020c3c1038a02bc14181ea807f17a44fa403d91fa18ea015c9f513fe000c00d89fb13f200765eb89f705e6009442c8bfb035a172c1a781c711ee00f428a851b01a20c84552819313fa1f945088c0f02020a4c0938a68803727dc00189f913fe006c50081a70e2e204c544401b93fe000c4fc89fb00361c5c4fa8813003a2a2200dc9fb13ee27e44ff8bfb1402175c00d862f009206b42398465141600ac14d88fd09fe27d40018677064a1604179802512ea204c27081e50082280424683250b02265c54c886f17c607a40b281d506c600fa020c9fd03e22a0c2f38bee807f0d6c1a4401b940227dc2eb84ff13ea27ec4ff80030cee0c942c082f3004a1ed456b8981092a0564232801b003e0124085803f05520a842e085b514960a4c2cb84cb028a1314221812f0f5100fe4fb8a010bae13fc192858115ae26040ac846505e6006c00f8049035a0eac28a851b037627f410487dd03e228442288a68803f28042c0828910920c5c0b2401b93ee011c58c810a800727dc4ff89fb05e6000c16381950036180457987c3128220bc4fe82171096084418d8a2915e605842868a010b02301c1c6842d11fa050c05089750ed629e44098148803727d44fd89ff13ee000c163819505e632b400d88b910b20e7c33686750ce216fc24e852313f9006e6e189fb02c214340ca82c70a9a07bc5ca865d18da039469a85a113fe384405e89f5140236142c08325039e301c114848f1c4a23f47258bfb02aa30840fc801f186a31d441c8adb0b5628bc32c8146800727dc4fd800303f627fc5fd89f8800727d402989ff1026046c107885911ba049403689f913f627dc1798bfb0baa13fc0d684ed0b8216d427282b90582000c151881b150208643ff86fd092a0ba425384bb048a08dc5fc82750bc5000e09289ff13f22fec27289fb13ee27d4029806d035a25d4409811b041e21641d088dd05e6000c024895d13fa273454087ff100a0d12001c9fb13fe014c4fa88130236216446e820f12ea27e45fd85d5035a0494276800305560fc45ec828f02ee02ac09e40039c4a01b44fb82f305720b0427985b50b8213fc1d08a0500e2212400189f700020c6c04f849513fa28443ea803f10b9000e1448095019a013c0208d8313fe204c4fa805310b227dc0aa83a113f60bcc092806d012a013c6a489f9044222e445788cf1166046c1078bfb02fa294c2ea82b9058216d42e0897511ba36646e18c1f195a2eb469a8e1118da2e54194832117b21874389818712b6320c3f28a1112be000c3a0825d166234f461a83710036072c0614041892a01040a5809b1501052e508803e80e327dc179817b0512025403889ef009e0924122849106520c845ec8293030e1f92020c8e3099e13245ac403f82a20dbc1b5814b0892010401f417b93ee000418d8afd0d22027c1ad89fd0faa2d4c2b78804827b08d4494401b983e27e45d689f7027a006a092c05313f227ec4fb89ff13ea04940fd8bfa824b204c5fd82251409027612282311281014e4fd89ff13f22fec4fb8a01064a160417989f509fe07ec0d688130bae014c276847108e605ea029c98115ae06ec0ac89fd08ca0264104809d15322b44221812513ee19b43958bef15fa059458c80530fa5049625a8245046e0ecc092826a813b08244fb809902b228042c0832515ae0e8404e8a01019e103c4248ad0813b12d4318809d048a212402641bb93ea204c00e89cd11ee25d450089f70bae13fc1928581130212540b181590c521714232821f03ea06040c2829b0e3219d43018289109206ec14a878515a225944af81fd0a72110c3dd8943144907d626b898102b227dc2eb84ff05e60e8404f80010ffe1a5c11c872b051200ac024838703e9087e389806683ab28042c089cd0a42303456181d50a91080e5008325040504165008581043e041403e41cb83963862115c75d10da195a00eca0113ee175c2c0852b05e6119c27f847b09820074419872b00560124258816515060e1a114c581180e1c241ef84730c5e1cac02e42258cda21d2047c9f7011e288c08c42238d9a2d9a0f5c9f705f602640088b5f0e51)))) (q (q (ReplayFast.packedGroup 6 0x27e40f78a0313fe30d42d581d9108a03340ae8dc313fa320c227811b01be27fc50189f50cd6074c57d8a3d0dee03a44fd89f9032a025206fcbad022e27f404c8a0311ee204c17689f51172129442c820901ea0814457839b074219b40008a070b3e18c406f89db07120a2208bcd85022e36844aa80e10546389208dc0e913f627e4501819513ea27dc33581d315f628f437b8094823327e44fe87c313f503fe47b8a0281eb280c2038a0481c32dc439880e10802036c07a8a3b01fd03a60748a0317f627fa074ca03140227ec4fc89f501d21e444fe82ed032a27fc036849c81d31e444fe8209058e238206cc56701d226cc06c882714da105c39780e10802036c07a8b7112aa36845438d350be5045e4ff8b95011604dc543408b9a92022a087c1af174e27e2085c9fb186a07bc1bc40bb9406060c0c34017802e067405d41018cba043c4fd40dd9c8a037207fce45025903f672285f481eb390c09640f19c3638b2074cd3f0f49038672580e081b3150407440cd81e21c7a042c0cd010903460d88a02802304d44fb400f801e0042066c0330bc1030e21580fc816328bc29d80fc815702ac4fa40538566014c1cf4009801227ea057c1a513f102b64fa87570eb227fc50c84d8815718144044033806627ea001ca0310b22ae43f889af00050176067805c814f27f4104826d04760ae2051ca01058e06541798af3128210b42f7882e813727e4286897f032a1e7c163876d04c614ac50080a7064a16044248a310e120d7c3ec801e812b0c9416380a71461020e4fd8c350105023e6cc8115104d021643981ef0439020e0f787b680ff366411e405b9406016c32b407d940623b432b40719406239c606406b9406272c47389ab10a6106202dcacf0ca1014e33588630dc5013e50189ad0f11011e11189f6808b23dc0b940439b32045419e40418cda19a4411403f8d86288201bc93d008500ae041815a803b1bd410f40059406000e4ff89f50006074c500801d085a080c4fa89fb000600140e789f9072e0e0c015869f13fa167410482ed071614ac34381ab120622da015ca01064a160419f83e907ca00dc1cb82030a561a1c0d58903051201142bc83d102da057c24785070a1205d42e1855103e62e3200ec0051402073c4fc800313ea27fc35a83250b022bec335896b147a01fc03c84d705562fec27f846708ca165a009c51b010900164ff89f50006074c00e801313fe27ec50083250b022fec4fc8263000a0f4200ec0131402000c4fd84ff11b600fc1a781df13f22804192842d09fe236c2c089f5139a00ac47e801d0cd21d544cb87b51586227c5b6401d8b96080c31784ff14020c942c080d905ea0b941e8810502be0072015c02b140100fe50083250b020f4401ec9fd05da08243f2402185da036200ec4c7091d004e4fa80130006074c4ff401b8e5621d2009c01311fa27d4001866b13fe27ec500858100362fec305815d169628f44fc850f03362a6413181610e76179a00dc01b13fa08244fd82ed00262804192858113ea000c33589ff0fca2bec2778b4b147a301454c85e6803727fc00189f50cd6004c47e84ff14020c942c081690d6a25d457d881309de28f44c681e912d60a1c43784d713121fe404182f9043e062c2d281cd0e46128a009c00313fe27d40e989f5000619ac4ff8a010b020c9460389f917f613fc4c0815915f628f44b58a9900f203fa001c9fb13ee006c151801b003a27ec00989f713ea27fc00181cf14022f5c57987d908d611b431c8467151623f40b087550b5e167c4e789c31392025422a838f02660f64255803f13ee27d45008bd708aa0e3c3548119029e04cc047871705e6171c4f9872912ca257c3908191051a1574142828b027e05042028403112220843e2869c803700f44fd801313ee0104579801d0a1a058400189ff13ea008402789fd008e27dc4fe809905f61154579850d02c206641a7847108e6210c31784ed0b460e3c31c84b90cee1d443f280830bd210a4218801b0dfe30541b0820706e9011e029804712ea27f404c82fb08aa23f403589fd01320bec47e82ab002e082c0568b1b0f2a03042cf81c504f20c843ae83c910be1ffc156805a80d70e3c035859f038a1d6c3ae83c9030a217c156897511fa16bc1e9852500021ffc37e821500b501ae4fe886111de2aea02dca271265014e4ba89fd05f623f40b088531006272c1cc83d3100e0ab40bb81c50f2a08ac3ad82790b0e0f2408b86fd0aca123a027c8fd0c7500864fd89f7003a01040098af3007a23f4286816113fe28040b38581064a123c01089fb002601044ff89f715e6059c0018193102621bc4388410804327f4500858100fa0fa41f28945085a0c94409860b014603b42d9836d014e0f440bc8020809305dc039403d807a27ec4fb89fd05f627d44ff800300260074020804915e623f422a80990bd225d402788fd0e2e27d43da8af308e211cc3178639071e12e404184d50e4e128a027caa7102e204429281c516360e3c09981b702ad00f64fd89ff0006004c00e8041007a01264fb8af311fa059c4ba8813154d010671280130a1a27ec0f78161000634d44ff8e11172a197463680e5017a27d46e18bd70cee28046c28581064a123c2568041184207e463a88390e16012402089f513fe000c00e80130a1a2f5c500858102c20c9424788fd13ee) (q (ReplayFast.packedGroup 6 0x17c5cb84ed108625fc00f405f801227ec4fe80190412017c5cb89f880f3280c47389f510b226ac3c580b2803302d450189f713ea19ac4fd8009004600642e580bc803327ec05a802313fa27d44fb866b140600644fb89f503a6280a00cc0bd002700240d6820911aa0bb429980130042035c00c40238b0200244fe814d09fe0bb4104803d035a280c4fa89f9108625fc163849d061a0584246806700da008c4f38079015502f647388d112ea204c51e894b10de054a05ac9f513ee28040e98a0281670e4c05a409f94062734473809f032e2632058ca030f1629ca056c0090bae053423284ff04120bcc0d682c7093a01740b0872b00ce18bc2a6826106561de2055c62f003d00663178019020902a6004824b04a20af45908980814f280c00489f5135e01b45c880a70e9e167c23c404d90920132051c53304660aec06480cf049a18bc248409d9406239c4fa809d17ae028438389fc814300244fa81a303c601b45b1409d9406002432484eb10b223a44fe409593ea1ad4044408d93ea22e40554083819e2572029c8590412014a039ca01064a00244fa84ed0c4e2b42033c385071202cc424405781e21cc406e80570801018e50189af13ea216405a8b91102a203c3a6405781b603f471f805701e5014e45c81d300a627da02fc2ed061a009457840578ace3842005c00b00670404386401980120d3c27d81208013280c0048bfb13fd002600c8a0300122c8c066800513f629ec01989f705e6085c4fc82c7032a250405640338012280c00c8b230eae03340028ab900cd00660668a03000a002400c881f11ca00cc0c98b8710e221bc184891b12a100ce4fd8019103e033400288e5006606540874033995a27ec50180e9019a00140048ab91b0a28044e68019103e23946368b9513ea27fc4ba8bfd0c1627e46108263043630d416381ef0b560254246806313ee01cc33588d10c4e389401b81b30bde0ddc178803308421efa011c1bd00ae0d741af8a668033008c4ff89fb0032098a011c023019a0014472876f13fd008e00480cd000a23940118a03032621c44378309020e27fa011c9ff019a0014472808d010627ec094802313ea280c591815500be2a52041c08d0106008c4fd809593f20334002819511ca182c10d848d0146370c69a81151b0a36646368b950cba02f46568c2103f220e40588bb31a9207bc51780091406273461a85ab00c604ac422808f14da105c04a80cd01350256712803701c20ddc549408d801203340028ab880c709dc03140839402033400280091571018e43d87ad0f31017e066800511ca002401189f901a60b1c041886b10da1bdc4e6897500be1d545c3816f0792018c19a405f93f206541798af3058e034c500842d0bca085c41789eb06320ec451880a106da027402f8a78810723d449585e480e7033400280091572026c4fd40679402280c0048653019a00144fa89ff0cce200c46b81550a3a0e0c35d842d07da28c437e85bb051e034429080d5044d018e48c80668047033400288e50046258c30589fe8067280c6e18b9513ea27dc4798bab019a31b403181151b32197405e80331072002400288e501ca1afc1fd842b0b5a03640858cad03262e1c3aa886f10e2246c49183090aa62542011c07313ea27dc4fc8023140627fc4fd808d004601cc04189f8811b2bec3358813147a03b437b8094810710b42868543031d01ce066800915720012011c0cd0012001455c8a0080330334002896311ca182a004c0cd000a0024472876f13fd002650189f913fe27f4066801910ca27ec011800513ea05543e180df13f627f457980ff01960bec21683830546026423b839d02ee01cc1e685ef16f600240604019819a001447280190ede27fa00cca0313fe02345ca865d019a31b405e848901ca27f42a78c83184207e44068ab1085627e44fd802301320bec00288e512ea204c30580ed1a6a020c3d18add1236247407a80190482076c5ec875d178d00666e180cd13f6008c1518e2501fe04546cc89fd0a9e00144fa8cad16c60824596866d003203645028d84811b280c4fc89ff13f603344fe87c3000a2394409860b0482076c26b891b123a1adc5854023819a001447280230ede27fa011c0ff004627ec4fc80cd13ea27dc4fe8a030cd6001447289ff1026189c305824103b6074c07680a90436135c2b5820905da0f042b7807c804727f44fa89f7140627ec4fc87c3032a19ac07f89ff0c4e074c51e86f7012900664fe82fb004600640c68b150ade02341578a1481ff2804066800514062d3407f875b0eba27fc3c583c881ff27ec06689fd10b227d445c800513fe23943b7878b025227e410287c3073d03d64fe816b004e01cc10b811281d32e5461a810081bf1c3c3ae875b0ce60782066c139019a001c4fd40cd819a280c5fd89fe815719d405540cd940603344e688f70e86195c43780e9009e2b045618bed0f2227e44ff881315f205744fd8b3313f2143419289f5058e073c0b087690ece098c04a879f091e144c0b286c90d2a13442a48b78819b04e406689ff102625d407f8aa6819b04646e18cad172a197461081f90f7228bc4fd89f9032a07bc69a89fd05da03a44fa8a0311ee30d42d581d9019a29b4047812b1b0a0b1c25285bf01e903366568b950cba30840fc87b9145e352458f80e9022a36641a387a313f6) (ReplayFast.packedGroup 6 0x280c4e6801b0dee106c20e88f70055006e2e580c714061b5c42c88f70061005600d8029034619ec50182b713fa172c06388c70baa226c37b88590b0a00544fd401b93f6280c00d89fd0a7a00a200dc029003e00b4026801a803f216447b801e805b00a412b8359009e27dc34187831116012c4ff829b139a1d543e583ff0bb2193401683410b5d00b60168a00809f14f44fe402d885e031401682d901022e2c2b4404d80521bdc50188f7003e14f44fe40478052280c2af886506aa14943f487f28053000400289fb005229ec2af89fd042e066416385cb0c7d00a64fd80011406219400288e70f8607ec4fe89f7119a27fc40183550d7602c4500842d07060fb451887e90125005610489fd042608445008081035a0b242208465076220bc2b980b70052005401789f70096222c33581030da60ffa021c9f70172047a011c9f902c20b1c4be8023037220ba01eca03042e082401e805a807f280c10b82090b5e00f64e689fc806f21945014033859204c2018ca03139a00ae32b801f0381008e00582c913f22d1c08489b9034206e414440138026057c249401f94062734204401d84120c1200dc00b1402144441b831d105d00661048736802f08445724007818e001a009c0e701dd00160028011800204e2007c8bb08660e7a005c11d13f5001e05c82e112a627da001c889173d00064ff8a03001e000400188f7000d000e4fd8001000a280c00789f70f220254001400793f6001450189cd0e86001c2eb800b000600145f6876913ea1ef42c08a030e86002427f89cd01122b0c14d86750c0a18bc34a831104a217e2005c005135e21643284007800a280c50089af11ee11fa001ca010b02002427f81ad13f2210c131897f058e301c239804d00610006501800f139a27ec4738001000e1d5400180011406003c3aa89fb000e239c00489f5167e265c2968a0110e221bc19284571086098c04d83d10031000e4fb8023172e002a000ca0311ce003c4e689fb009e000c000800b1406239c4e68975102600744b1895b0e32303426b817f03b9002e50085d70b020c9400484ff13f2098c4bf809b02c20174317849b002e24fc261400193f6003c0018d851b322e5461a800b020200cc0008577195a28bc0618a01022a2ecc0278c8113ea27dc5d581d711e619ac4688085008e04ac0478011140216041928d8518da30d44fd8009172a27e4610884304c6026c0f7810b10b60f4471281710116370c03f803f008603ac20b80568007280c4738002802327dc50188e7139a00244fa8975102600744b186b512b6303426b809f10f21f7c38187710021000650188e7001e273400489fb09fe053400980010eaa008c50083250b02175c01b846508fe265c5618913124221c42a48bd90536230c31783330ef100060078013003e280400489fb009e02b4000800f0026007c50089fb00120824446804f015a27e450189f50cd602f2000c9f9029a000450085d70b020c9400484ff13f606b403784e509da057c12a40018012280c473897500360004409801d02a6060403840199402160450188e7139a27d423f8ac30cae244c49085e710e215242e68bd88027280c473800f139a27ec4fa89f70026001c3aa87cb0032004c0078a0311ce18ea00cc02b132e18b454e401393f627d44fb8a0311ce003c4e680190026013c33580bd005500de4fd85190122014423382eb0af20434149402b93ea19ac5008581001213fc10481ad13f2210c131897f015e0b1c0b080671556179c01b802a802700242e580128047280c42c865a803f280c47380028033280c4d589f711ce27344fa866b10b211fc05887730eea18542ec400f93f60064007800913fa08240028007035a0bb404c803d0bae02a42c08325004613fc051801f12d61b24501814d08ca0a8c47b897509da0c44123823f0e6e19e43ca82e10e5605dc5778ab30ef1007e5018859003d00f600484ff000a27f41048a0313ea280443e885901420ca44fc80a3003f0234053400f93f600644fe8009007a007c007814d00ba2e5c4fc400f940627f410489f510b22f5c03c86e9036e003c3cd8b1b071d007e4fd801913fa0024176803d029a017c0318073064a175c00f800913fa05342eb846500be13fc104888d1406239c508811105da06b44fa88b910b226ac3c5809d00a616d4036864f0b9e0e7c37484b509ea19e410282c106e628e41b48439074e0ea459580551596048c35385a700c215ba00fc06f0012119427f8a0311ce06b4299801b12ea033c00084711026054c00f8871081e0162039c9fb0032017c00489fd0412223450188e713ea280445c885913561e2c327839f040a25d4409878c80df280c004814d08ca239c04c82ed13ea25d440984ed12c6256c38c871309ae0e8404188c3003e1f54071840f155101860ff806080a700240d6805313e9018e4fd801900be00244fe8209111a280c4fa866b017901760048a010bae119427f81ad058e01740b0862f0a9a007a02fc9f9004602745004019940600244fa89f70cd6006400284ff00be172c0318a010b0213cc51e8a9900e5017e4fe89f713f6006400280070012053417681ad140614cc3cb82470496093402f8325130211c4343806f13ea074c501406f95f625aa02fc9f51406074c500401993fa27dc4fd803d001202d400c802500de01e427f814d08ca))) (q (ReplayFast.packedGroup 5 0x1944006802f046201341874013800607ea007c001016e27ea006c00513fa014401e83d3092900262ee8000800b000400986f70dad000e4fd80050002000c48a40058bba000600689f7001e00240d380010092001423a8a0114de2362007c00113ea013c4ff400d93ea0004006804f13fd003600685cb0011003600680050002284c4fd802913fa27d40078475001227fc027804505a6169400a87970042082416e80411046035c500842d00120d3c4fd802913fa13fc1928581029a230c0e6838d094100364fd802913fa0bb40048001005600a44fe82b1001900ae4fd81ad001100a600088cd006e27fc029880314021aec1f680010076200c029803708ea00144fa807d11b2013c014858500560cfa00ac6830029009e2ee8008802b27fc4098027000200b43eb85dd0026000c052804313f200e416c8161002a22540cf898316ba13dc4fb8aa901ee01d41d740279026009c023805513f2000c2ee40559026009c02380150fae010a023c009000a011c5cb89f880a70014537847514ba236200bca291405004600b800b80160042001c003140501464e68a02808b0114501404f82aa280a026c1e71405012e2ea8a028093219450140439512280a01dc355140500d65fd8a0280632f64501402f85d2280a016cae3140500ae37e8a02805314845014027872a280a012c7571405007e3ac8a0280272164501400f91ce280a001c9ff17f627fc01386830052002c00f807b0412004c42c8025059213fc00780030052007c29e89fa800725a45eb89df102a1494212852d0e0203ec01a802f00d20c842fd8597028a23f4317848f0c7607dc14e809702c6000c4fd844b05da0122013c01f0052002c4fb89fb13fe14f45eb8013005601ec17788590132082401382c9004a1f742e0807709fe00b43d3868b0d1211f432b80430cf215bc1b983210bf500b605b84ff001e2f9c14882930cf2187c190859900ea0dbc3178200805700a429e89f705de002c03d820910b20b243aa863b171e02ec29688fd11fe2794021839f00d222ec21e401f8c8e27f2009c9ff0052004c3aa89fd004a0b244fd84f30fb9004e01480250592004c0c48185010e27f44fd84f30fb9004e40f802d0a5a10945eb8859005627dc012802905920d341a98a59105e004c1a68353105e002c16482ab1202119432b8075060209640bb81630895004e4f2841308162f9c009801f053a01d44f6806500761f6c1478303009620a44fd4013905e13fc00582890c5e0564249801302760a4a016c02b13ee00a41ab83590bd627ea015c34f103e295c4ff4029800201ac002401f859201d405f80f88037006c29e89fc8037) (q (ReplayFast.packedGroup 3 0x23e2004c81313fd0016006800913ee003c0028a3d13fd003e00489f70cfa00144fe80bb001e28644ff400f8002003400489f70d0200144fe867d0bba1a143f880bb0d4a21dc01889fe801b003c006802713fa005a007c001001a27fc44289fd003e009400287f10b0a0efc011400d8002006c4fd40098002002c0068a010102002400282c9001e1614025898a801f27f400288850fe100360028003001a012c4fd8001110a02e416482f300660ae40d78343129d003652089fc801327fc4fd8001001200d448a40098002002405c8005059227f4028800f09fe000c4fd81ad05e6004c0198a51007e0f4c10b834d0636) (ReplayFast.packedGroup 2 0x113fe000c004800b1402001c021800500020b2400e87608007000400280030016280416489fb001e0062005c00513f60bb40068001000a002c164808104122ce44fc803513fd003e0008009000e27fa006c0050002000c16480810022002410482b90ae60c744ff8441000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008001000000040000000000000040020008060000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008001000000040000000000000040020008060000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008001000000040000000000000040020008060000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 77, 78, 87, 101, 114, 174, 204, 219, 231, 235, 250] 0x400088008001000000040000000000000040020008060000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
