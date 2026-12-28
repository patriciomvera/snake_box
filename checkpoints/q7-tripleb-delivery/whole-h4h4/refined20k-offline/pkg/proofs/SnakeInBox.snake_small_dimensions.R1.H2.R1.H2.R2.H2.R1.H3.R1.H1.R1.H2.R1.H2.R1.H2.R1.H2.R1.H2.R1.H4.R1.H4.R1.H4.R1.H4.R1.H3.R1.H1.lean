import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x139e6c280)) (leaf 0x1762b45588b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1a233c66891)) (.fork (leaf 0xf21dc39837) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1776e75cc)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x152e9e28e)) (leaf 0x16e2d459893)) (.fork (leaf 0xbe16c2b81f) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1c23646a859)) (.fork (leaf 0x13a2444688b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2782f) (leaf 0x11a804))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x145683286)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1aa34c62895)) (.fork (leaf 0x104a07) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2bd)) (leaf 0x1a631461883)) (.fork (leaf 0x1d61ec35863) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x14c8e8)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd619c31823) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224446889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da374688cd)) (.fork (leaf 0xf61cc31853) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 39 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 46 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 42 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(start h 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13f677282)) (leaf 0x17a2c45688d)) (.fork (leaf 0x1b21642b819) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e434859) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1857032aa)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1da39471865)) (.fork (leaf 0x17627c4e89b) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14a8e4)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0x1021842e821) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021c437851) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844e891) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14585a)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xfa1742d81d) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ae34c63857)) (.fork (leaf 0x14624c41803) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744681d) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x16c6d129c)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xba15426845))) (.fork (.fork (leaf 0x109147) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1d439865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023c4748b1)) (.fork (leaf 0x1622a453889) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 40 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x13be704de)) (leaf 0x1762bc5582b)) (.fork (leaf 0x1b21642b855) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17e6f52a6)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe21a432849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1d639c718c3)) (.fork (leaf 0x1422644a889) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1576a7290)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1be36c698cb)) (.fork (leaf 0x19a2b44888d) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d236464889)) (.fork (leaf 0x10416f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x148689288)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xc21742d855) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21b435865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2844e88d) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1686c929a)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1a432863) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16625c49883) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 39 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 43 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 52 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14267d284)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x108159) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b62744d81b) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14b866)) (leaf 0x17e2dc59837)) (.fork (leaf 0xce19431823) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61d439853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15629c51883) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x14685c)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc217c2d857) (leaf 0x4f01e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1de3b47586b)) (.fork (leaf 0x14227c4d897) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1508f0)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xde1a433827) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x10f195) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d432835) (leaf 0x122814))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22e454889) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 41 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13ae6e4da)) (leaf 0x1762bc558a3)) (.fork (leaf 0xc21642b855) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39837) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21a433865) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d6394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x148860)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1b23544c859)) (.fork (leaf 0x13a2344580d) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a232462889)) (.fork (leaf 0xfe1bc2782f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x146685286)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba35462895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1656c3584)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac31823) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1a22c448889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61ec39853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 39 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 42 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 51 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14167b284)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1b21642a849) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1b635469893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1887092ac)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d61b435863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3a472865)) (.fork (leaf 0x1762744d88b) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x15e6b5294)) (leaf 0x17a2d452895)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13e23c4580f) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b633c658c3)) (.fork (leaf 0xf61d439863) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14e29451883) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x14ce9228a)) (leaf 0x1622bc56891)) (.fork (leaf 0xba1542681d) (leaf 0x5))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15224444809) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1aa33462845)) (.fork (leaf 0xfa1b43282d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x16f6d729e)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de37c6784f)) (.fork (leaf 0xea1cc32835) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722a452889) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 41 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(inc h 54 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13de74282)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xf21642b849) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e234466891)) (.fork (leaf 0x106a0b) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x181efc2a8)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21a432829) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x159eac292)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1021842f85d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d633c668cb)) (.fork (leaf 0x10a16f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14227c4e821) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14968b288)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xfa1742d855) (leaf 0x1f636c5d87b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be3646b8c7)) (.fork (leaf 0x2022043c861) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19a31461845)) (.fork (leaf 0xda1ac3284d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1696cb594)) (leaf 0x1722dc4c839)) (.fork (leaf 0xda1a432825) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be344678c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 40 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 48 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 43 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1438d6)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf61742d81b) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e635c69893)) (.fork (leaf 0x1f61ec3985b) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2b5)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1da39452865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x161ebc576)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619431843) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14224447889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3346584d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1da3945686d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15069928c)) (leaf 0x1622bc48831)) (.fork (leaf 0xc217c2b81f) (leaf 0x6604c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1b235c64859)) (.fork (leaf 0x13623c45883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19e31c61847)) (.fork (leaf 0xde1ac3384f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1518f2)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1bc33863) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x202384688a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1942a835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(start h 2 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 50 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 45 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13a66d4d8)) (leaf 0x1762b45582b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1528f4)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x153ea028e)) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe16c2781f) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744688b) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b232463889)) (.fork (leaf 0xde19c2782f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x145e84286)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f43d85d) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x63e)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17a2744d895) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x164ec2582)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c31823) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16228448889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61ec39863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 39 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 46 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(finish h)⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 51 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1428d4)) (leaf 0x17a2c45682d)) (.fork (leaf 0xc21642a819) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x15687c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1762744d893) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x15deb4294)) (leaf 0x1ea2d459835)) (.fork (leaf 0x1021842c821) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15e27c4788b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c434851) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227448821) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x14c69128a)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21742681d) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1be35c63857)) (.fork (leaf 0x18628c41803) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21b43282d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x14f86e)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be36c6785f)) (.fork (leaf 0x16a2744c895) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de37c678c7)) (.fork (leaf 0xfa1d439835) (leaf 0x121892))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 49 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 44 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1418d2)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xc21642b819) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233464851)) (.fork (leaf 0xee19c2b837) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1548f8)) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1d21c434865) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d639c71863)) (.fork (leaf 0x1b22644a889) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x149862)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1be17c2781f) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1be36c6985b)) (.fork (leaf 0x15a2744680d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x19e334658c3)) (.fork (leaf 0x10716f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1822844f89d) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x148e8a288)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xc21742d81d) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043e879) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21b43582d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2f45089d) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x168eca592)) (leaf 0x1722dc54839)) (.fork (leaf 0xca18c22825) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16626c49883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x120810))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 43 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x142e7e284)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1b61742d853) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b635c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf61bc3584b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da394628a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1616bb296)) (leaf 0x17e2dc53897)) (.fork (leaf 0xd619431843) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1c23746d8d5)) (.fork (leaf 0x11018f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61dc39853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c62ac51883) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14f69728c)) (leaf 0x1822c457891)) (.fork (leaf 0xc217c2d81f) (leaf 0x5b036))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1be2844f88f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1736df2a0)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xee1a433847) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023846f8d9)) (.fork (leaf 0x16e2644b893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d432835) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 41 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 50 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 45 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 55 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13b66f4dc)) (leaf 0x1762bc5588b)) (.fork (leaf 0xf21642b855) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc33837) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1538f6)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219c32829) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1566a5290)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744888d) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d232462889)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1d638c5586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x144858)) (leaf 0x17e2bc5388f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac2582b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2844e895) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x165ec4586)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd219431845) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16625449883) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61cc29833) (leaf 0xc758723e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 39 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 47 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 51 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x141e7c284)) (leaf 0x1da2b44682d)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x15787e)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf61b43582b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x15eeb6294)) (leaf 0x17e2e45b897)) (.fork (leaf 0xe619c32863) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16629451883) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x14d69328a)) (leaf 0x1622bc56831)) (.fork (leaf 0xfa1742a81d) (leaf 0x7))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15226444809) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ce324638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1d239c64869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1706d929e)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2744a815) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xced96242))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722c454889) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 41 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 49 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13e675282)) (leaf 0x1da2b45582d)) (.fork (leaf 0xf21642b819) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1558fa)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21a432849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15aeae292)) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x1021842e859) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2444788b) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19e3346584b)) (.fork (leaf 0x1021c43786d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1c22844e899) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x149e8c288)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xfa1742d84d) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be3646b857)) (.fork (leaf 0x14622c41803) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1b43584d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14e8ec)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ca1b432825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2644a893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21d439865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 40 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 48 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 43 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x144e82286)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1b61742d81b) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e636c69893)) (.fork (leaf 0x102a03) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2b9)) (leaf 0x18e31461883)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b627c4d81b) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1626bd578)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe61ac33863) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224447889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61dc39853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14785e)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x6a054))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1962ac45883) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x176ee65ca)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc39867) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762b4558a3) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 42 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(start h 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 50 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(prev h 56 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13a66d280)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc2b837) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x152874)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce19c23827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15369f28e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x10813d) (leaf 0x1b235464859)) (.fork (leaf 0x19a2444688b) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a232463889)) (.fork (leaf 0x1de1bc3584f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x145683504)) (leaf 0x17e2c45782f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea35469895)) (.fork (leaf 0x10817b) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2bf)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61ac3184b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x164ec2298)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe619c31843) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224446889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3446688d)) (.fork (leaf 0xf61cc31833) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 39 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 46 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 42 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(start h 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 51 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x142854)) (leaf 0x1da2f4588ad)) (.fork (leaf 0xc21642a849) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e434839) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x185703604)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x102169) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea39471865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x15d6b3294)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1021842c851) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d636c668cb)) (.fork (leaf 0x1021c437831) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844e891) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14be9028a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742a84d) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be35c63897)) (.fork (leaf 0x18624c41803) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a32462845)) (.fork (leaf 0xe21b43284d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x16ced229c)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19426845))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0x121812))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722a453889) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 60 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 49 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 44 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x141852)) (leaf 0x1d62bc5588b)) (.fork (leaf 0xc21642b849) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x154878)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe21a432829) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1722644a889) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x157ea8290)) (leaf 0x1762dc59833)) (.fork (leaf 0xfe17c2781f) (leaf 0x12222408809))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1be36c6989b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10616f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x148689510)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xc21742d84d) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043f879) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744681d) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x168eca29a)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca1b432863) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a625c49883) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(prev h 43 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14267d4f8)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x18c7112ae)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61bc35863) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3b472865)) (.fork (leaf 0x17627c4d893) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x160eba296)) (leaf 0x16e2cc53897)) (.fork (leaf 0xe61ac32863) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d636c658c3)) (.fork (leaf 0xf61dc39863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16629c51883) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1468dc)) (leaf 0x1622bc54831)) (.fork (leaf 0xc217c2d84f) (leaf 0x5602c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227c4b88f) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x172ede2a0)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce1bc34867) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1101df)) (.fork (leaf 0x13e2644b893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d432855) (leaf 0x122894))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1f63cc59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 41 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 50 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(inc h 55 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13b66f280)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xb215c2a849) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc33857) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x153876)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xd219c32849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1488e0)) (leaf 0x1762d459833)) (.fork (leaf 0xbe15c2781f) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19a2b44688b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b232462889)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xb6565234))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1d638c6586b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x146685508)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1b616c2581b) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ec3582b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744d81d) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x165ec4298)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1c61cc35863) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba3546689d)) (.fork (leaf 0x12e25449883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec39833) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 39 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 42 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 51 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14167b4f4)) (leaf 0x1da2f45688d)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x188f0a2ac)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xf61b43584b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b62744d88b) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15e6b5568)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd619c32863) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2bc4788b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d633c658c3)) (.fork (leaf 0xf61d439853) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15629451883) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x14ce92522)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ba1742a84d) (leaf 0x85))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19224444809) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1942682d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x16fed829e)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xce595242))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d22a452889) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 41 4 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 49 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 44 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13de744e6)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x1b21642b849) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1a233448851)) (.fork (leaf 0x1021e43b875) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x15587a)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d21e434865) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15a6ad292)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1021842f859) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1b634c6589b)) (.fork (leaf 0x15e2444788b) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e3346588b)) (.fork (leaf 0x10c16f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1822844e899) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14968b514)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xba16c2a81d) (leaf 0x110a1f))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x12622c41803) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17a2744a81d) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14e86c)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ca1a432845) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2644a893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xca58d240))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 40 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 48 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 43 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x144681286)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e636c698c3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2b7)) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea39452865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1626bd296)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619431823) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16224447889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e61dc39863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x150e9a28c)) (leaf 0x1e22c457831)) (.fork (leaf 0xc217c2781f) (leaf 0x6704e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23646b899)) (.fork (leaf 0x19623c45883) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da3ac658ab)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x176ee62a2)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ce19c31827) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ea1d432835) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 42 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(start h 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 50 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 45 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 56 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13ae6e280)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe21a433865) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x16e27c4b817) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1546a128e)) (leaf 0x1762d459893)) (.fork (leaf 0xfe17c2d81f) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2744688b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d232463889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x145e84506)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1021f43d83d) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a632c61883)) (.fork (leaf 0xf61ac2582b) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2744d895) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1656c3298)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0xda19416825))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a228448889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x19a3144684d)) (.fork (leaf 0xf61cc29833) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 39 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 42 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 51 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x140e7a284)) (leaf 0x1da2c45688d)) (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1568fc)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b62744d893) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x15deb4566)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x10218428821) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19e27c4788b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d63346588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844e821) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14c691520)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13224444809) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1b43284d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14f8ee)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be33c6384f)) (.fork (leaf 0xea1cc32855) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622a452889) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 41 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 44 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13d673282)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1b21842c857) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c234466891)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1816fb2a8)) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21a432849) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1498e2)) (leaf 0x1e62dc59893)) (.fork (leaf 0x10aa13) (leaf 0x15222414809))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2744680d) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b633c668cb)) (.fork (leaf 0x108a0f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x148e8a512)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xba16c2a84d) (leaf 0x1f63ac5d87b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043c871) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b435865) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e81d) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1696cb29a)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ca19431845) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a62cc49883) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x120890))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 40 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 43 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x142e7e4fa)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b61742d84b) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e635c698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2b3)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf61bc3582b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da39462865)) (.fork (leaf 0x17627c4d88b) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x161ebc296)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619431823) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1c23746d89d)) (.fork (leaf 0x12223c46889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d636c6584b)) (.fork (leaf 0xf61dc39833) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da394668ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14fe9828c)) (leaf 0x1e22c457891)) (.fork (leaf 0xc217c2b84f) (leaf 0x5d03a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1c23646b899)) (.fork (leaf 0x19623445883) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x173ee02a0)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ce1a433827) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae2644b893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d42a835) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1e638c59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 41 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(start h 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 50 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 45 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 55 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13be70280)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xb215c2a819) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc2b837) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17def42a6)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d21a433865) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1b22644b889) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x156ea6290)) (leaf 0x1762dc59893)) (.fork (leaf 0xfe17c2b81f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2744888d) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d234464889)) (.fork (leaf 0x10116f) (leaf 0x11b806))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1448d8)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19a324628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2844e895) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14d86a)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd219431825) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a625449883) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 39 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x141e7c4f6)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x104159) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e635469893)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1578fe)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1762744d81b) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15eeb656a)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xce19431843) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15e27c4780f) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61d439863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c629451883) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x14d693524)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742681d) (leaf 0x87))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19226444809) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b42682d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1d239c54869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x150870)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee1bc34867) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d432855) (leaf 0xcf597242))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22c454889) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 41 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 49 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(prev h 44 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13ee76282)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1b21e42c857) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43b839) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x184f022aa)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a432829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1d2394718c5)) (.fork (leaf 0x13e2744d88b) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15b6af292)) (leaf 0x10f1b3)) (.fork (leaf 0x1021842e851) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e27c4888f) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021c437869) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744c821) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x149e8c516)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xba16c2681d) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b235c4b857)) (.fork (leaf 0x18622c41803) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744681d) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16bed029c)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1ca19422825) (leaf 0x20230440841))) (.fork (.fork (leaf 0x107147) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2744a893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d439835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023c4768d1)) (.fork (leaf 0x15229c52889) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 40 6 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 48 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 43 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x144e82502)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1b235469895)) (.fork (leaf 0x10317b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2bb)) (leaf 0x19631461883)) (.fork (leaf 0xf61ac3182b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x14c868)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c31843) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14224446889) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61dc39833) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1478de)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xfe17c2d857) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1c23646a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ce33c63847)) (.fork (leaf 0xfe1bc3582f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1776e72a2)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1bc33847) (leaf 0x20238440861))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4b893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc39857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 42 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(start h 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26544aa89cc85db2b0c396876685d731cc3498baf10610ba617f82f903cd0b9e27184eb010a142c0fa42c186160b02172c7d710ad0b8e207840b03e90b864f88d5513e90b7e58b8b1903d10b7650089fb03ed0b6e25685da85ab2b4c56e8c88859b0ea41d581e685830c0c0f342af825604b40fa42ab943e288c0f442a9874a0e8c0f342a787360e640f342a586c20d9c0fa42a3a26a451211fc23f1f2d0a7e11f8f94853b08fc7c9429b847e3e4214cc23f1f1d087610e8eac852f08747554295843a3aa2149c21d1d4d0a4610e8ea48443088474f428f84423a72146c2211d350a2e1108e98850f088474b4225844a3a02142c2251cfd0a0e1128e7c8503089473d427f844a39e213ec00b1ce109ce11e8e1a84e308f470c4261847a385a12fc23d1c29097608a8df8846f08dc6f4425b846e379a11cc2391bb5090611c8dd88447372c12082231b7909661208db8814b31a405242579552357c556425592fa2d2a129c8611a3a217a128c73b189e23f2127c3a103cd093663d857904970b641a9424992c22d744c94121824231c2123cfa91f5609164bf82db18f508fe7c580011f19025604a808c847731e41998051067508d66f88df301471bb40518c7c84531c1c63a42259cea081473b42219d261f7474a421f9d063324742421d9d42082475142178e5e31da088ce611cbe330471a410f9c92043c725400b8016396c7248e4b022e002c113823d1cb604447058e1b1c5a002c11e81151cb6044472e8e411c8638d47148e19048a382208bce1f197e3882088ce4b1c92380465a8e028017091c088823d1c3a089c707823b1bfe08dc6f78117043a087c1108225042e002c8a191411afd002e0058d8c842f085c6cd422584523692110c2251b65087e1108dc2843b08746e94117846a3782088c23d044e045411b82391c6238cc70f8e211c36382c7068e011c0637ec6f48ddb0222088c10f8dbb1b7a36dc6d581171b5104466e58dc51b8e044411f4247847a089c08a8e451c8e38d41218e2d1c363834122cdf91be232b46f942439c6a387c65d8e20848309046d381fd1b51090610f8daa847f1de4638423d9c22081c7094227822a08ec6fe4115847a08fc1138223043e37346e78dc71b7636f46db8dab022a36a211fc2391bb908f611b8dea847708ec11c82351bbd08ee11b8dec847337540018dd6846f378c1018de4846b08741138dd0843b088410e8dc0844308941108db0844b08a41128da2845308a411a9141227e35f211ac00b1b1508a610b8d98844f08741118dbe843b088410e8dae844308941108da0844b0894113913f227a35ea113c00b1b11089610b8d968447087410f8dac843b088410e8d9e84430884111913d227635e2111c00b1b0d088610b8d94843f08746ce821f044244e489b8d748443002c6c1421f842e364210ec21d043e44ec89c8d76843f002c6c2421d9b26085e6368d8e801731a46c040098012344400542158012343c005421380123434005420f8012342c005420b801233fc00540078012337c0054005800a32640034209800a325c0034207800a32540034003800a324c00340018002324400142058002323c00142038002323400141fd8002322c00141f798de31ac64241f598da31a464141e998d631bc64041e798d231b463f41e3986a002a0f0cc330015076e57c800a83ab263c00341d3931a001a0e8c989000d07364c380068393260c00341c79302001a0dbc94b000506d64a48002835f251c00141ad928a000a0d5c943000506a64a08002834f24e400541958fe2001a0c9c7ef000d06463f48006831f1f9c003418d8fca001a0c5c7e3000d06263f08006830f1f7c00341858f6a000a0c1c7b1000506063d7800282ff1eb4001417d8f56000a0bdc7a9000505e638b800682ef1c4c00341738e22001a0b8c70d000d05b6385800682d31c2400341538da6000a0a7c6cf00050536366800282971b2c00141498d92001a0a3c6c7000d0516362800682871b0c00341378d76001a09ac6b9000d04ce33e8002825319ec001411b8cf2000a08bc6750005045633980028227001c3388004821b001c3378004820f001c3368004820b001c33580048207001c33480048203001c333800481ff000c332800081fb000c331800081f3000c330800081ef000c32f800081e7000c32e800081af000c32d800081ab191400440d38c420022068c61d0011033e30d8008819b169400440cb894e0022064c4990011031e17a8004818b0bcc00240c385de0012060c2ed000902f6175800481770ba400240b785ce001205ac2e3000902c61538000815f0a9400040ad85460002054c1930009022e0c880048113063c0024085831a0012041c18b000902060c4800480ff060c002407d81aa001203dc0d1000901e6067800480ef0334002407581960012039c0c9000901c6063800480df0314002406d81860012035c08b00010166044800080ab0214002405381020012028c07f0009011603e8004806301ec002402f80f20012016c077000900ae0398004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x107e4198c72882f31ec245806306a510463c981f6847731e419d823b09d6138c062808503e9101e488827918e50ff6639819b18e605740f581c087ef26ac4d881e887e3156c25a84e287df142c28681f487d7132426381e687cf15542af8c8687cb31ec1ac835d194a094463843e3942a286c0fb43dd98fa259c55c8a27180a0ed21eccc710f0e05b43c143d5854a0cd21daca4d18f90e4e5418a8903ed0e3e5578d3315610d6e58a8b9086af08bc6548232869f15b45d88c78869714340af84e886932b545708c8880d301a43588c7a86131b843b3407f80fe07d20e3ca3d061106a61da890d18ed0606447888d02d3267c0f4414d9476267c554403598ee243401a41198e4e28f4554403b91a6233c644403998ee24a444888f6806f2434479403598ee1fdc390892b06b500a62fc83c6804b00dc639803918f200d401880510076000c0148025004e07f408c8169024a2ebc1f3814d18e606a43fd818e829b31ec17a835717ae05340c787f718ed053663c8ac318e60f9c1a58349175e0cac1a781f7030205343ed8c74829b053463c81c7129e06d44e6414d83d2053438e834286931e44391876886832c4c58881e8835331e456181a883cb0b744e741e186ae31ea0eacee91dfd06be5718ab282f71f641a041799a361e32092c12518e105a601b8c73007231e401a80510076000c014802503fa2ebc1f381690ff6063a0b4cc7918e62ebc1f3832b158631d41a4825106960d3c0d78c7b091611f467383590e461da40b481790f2a1e5c0fb81d50dfe07940f487f502f606042c2858710ad075663c8c73175e0cac128847d0e4605e40a6848b18ea075446088b703c21fec1b58833187e31141c7434998f231cc5d783e7158631c42458c7b132e273c16e834902e61da43968c76869331e4639831f18ed0d0e63b87f711f505e60bc8c7883031f5c0c08bc9038d05360a6817f03d105e60bc899f155d06be63c8ac3035331e44cb8723139e1da43c882dc82f331e40d481af139905de0bc81770ec90d0661282df04532d3c6aa8b528307060c1a1420f8f861ee20f2c7730ef21da20b4c16902e61e220edd0ef041e43c20e9d04d0822413a0c8d0bf21822db45b781f6823300dc639803918f22ebc014811900a200941a082f105ea091463d8357045202fc1a4803718e600d401c80310076000c01381fd07d20f741f38bd718ea0f8c63c8ac307b2079463b832b18ea1f6c6398c790fee1cb41c9818f10661da44358173032207dc0e983d5169a27344e58c2b183e267c0ed83e487b30cac63a83e30fb631e45618c73024231dc39187f707b2063c41981730f2a1e5c0c881f710d6074c1ea8b4d139a30ac60f899f07c90f9e4868c7687cb32240f48c43029a23f21a0c229006e00d401d8c73007231e45d7834118ed0f8e499893702410ebe1c685d2868331e45618c73121a1fdc0c783ae845300d401c8c79006e31cc01d8340832331d40bf81811182071c0c840bf817e08a463843d3a04240d2105d0890416422a1d3d10f074d0ef62f485d28777230463a43b9896617421d8cc7b0b020d5a08cc03718e60ec4128834702310ed631b8c770e421fdc18b41c7838e074c5a8437d86fa44621d3c37d222d0dd61d38c7c86532d6c5ac8c8884a32bbc2468c7a823300dc639803918f22ebc1d88119125631da08cc03718e609443fd83b1045204641dd83bd007231e401d81fd07720f4c63d832b10660dd423e872313462abc5cb814f06510ea64d189cc84a30eec1d88119045200dc639803b069e0f4c12887fb031d09461288c76869f24ac63b4251807600dc01a83b1045204641dd81d507a607f40018039069e0094014805104a20ef463987f707b220cc0b9837503ee071c0e983f107de0f941da8b5109960d462ec8cd90b9d0ca60db832884a308a408c83bd18e60d3c63d847d04a231da0eac35107a60ea20e9cc7903a607544e543a998e620f4424883284a324343fb892b0752094451d837087b324343908768838f31e40e381c913950d3e1a78c76877b1d1c3a783bd1a321e2a1e6cc73121a0f321eac96312be31f42f383c887a71d143a68788879b200c0c7cc731066063c41843bd8e8e1d3c3c443bb876200dc639803918f200d401d834a87732bbc3568350876b31ec2bc835887671c7436c434b95860d2c63b43b1996631c21d7c72d132e1da44e7817305b90eb62f685d486db30bc1b643a98e5a313c55643a7879633941e64399979a2e521c9c7f71246219c42f438f90d632221c2d0bf0a1e43021c1cc79139a35644e5437da226084c88a437b8fb62d2a1a8c35118e10dae561872315d20daa1bacc71108a21041a8434f98e21ab41a74371913622640f4436d8fb622da1b5c9a315550d6e47a8d4f11f50d463c18d290f090d3e638892b0e421e0a1a6c897112a07a21a5c90d0e421d9a1a4c03718e600e463c8035014600ec18f8c76868f1fec63b890d12561c8462b88f4868b1fec5ce434382f620c21a0cc77121a0bb219fcae3155506460bc819103ed0cc642b8d3d10b10cbe4fe89ff19110bbe1778c78865731cc4188d3d105d0ca60c081e8864f139c67284e8864331ec4f78d5913d90c7e48682ec862f24ac47a430d98ea224461288b6861328ec0f442f598f60bc4674835685e731544d18b9485e30d6c63d42eb98e6243440182ea85df)) (q (ReplayFast.packedGroup 6 0x9fa246c48d1d651246726848f9c4638da11acdb704690a8e6da823484e70a8c139848f225509ce139913285470a8c248848f22511246139913083b7076c876849721c5076e0ed90f68907120c875849721c1120e0ed90f4853f0a7c24c9086853f082c849429d853a1264842429d8416424214dc29b0932420214dc20b21190a5614a829b048e3ed214dc49d1f850a5624d8fd085270a4c14a82471f650a5624e8fc08527126c7e7428d851a0a4c1238fb0852712747df428d89363f32145c28b051a091c7d7428d893a3ef2145c49b1f9508fe11f828b09a63dea145c49f1f110a0614f828109a63de2140c49f1f0d097e14e825f09a63dda12fc49f1f09096e14d825b09a63dd212dc49f1f05096612c829501be3a2c1464259891a3ada120c24105260a2c1408e888483123475a423584be120c11a825b04820964250425184a21244638444192e211022d6c001135225dc4a645a984061b7436c446390ca118a046c203012602322d3cc771256130a233c00108cd1196639886908c9169663b8c4f098512be63980470865083e102820e855b000415a84af05590c2639283088767080c1d94249800a09222d1c40119d6100a2d0c40519660ffa2cfc7691a3e1dba2cecaa91a622ac20dfc0bd018a139a0decc73037a33140df459b8bae33f42e94183830631ca2ccc8bf18e9165e45e8c748b2b22e463a43c7878e31f22c9c001129916461098c3a8b1f27b463d4215842a19222c6c8f718ed162e4798c768b0f294c63e4583949e31f22bec001055915ee4ea8c788ae7274c63c42e185c231ea2b8c9f118f505461028150878b0f1463e43c9879231f21e5c3cb18f90f3e1e78c7c8adb080c0464333866631e22b3c1fd00650bde00282f68387070c6394565837a31ca043c003010d06e60dc8c728ac706fc63941c1838231ca150c2050f71001e00382a086ab0d5463d4339867231e219ac33518f115764178c728aab20dc6394553939631e22a8c83118e515364e68c788a87085462f454193a231e21aec35d18f514fe1a98c7a80130024633453591f231da08fc11f18e1047608e8c708a631e24638452d84061b62294c78d18e113ee3c18c7085071e2c638426191f631da11cc78718e1045e47a8c76809b23c463b404b809a012c63c869918e5037e14180df1cd2044472f8e611cd61e647258e4f1c7208e470f82171c41037e27d82611c96392408b82611c9213ec06f82391c76388c12f8483046a096c12084a104b236d464f8db6822f38d471c81170471037e70f80df1c41148e63b88f31a8623da0ddc1bb18e5148655e872d04ad146e188831903cd145607380e503cd144e5538d5b1559029605180a48a233b8c4368ee4896f12dc0f34123824631c2281c1fd13361aac33f4501979213fe5cc8d5d172112862508dc884c309847294495892a442227ec495220d13ee1308e54846b08d46fa44838906381227ccc79008e015419a44f7939e31e227ad0e51796439a279c161015208ca278cffd06d23ffa23dc203072e11ea26ecf35119a3cda26dd04d14ea413a26ccc79066602f419a44d7936e0c4c55444d590f208040fb800503e9134e7b8825d1edd13467fe8a031ffd133e05f84cd916e31d219bc33718f1132e49588f089871cec47844c18b062f5463d433b98f20cec64e833689630afc1e3444585ba11140fb44a9979a0fdc5c844a7857e17e427144a594e229b464444a38576142c2734359857e179c271427d8b02066c2a742718ffe201c0f4425d925e31da121c7db10ad08f61ac8c7a844f205c40c81e8844b12cc2ac84e2844307f433f421f9026202c0f4421d945228940f4412798e204846598126822b10342048c86821f3ff41bc8ffe82172aac6b28aa68017087c251821d044208dc748822504e209740058115044e08f47388e5f1ce6387c121810b1c4239843a18df2821737e4706810f1c42387c7308e5f1c02380c085877118e1043e70d8e091c3238bc720810f1cad097612e8e2904fa044471e427184fa04441388e411cb2002c73944a3891a3aea10fcecf1d9a128c75e821f1d7d128e11b8e8d051e0a5c142c48d1d7108de14284a304c2396411b82711c85128e73782611ca639247258e6d1cc2330c72f4261846e38fc71e82430473088c712423784460974715422384c2128c25282370472128411144a5846a37da251c4831c0d12862508c711b8e1abc6e244a19b8a01a46e3449f9efa001c7bf449d9f6e00147dc449b9f8a26dc7e34499893231c483f849120f9126683e825120fd125e86d834f21b9125688285eb2205123e8928215224d09ce8968009225d09c612e8e2f04e6120c1138e0a84bb09c4247823504b9123e2418e08891b3abc63b881b1d61122604e8abd18f9121e63a87db124e22fa241ce01017e380a23fce5f1cc21e943cf81f6861b31d43ed8927061911ee04b808c88f331e43498ac3070511de0fb8473840e07d2237c4b5056e13b2236cc79158631e4349899f1399119e168831105591196346883888c71f4442e444592be2752220cb6d16a910de4cc8ba7172d062642d8189029207da1c3ca4b18f9062642b818910b50dfe1c3837f03e910d649987d510ad10ce10081b8849f0e74127443180da01c4117442b80fa01e4117405d98f60a940fa805d05e902de1fd80b7080110a65838b0903d1) (q (ReplayFast.packedGroup 6 0x3af2363d095162a425a151ce8302ca3a1211ac6c7046a1a5415146c798e61b1c11a869705451b1e63c82a3009e08d2362c6c50d8e31f238bd07308d641c238ad12304e508de11b80de8e2715e42a7471198e600f42ad870f82c606ea323c1eb0c8d11c6238844e8e1b07a410f87390d4a0882167c2cf081616820e6c1cd16a51c2e030806518e22b8c63d470988b6113a383c2d908fa1012382c7350e7207a20a1cc791572050a380c0630df51bf66258b0517f51bee01e8566826b14c409a84fa8def1e543cb8c888de731c43c886f90a61015e01280570acd1a26639856b18e6058c31d84e300821a220cacc75161e30945e387d3032a2d4a36bcba70dad1bc663c85730af61a5c1a781ba87671bfc1d946ef92fa2d5a0e8c4f703a21532235c6ef15a211ac63c46ef959e31f2376c0410acd07360e68b4a8dd3022c0fa46bf8d7e15ea1b7c36f03e906560ca85988dcb431c8648385216242d2371c9510b251b7e04f86d284833cd446a8f36844740b482090548223088c08882408dbb401c7ee8ff28db73b8c0f98ee48db34134210904e83271f445a9819310bd1b5e5d7834f0d9e31ca360c2430fb61b0236acf0b1e251b4e0b1822c8da33cd446c8f36872741341c9904e8d9f058c274418b8b2e062c26646cd92aa164a0a1c2c302851b2e18a830f03cd1b2677188731dc91b1e7cc82c51f351b167cc82c31f351ac628486b08d871f6c5e482430d8304dc42f46bf9a2e15ca35ec6ad18e11aee15081e88d73411482c408f811e15b235bc0650c911ad65e482428d6742a485b90c68d63141c64346a9975e1fec5e48b948d4313dc6a885408d3f1a2c0f441498d2213dc0a4841e831b06540c68598828715340a1857a8d3b17b42e846998ab609f233cc90d0cf11a2615a81e68d07038407181e68cff2adc56383288cfb31e42b08049066519ee0f48665044119e63fb88fc8cef31cc2b28cc7038519d663e82bd08160f3a339c811009919c60268d3f0b1919be108820d0c4119b65e982428cd731cc2b081630cd606840dd466b98e615840b182b50ae206ea334c6870441199e203858c8ccb203440481e88ae3067c0f341c989020374227414787b208e40a386508313163c2b881c90311198e40087fd03d1198634582208cbf055c0ba81508cbb055c0cb81508cb7203c5e68b9086730cd46718338841f1ff4107465998fa259c30e465796022c0c0f44655900623f2222c44518f1194e4aa85ac896b2c0425a465196ba2d7c0fb464f98e607bc02381bc896f200c5d48b9c896b256c2d64375896a12da04dcc7d0c7e18cc04d83748c9b058c2b582bf094e3404270464b856615f2324c03d01c606642b3464782be0702322c5ed04221752321cc7d0bda025c1e346418bd208342e8463f83d607bc171463d833a013231dcc730ad6058c31bc1b9199e06ea319c1eb03de07d2313c27900711896639804703de158a311cc7304ea055c0dd403f807e06942b3462186360c740f341b5836a2afc2358c7c836b2b1463c41ab835606d45a541b7836e06b45a542c3858625a463c461fa0b2416c0e99041204640b230ecc7d15720ed230dcc77101a1d04026461984da08aa1b4c36918f1170685190b28537426483a829a8b7f414483142998532410a2ded029207916ee8019018848f091c7f7449f9fb23fba24dc49f093516e679d8f4e8b6b3cec7aa448f891e3c922d8cf0f1e4916be7878f2a891b123477f427f84fe3b6a26acec31db5134e13f8ed489433b0c76a449d892e17048294497853216fc81f4299853216f48154299851616ec80d428b84b6134c802425b848e12747f84247848e096c14582991f41091e1238fda84b7125c12d85b91ecd125e24a85b51ea1125624885b11e79124624785af1e4d123e24784a11e21123e24684971e011236148848d1dd50a4613f82911dad02561018013054e025213fc28704fe3b12019c00f001a07f403182e9006510be43981f909a905ee07c80f302f50a3e320842e814f18f4053422384460a3a120c2231c9e09042488e66850f088c143848f1ca1076e0ed84948b97076c2e545c98b92172a30bd0bb2199185685e90ca8c2742ec8654611a13e42b2307d06d053d1836825905e8c13412482f4605a0964172301d04920b9180681090368bfb3fe480745f39ff6403a2f8cffb202117be14a8fe4847f3d6c11f45eb9eba08fa2f0cf331e91176e7838f1a8017002c77b429780163bd2147ce4f050d088e14782231c4d0a3e7118e3a84e744741394285a23a448206fc0df1dbd096606f8edc8017037c0058ee0846f096476340df8bb60a1414b828f01be08dc74745db84b23b2a2e6c2591d9109ce88f827286fb44441be4495a20212522e5d0ff092913f687d84fc83b743640ed45c9a1ae076a241d0d5090512668698482853f41ec14f429da0f20a72105d07704161264841420b8416423a2e0d03b0b7f409c2ded0170b774004269cfed093b091c7eb42959f4e0a52149cfa505250a367d1828c89373e7c14542478532126c24e8f9d048e3eb224ec49d1f75126e24d8fc8847f3db411f42819ed60a0212fcf6904bd127e7b2825a853316e414c849f1ec6134c7b9449f893e3e022dccf4d0b6b3ce42d8cf230b5f3c34250cefd092f3b9c246ced3052309fc76042879cca090213fc491091a0a441438e871cc6) (ReplayFast.packedGroup 6 0x197a329ca250ca500fe185803e812b003404a4465934e119236dc0610db512fe18184bf0eed1f7e34587de8f2f147c3cb46a18d4231e2338c67118ed0ce619c8c78896b289425a44d58b9a135243fcabd0e462ab243dc9b5136607a243bcbaf03a121d6627878a90e30fac2e8486f8f8631ca436c68f0ae521ae1f5857c90d308ac433c16318e521763968679924e224433c485b92ce31e242ad0690539214e58a8b0f0ba1214663c8baf0d261532427c1d103ed119635284648d1b1a94346484d839a07da425c0630249212625c84bb03cd207e242844e824731c40918ca3024917be2f7861080f701ec40f816318e5211e63b8927136a203c3f746fb934631e236dc0db03321bea246c291091a075436d8ed0908b2af45564843935226bc2d5484195fa2f1c25b483fa0aa20f63ab9065041520de48688388fdf16ac02644d785fa1fbc26b481f900a31dc401890d103d206e3b58d130ed9171e401890d11fa16ae447888d03d104e67308e5f02721d1c638407b80f631da099c82f15522af440d407b8b8e16ac41b8133100a31cc63a874f1006101a03ac07500f520ee41782571572206a203cc77080e20e608b8d4d0b1520b64168822906f1cb463b4835935a1fb22c9c42912b6164a419cc7b09a231e22dfcffd19ea3ffa1bbc37306ee321a14dc5bf053514d663b87f7124e14d2099c1330e5a31da417ca2b105d20c6085882f871a31f2411cc77136626d441181e9111a162a099c5c70b5620140998a2b103504ce0998077046609e463b880f103d04ce2e385ab19fa20141c6822d18ea09e463b8c7d157a2aa40998c75045a31dc13c888f0a4504ce2918d4d111a045c09989b303d120b663b888f0a45208e4d98226903f31dc08b858b1a9a31d240dc38d18f905a64d2816880f701ec11745d78ba233ec2eb48138e821cfc1a0480798ee2484481858c900b316463b47ff98e22b8c27d47fd902e2c4c5c847f995c62af455947f598e6070c65081c08fe731dc0268d2b0a6909565e382548fe32f2410f8b908f130e3463e8a2b0a411d3e116807704651ace24c874f0d651cc639887888fdf2ae463c41c5808607bc0e247ed956234b455347d18fa22f4c42c8d4310b90db61b68c748fd728c451a81e88fd326cc5188aa88fcf28d4381852c8fcb3d1478f8f288fc731ec11e8ce703c11ce651387388d0b1aac3fc868504411f8612086d103ed1f7e3fc85028f9f2b0c34987688f972af455447c798f20cdc6708334896306d45618abd18f212c463e41ff83f607fc64347c5817215b23e0c0d901b6079a3cbc51d03ea2db43cb44f989b213e40fa47bd8e9e42a23ddcc73033e1e823dcc2b903e91ede67083ca8f6b1d0439f81e88f5731f415e87aa8f67027c051861c8f5f31dc39687ae8f6309142d047af98ee316463b87af112231d23d7cc7718ea249c407804c8f5b100467383fe80ff0704022807e8f5731f41e78cab07911ea603383b08dd7241c37587668f4331cc2b087a08f071e0c63b47a7912230945fd47a38006106c0fa47a1809206ea1eacc7905fa0f523cec15b04591e5e00181f68f2b25ec2c9478f82ae1e3613a822c8f171cb43c4cac315511e1e0ad84e2822b07ec0ff81148f0b2ebc5ce402b8056049a18bc7f7062d0c7e349831e8f07249c30d478198e6101c0ab8044885731f4215809d079501be090806f02391dfe638812b0166048a2b2cee31dca07e410081f488231e442084081837602042b2428398e208e469182828ef7265c3bccac3155504c61168083046104be0978131190d1dde1c582d70c951dce06381f48773179c1dc450b8a161dc615d84e08ec701ec03a822a8ec317a411246458ec2132432283ea8ec317b42eb85d9041a0a9a322c2a70c890f1663e809f078a17e467b83c68e2f17b41e343178e760c5a363c20903ed183e63b872d189e148a2f7c7170c1d0a6e36387170535082e38b820a8b9b0a8c2e6449b8d8a126a146c6c505190a4e36282928bb71b142f7427f846a0a8c13f40df8546037a12dc2a30d8a08d412d4247846a0a8c3628246891f0a8c11a848e89230a8c11a8490892f08d436282a3092d0a2e11a82a30d8a0a2c80c44d3846a0a8c2694495846a0a8c24a8f4e891b0a8c11a848c85230a8c11a8290850f0a8c11a828682230a8c11a81108b93002c2ed429985461b1411a829889eb13d42e441db89ea076a2e5c4f50b95120e27a8482893313d424c46118d8e184214ec71705390a7e38b906f053d1d5e363909a8e9f1b1c84e42c58e4a1ca40f442c385860b1463e4045837601140e044cb899631da346c71f10260882232c71f102619a20d5cc7308ca1a34434874e8253223444789270fb606ac0f486650252090a366c9770d99105620a8755818207d23a7cd35083d1d36639804904ea18ea3a5cc7b0d5a2f4c2c7441d9e6a09b479b4415882a107464343c598fa027c2fc83c48e9331d461287db0b311d1e73087991cbd088e63e902503a6088a3a2cc77112231dc01c89291a7e23c23a1c23505460a4428881d48e7b0d8c1b28c86876b2b6c55940a1813e02841da473995722aa236fc5f90dbd1cbe2788ff30e3b3f4c7ee471ba00e40242788fd3093d1c561be84fd074e1c5214bc227172109664ca899b03d108de5d38b9a80170a8c14b82591da21c6411b800a84b3096400547198db6)))) (q (q (ReplayFast.packedGroup 6 0xf4a13fc91704fd091e48b893d048d123e48b893d091d124648b893d0921125e460893d122e220424b44d3922e134a24ac917127a1252148c9170521044648b811083ab24f40ea45c9927a1722005c93d00163c1c78e4299918224f448b888105310df649f837c874f24fc1d347a7918240723b0c93d1e091c4e49e8f028b27230480f452786a6058c2938c4d0a662c3c2f484e3180a1e9c63a41ed84de07b40e0453b844e2e721dac9ad076914c60b185e909d90d4e1a98a2b0a66149c29d85391792220c0b185e911fa0d44320821118ea13b457e860b186234245a98b550fb209142be81e703fa08720bcc1790a6114f61a087d916950d4e29985270a72164c63a83530a7a31ea2eec5dd0bfe176229ec761073e058c2f488fd06a213b457e860b186234243ed822886a7254429e85390a6614ec293871304fa203c5e48927048601a41cf847d11fa2bf41a9495192a61cb441145938a66149c29d853d0a722f242c98c7b04fa1c4c4078b1112a2254c1cf847d18ea249c121806906a71f6c0b185e911fa0d442768c3116c20d4a4a9cabd18a61cb4554415982b205424a8c0fd01fe21ea4a7cc2f114100ce02080e70065253602088ec91fb058c2f484e28ec3314c290459396221b3463c89ab01ee25dc2c98760876b2af4629872d076919f6629872d11f90a2e63c845f0cf9096e49e88c1122e096c2dd85bf05151c5649f85cb0e29252e639815d0fea0224119475f8ebe15324a4cae3135a2aaa2dac5b504bd251e2b581ba928b031c4a1c0a903e90f6637f893483130f640c4494182c623a22dfcfe90b7e3faa49fcc75221630c488647a98f5231ea3b7c76b1a2a1dba136c26d04d207d249ecef91df6224e63b889318e9242e31a839507711d1e3a388828b9f242c2e7405380a607d224ed055093924ee03486ab0fc524e628a8c708f8f011c1b387c687ab011c1ea49378f7a42da49ac9a9135e07a2498cc530a03203c280492f857e08922b8c1a10ae116e62dc849a804b00943e34695857e24ba027c695009e31ca497c5e709d51a1639589af0d090f46171838d07a1249648b851118e6159409c848c924717a4119491f896617a436748f988d223e248ec6331237057c2b1491998f6122c0338918920b1cb4482491998f6160417e853e850f0a1c48bce1f042e38822cec21d0b3924563ab8ff48d67215435946cf8ab61b3a488c92d17a20022487c9a1134e07a2485cd030ba9242625988828e8f224c63b4583854a099439e438798fa0e1c6b28582850f0a1c08887471c952416486811692032e646b18b96885731f41c685ed013a10ac2078ce1079123fe40b82a091f706840cf82cc91f331f415f83c4913b1db43b5881b009e09e40dd445388a62272363c41b15061b1a47bcc73008600b40dc48f5809601242b948f38d5620f6395866886ff3ff41bf8ffe8d8b097c79f8f52893b20f485242a3844620f211ac7db16ad01e61e38079079d082e440820b05461b1411a849d20cd097e440825e8937220424d428191020a022f5c8810bd508fe440823e84b7220412d42479102091a145c88105151fe639187f88d8f1b1c0fa42c9859215f2478cb0f178e2e6a476c0e700c2159a0c4cc7b15c606222f1c5e304290e461c88a2b18f906064d2818080e7101403983fa91d72b2c34987668fcb08441d280b901191b560b0850d09d103467a187e509ba1b52067c0d1019e13a2348cc7905ba111434886a091d317e411648e7869e2c8458a84e291c731d449385ab03d21f541dd48df9ffa283c7ff45e58bca085246ecb4b1ada2d32430cab9132e0e3a3cbd0bf21822dbc3cb410f9ffa3ffc087836e8983218442f8069098214fa46cc1b5157219f2469c233045e09e4051876691a30214275488b8d4a222a467cc4f0f4d23367fe83e31ffd232e63d858500ce14fa464c4f303e9231e3ec82a08e73312c4d18738918b31dc62687f291033d8413c8f5e81bf220406f88c31db1037e06f8ef091873b8c7728cd51da1230680a9013072228ac63e4797a17e1e5c86048bf8e5219a23b0c1630ec105160a281f6917b0af427048bb901e1fca45ccc73009609d40e148b7898215e45a948b5889e118422a8c86916331dc493881100991cde4d18afd17922e9c5ce470183421c02399c7330e6e07a2457cc7b00ce121429f48ad83e207b4643452d8dc214b2455cb9b1a822e423e5c21d0f9522a61c6882f0f9631f2453cc310c162d2a452cc7302ba07e40e048a3843e215a44dc6ad1115195662689290e421952432c72111f91f2682a905709b640e42de455598e621943e485548d5f22cc44d40698d5e01a463848a18fb62f245a54885844219a4442489b98e21f4c457889a913f027c116489d88ba321a44dc4110a512256051876c911724cc121484f82e6213a3c8c6e70f221db2443cf3504d23cda442c04f18f10d165d48bc90689220e2f485d68bc317847968f1e8c232ae45138ab282e71da40b98766853f201408b428d853e184212fc25f0519220606f8ef2852b082c828906685270a4c36282951fcd211e1498fe28eaf0a4c7f0420b84161d5a14ed06b053909e613c891f18e50d4e1148c7b16a62d3c5eb824506a5208e6b188468b2703f42c947f19ac6208a3c4c0f701ae26d43f84777873e1e22323c64718e51c0606d87008d9b2654366465f832e) (q (ReplayFast.packedGroup 6 0x4f61fd85b1027928ce33281e90d56249c121428b98f20c14145488986a2273463a87db11b91a9e2fd8c050ba1183e63b8889120e183a1eccc7107b21ffa1d6c38d075904f62dc8241083a1a9c7308e5f08fe04f400289588197032c6434a218222128250dd00b0ec128661ca83ac90c32bfc467472795b6218238fcf0b1e3e12522c1c58304c61cf2296c7250a591a9e75f8c730b721254368842f885e3b8a083c10718e1195648686548c03035c39345eb93361c7c35342938bd60a4a11fc23f0525176e2f585da86fb08fc2ed428586fa0a122c9c5930c0127b62c990328ec3164c81840df81be1d82140cf5905011c4e7778712939b30c463a44c184a6130221bc43718f1272e4e58c76934b273463b470d90f61c324b6c8930b15259640c89648d8f1b1c63b44c3898631da479cbc712d91f1e3e38c7883db07b46394823934a23ca2b7c9b3104511762b7845c907b27b463b47e5934a20f227ec0d90fc9083e4468b030fb2083a111c4fd0445251603e89448a33111427345178a2e146415749fb868227ea4b2c6ab124e1ad2487cc71025e25946434703844e243c5ca436d98ea223c381892706d9285e5b48590942b0844049822c942709d43694a118bd21742163c2c70af9253662989d2860f0c1c4a64a0f8fb2095224dc9bb218d04d64948134812302ac04841978332065c0f34495892a126a4a6c19912990ca64898903065126ee4dd90be941b314c4d68b90941722841624009985200222dacf3f0b6928262f488490ba120d656d8834940f2b7c2dd4a058bce0a9c42946d38bd21b4a4fdc90f0cf207a24bdc84911f916be539858683ab07542d748a1985e25ec58888a093f3070464d856293ef314c2d349f58c66158a4f9c9270fe527c6730813d1cbd0e9624583a48e4f03e439349ef89d6331c2724141827e05024f6c58d1a8e09824f5c34109fd228e0f4811b1145173e1cf85ce8a3b08240874473a17e43040c8851f0a3a11ca4f4c47f048d279628e84ea9103314c4d686c8898724a426144e789ce340c27043fb9c6a3afc1fd81d5000a22024f1cfd518f231ec7f584f1093d24964f18c7a91bf3ff47ff88df1249278e10f874b92ee1d2a4edc5ff0ba527567f986f493a72ae44d18aa8928f31cc02489468d43182c35049d1843e13fa4bac6c912e9273e7ab82808d8f21f4483858c88431084363445d8c5611742f249cd8b5624a43f9492382c6248a4e5c9270b561fca4e4c9b3154a208a3d3ceed0e251b265ca8d6f17210fee71a8ebf18e6075424686c908fd0e961d283fa875f17b41d7442f885e3b92298c56b0a611bd680387a68b531bd42d449c795721ed412b49c5841a08440f349bf80e201f43d649bd809601242a647278e4e1f2a17bc36105ed0fee05c83fa886f2b2c21b4237933208da4ddc44521811f1644888c4846314543e2422f845e331411849b991ce2e524d8c1d50b6112a6493880f0fe622344478341095126be1a78b949353413482786d90d8d1be63e98b6f0451041e37c81068d8f2a24363499fa00e1e9c816471b8e361e9a4cec199132701040de499198f60b2c1b082f0931f256400287e0931b224c63a88bb98ee249c45d498b800a11fa38ac7bd21f21c5212fcf5304bd0246048856c931310140398772930f0b441fd4715a16e431c24c87148283050464343bd962a2c3c1de498585a215f2069c5ff01a610122f2c2770bc925e663b8c530e5a31cc5e4880f12f226cc4118c748dbb1b743d349838bd2058c2b5884909c52136257885e8327064c4264981962a2bf44bfc56b11f925e65c88b9506b62bf44bac34f11f9111628e851f03e910de16e8444846f2bf421b8bc71a8e08da21bcbc7086d1f26424888289fb40bc82087c909fa41524b9cc530e762b8c2dd496f8166048a01fc06101b600fa4b6cb0f189a25a24b5cb110d9925a6401878492cb0a24090495d8fa62dbc5a6446788ce079a1c7cadb135a0e3a3c3c5e90f0d16ee55c89a31565091e123825b0b7625562788fd2925b118410a449f893e16ea33cc9550f290cce63c845f066514ce4b9895c86a70d4c3968c76801324b400443538a660d4c6398c77189a19e463a46e392da1b8a4b1c39f08be07223c2c9990f091956448865485431f54150496198e61a4c5d7818e92bb2db45a6452d911e14b2299c35318e614cc4868c768a6714cc449835318e631dc62988030b1514ce2998539110522a61cf88a892b72bf425b46dd9fd631ec63c8fd509e21b724a7cabd0ecd252e4be894e8a5b1c0c296493f8d56088220dd04d0836413a439cba713322e723e8c20d127d1c6e7f58c7b1fbe3fcc38d43b5943a0ed23d1d04d209e1b643d1839287671b841d946f390e61f42294c279121a252a083c10d020e10442948d1b0de5256679a826d1e6d255e3288b55045225c44a8c7d303ed24fe0ab81508d430e7c1a84255985e095234ec3950d391116350868f08891fe64d687f89037206c3b6869703750d4e1a98c768a7b14f40f4493d8e561a1c3b346a78d4e19a2492ca0903ed245e50e8adb155d13f60e9902288cf0aa423343a789fa0e9a293c5271ac62af450e872315be2aba293ca1d15be21fa1a9c353144e149a460c2790b15220649e8924891b24f448b848c8417230449e891704151d0e49e89170e8516ee46085ba8c03230430043d39182) (ReplayFast.packedGroup 6 0x31cc02080808da31b4463a4321968e2d0c190490783d21a9433d40e9842e03a23e2c9070f8907460e88c7287f705fc1fd4a5198a629ba254c4a918ed1bc635f86f091db29544764529920e14a24f9c9f318ed25be4b78c768293052463948bf81ae22fa16bc2d718f915b6108856c90d3241c4344a39921a29f2436c86d18f10a161428c7a91d723ac63b4a2d901a28e2511c2fd14b521f652b8c7a8b5f16bc63e47ff90fa1ffa004cbd1001127de4fb8c768cf3287c33c408f81b2023a30cc2510c3120e641c8c768d6f0c5435b4701945a294218cc3190e0114b6511852c959b02743db481b803a00642b246238092188a3b5c76b04f2206a374cbc710e514ee5e3853a885b13a437481c088431084216402f86ba00bc29f44a782c6129a19ccc79008e0ce2253c56b094d18de31b8c728bf7224c2fd8beb0ba10f1e1e38c7c86730d9c19c4ac9854a2b1e63d82f1194e0d7237dcac7136e296c37d4ac7935a31ea562c9c50d390fc62fc82b707e12b062598698879b31cc5d786930799270e22c8451115927064e182dd138205ca45ec445117a07d2552c19b18e51f16486852915491ba602286e88e7b1cf40f043c785660f1a316c7c518ed01be638848500ce01ba10ac62d0429150668a8540917f269c11388be940f28745034abf8e762b8c0854abb978e204c5064a9398e609d40b181cd199e06e2207ca9317290b5e04e840f07950ab616b82ac86ab31ec2c2806706aa232a0d5cc73121a1fdc0d5486b90d6079a055cc4f01552ade638848b023d0da61528583013a08ba080c10102060f8c1b443e598f609441f28ca705e12ad612884811555123e4088c768483123c12085b895672f4c46e42e783ea0aec1734ab1856a0892012cc79058200940f3406198e21f040f38061024d2a464d1878a8f730274548822e87ab31e42b0801900360f52244c1b518fa0b8c3db83cf09121ee2557c05515050fee0b2817d07f525e64bc81f4913f09d444f45ad85be07a40e385ac954b193c0fa40ab944e1482047c0ab011d233e638812b119d08ee03c823a954731dc33285a687e3058c1f843d185720f42308c9970c210d566768354953331e44b383a998f22e9c1d44a97900a0bcc549cd7117251a4663c89970d21167643d859c8f6f31f43db83c8952331f403e87b7151903467898c751e5e03423bcc9a30ef12a3e00f801901660b8c2004a8d80fa01dc1e4458b84f2224c2c54a8b98e6156c0b186330336073a4fcc34f175e0702039c2d900e527ce33289f292df31341138838893b1e8c24e486d940221b23c6cc71025625ba24acf210929073e4fc8c728397073c0e5409381261e32476c1e70c4223b2543cacb061112ae25583ef0d9d1d963738764950731ec1aa8cf305e12a064178a270c1617622b6c00d054e025c2b645658aca14446394a7f920e17e404e886984f224344344a7d98e609e40b181ba94f707f41ba41cd839a31ca388cc7304ea1c4248dcc7305c618fc48d48f18ad631e44cc834f0ab623c253ccc75112614d253bc8930ce1262605d83548ecb2b2c349876480bf11f402f8065049e26222abc1610a1a1392142c48b049909ee2ab862d04f60a123c6c1630f1927ee401890d18a61cb441c8c7486df0de41b742ab855627ea468c8d109c51c9e50e872693cf0584134822a8c3309144f3853e885f026430c439d873a10ba430ca2710c129d6449858a8b070d841b3858291d724a44754a73943a144a475c88f0ce1160e53585828293052463c41d198f223ac34987cf0dce063c20f81d1028929c64e28a1094df21ec4ad4865921a2192536c0850455144e56f873b0a2529560d28a54940731e429f835f132e280c35fc6bf18f129ae135826703e9197e106865e94c7314c5314a6784220232531c9ad108129863038c8694bf0834108851a847b09144be823c94bb02d405e83e494b7158413e4a59816a02f41aa4a5780be0d9c3f14a558346079a529c47d089d14ee4cc8ba715fa14ea528cb170d99292679f828093d7269c11389ea93b72c545c845df8bbe276a3c9cb551a762d423b4c22714910d6e5128a2918a6089c1ad468f8d1e1e4c3b44a4f8e9e07d23ccc7990211293658187d916a51076565841c8397072c0904a4ba016164a38fc30718e113762dc84dd0e3d26e6256860b0ba5123e38f848f1371291e2688fd4937313742dc47f583d61fd24bac96711f9258e4dc8b90927b314c43d8b9506b625d242dc85b0a991e864b389d68d8331cc13a87a08b332a8454f804c886b31d43ed86c1031b13340c68598885f0c3c4c2441d927a08720c6c17103190f66368841d085d062663d892718e21cec356843507b20622496c30512c510de63c8999086d1ffe493880f148d1c3e04881e6839b09d4387418d96a607340c681f68d7b1af43ff45f598e2392c09e42858bea24b2139c28504e529264d18c531729291e483867c940f314c39d8a06919f02cc09241af989e06ba43cc2df119d11c622a847090b321e442c44fb8dfe13ea51cc6ab117d06be39d81ae853b415414e422384460a72120c24108fd062663d8c7112562b8c0c44a37908e3fd24bcc0430379147628e88cc88cf0fac233435386a625e2460c927101a1a9412146bb8cca1aea2d7c6e70b5d21866028860827b3c7c63a8f0b1da23afc71a8287094204f21fdc8c10459))) (q (ReplayFast.packedGroup 6 0x58c4a346cd98fa0b8c3db4679901e2f245c84675829207da197cbaf065d0b6e2f382da8cd3268c39845eb903217aa330c5590b02153a32dc2b70739194e63e83890ce90cfe4cb833e8c470d0446342c785620b1a2cfc89d0ed631e22cbc2b1059116463a7842c87cb0b441f2455d8bd21e722aacc53135a2afa1acc5e706b20afc5b084ec844326d4110455198e224ac39d86bc864f29ac1938a6b04c60922193c24904cb09940fa415f8bce11142a8832702be07d22a8c2bd13c900de63b8803006d150e639856103d606f229dc70502d22aaa28bc15b002e27142f4874e89b323e463e44ab98e623d42bd834f0c6d118e42481e705520ad44c242db8c160b6a214c9270fdd107e3118c72883b08744e34387938a131c1a84375895a1ac42744349962219e2197c9a30655014e04580528657200c629840e86530cac1388329136a103a195cb1113662e6a194c27106822402190cc7705db200c097cc7718a6130a066c517025d032e06680ca852f2f3414b42cf8c160e341674297885221ca130c74f0955049e02d812684b30c7436d42498aea15fc643423785ba15020acc1e706ea0562114cc790ac2012426c41e398f6122c16c88ca83a331e455c885a834f314c32d418f93f6288c6394187961e06165e38b9082fb31f41c482d682cb2c3c5e38296828b0e2438441039002198201dc697065a15ca019c03b100a1484396877b13be265c0198669144a272c63a403396fe00ca01dc72d006627fc4fe81870156040c5158a25145212cc1a88c75139a1d1c0a2890d17760c7c3e786631382098451f8a430076069c50b832e828b05943968033030e31cc48f814516d62dbc4e0891312060cba0a2c03316ee2eac055872d006612cc441810314560d4430589cd18ea061c0a2416581561cb401984b31106040c51583510c16273463a818717662c84594814583a208a419787d312062702081c99712a500ce08181450dc2059452080330d0e0d020b2c99712a5051605584b30bd2040c0c28c75063e31cc2ad816312ea00cc34381450e8e314c0c380ab132e1cb4290877b10761f2c4038a8113ba27641a887d9065e27340b241458d0e0c7c63981630ab631d43968acb100a148451281450ea21dac2d588b080672b2c1c180331596265c259818f121a31cc53789d718a6243463981630ab217a44cb86010a4228940be89c50a762ac20c7c72d150e314c2908a2518ea089c41c41858e5a2b2c62189130a42150c5218c75028b10740c288388207265c39686530206310c489860118ea199441c41038ca6040c0c781d10ab602ac259872d0bd2058c4ba814511060b7440286e7150a1dec41d89dd13b226e42e98c75139a235c5aa81e3046d063e3298103030e1cb41978903031e0b740a2889318ea248441e41d1912609245b484b3132e1cb42f48c750fa6307c11481d1100a1dec4ee89d916ad092616e8c75183e235c24342378b220e1c5ad8b6b064d07465408952828b02ac259872d110620143bd883b13ba27640a28c74831f1b9c3cd876e820731cc3498102830f1cb46248ae10ef5040e4cb872d18e624345438663020505f63968acb0dd602ac2f484b318ea244c4ff89030ef60d2460f89df13b2277441d890d18e6058c13c8997137208b449180a311b61db40a282dd02da05943ec87cb0cd22384472859682cb23745a68b6b09d105163e985e9096626e42e989cd12ba237448f4103959605cc0c7841f05ba05144af89d68067003401981870206265c25981d10e5a17a40b28225065a08dc0fe8953043a05f463a8c53107108de13c890d0cd5061e4cb8c530c01040e4cb872d03fa061c4cb80ff020612cc0e880ff020600440068559046e243463980410ae228e211bc0ff06422b2c3968173132e07f42598a6f13ae0b743e68c750b560d0447f418798a61f2a081cbc70ed100ce0fe8acb12ce0924543865705da1cb41248a871596259c1c1803302e6040c0c38a010d1e1e846388259060e21ba0c3c651159608dc0fe8999030d040e565824902e61d9c2cf803303fa2a1c32b896707060ca4081810515960514347871f0ab90ca63288b3d1822302c52186cd05d6266429d830713ae311c63889ff0ded0bb63968997096a0bb40b989d703d2280416e86510f7e2cf45218952864331cc3318550830f195c4b389d705ba061c3df81e912ee1c043508bc716a109264868c731596259c1c18041046e156c008800d0ae228e2019c96715960e0c1958237002200342b8830b127200cc5658a0113321e82019c249132e2d6c5ac865113ae05cc3c889fd1226240c1948c7106923124019832112210cae5658c73121a1fdc54381730656155416e87c304b21e82124cbd3002207f4006823712ce2b2c1c183050ae2010449c86f3121a1fdc543876702e6118c32b82dd03ee1e844b8825904921f0c5228b3c8de708dc2ad81bd14721bcc5e98acb150e05cc16e87a1132a096433282e5124e31d249cc011001e01a435689390dd90746565838314de31cc0e8890d061129be2ad8974828b167c0b9814492eb0b0c4ba41d18e5a31cc48682ef0cc60742530c9fb18e5296e3568bd305c9031e06080c709c1184657186108d4312f431a86a08a8331e42a0857a94af013c63c46df84ea1b7a3a1c5ff14c11b5602b81e6891b1d0c2468c728aaf1b54671855694ab) (q (ReplayFast.packedGroup 6 0x156c0e2c19b0389022e259866080a7022c02981f483cb201449c417398f205cc0f240ff962e31ec4bb80f701fa03fc5e98947097a31dc39681c70b5a313c16185e918ea30943ed8891124e21e45ab8671165613ac2ad8c728ee7249c3b949498ab623f24a3cc7b12ee2c5c5e98c7506f730941bd49398c6a2a9a496c0a914d90d0e1a18c7691eb31cc2ad804480a7014c016812491bf31cc0cd85610c9d233634b81bc918f1584463483398ee1c3c44689f280e7182c039437f919a237c63c84f118f5043e087837f1065164e52585bf0b251e86390892b0ce5109663e88ad138610941e54287850e1e8475f48db94361d842dfc5bf1fe522164da88848c4731e41b088da866f31e41b082bb066d10ce639855b08650b4e4da862310f504b663d8017002a1b2c169412798e204b409348c3921a31cc2ad8a38836318cc0d882bd018a138234bc69714ad1c4e449825d00990d2e58a84ad141d0a1e14387a70e26230c25042e786960b9a211c4230c6510662dc8565136107560ea825f11e9104e3198413083222b20f9c1f30f0524860338856868724341a1416982d215b21d2c60b05b20e92483c90718ed209630583ae853f31dc3fb829f104a217a48bc73311b9244625089b08cf7087412b41f3924e1ed444785ab1086199435588390cf6218c027882118e615840f981bc920f198c41b48ff8552232a47cc635100a042a2bdc967157215ea47acf1f1361237663a8927099913962748ce309c91dce63b872d1122013234ac69511a21dca42ec80f009917264e28908822304443d387131186288211fc5c9047d09fe46e827e8ec340343b04847a01a27b22c9d00d0b251d5e80589ec8be3211c2f845b1908e3fda26ac7570be10a067a0828084bf3d0412f40df81be3c5a005c0df0015123624685b0850f0a1c26a45cd850e1732088c11109a900c628a80308cbf197c63e464b802a192a330c2fd0cc11cce447888d146510a62148c7688c70ba4231471f8e66241a316cc4f10b90b963168c7683472c441724193901e064a0a8c1a302a11b1e3638c7685b70e3416d4391873e0e42374c72d0e3d0e8657e86e882f305e46384231874208c21d9ca2f076517de00885f685ef0b2c17b4517801e145a1a4c9a1069122fe07b88be91cb266c51648e190062ebc207485b8c6a24b211fc5e110b608fa46ec1110b99236e15d833a87171cb429e4089871602223cac88d111e1e72084c2af02111e464fd8aa4892b202424a462d9012132a24ac92b14b51246248849483ef31cc63c8173079a1e440fb456d95861cb43794013802615b2172c9ab0f29064e493862c826f0b943eb885f026e064a41ac83518f51e3e34c8a608f0f027c2f6820d0f1d137625d8786892b137424a48d7815a25ea049c015001a2714049486f913e09d40ae81f5055e21ba3d5c55b039d133e267808c86af02a41ab450f8a1e31f235fc0750862048a275cbc709d5143e20587aa89571afc25544eb96ae2d2c28784ea8c231844216470f97a628ca0acc57102b1184606184e28a330b0c28c413598e21ccc09a428b8586259c14541558e76313c308415182aa059c264815084ab31dc390874482e71a4c0b941758fba05d412a8c74849f0e7c31a85d88063093c387402b806200aa39ac7db15650e3e50e838e878f0f1c63e46bd98e21cd437f86bc91ab03f406b80f918ee203c3da8428919717a44dc45f7802a17da44bc211138a17de15a8982884f31dc40188368767225c1d9402998fa025c0144423884e108c45642158bee09dc22c8214918f0c1431a854e846300540098230906f31dc396883687cb0f9463d489d91aa31d244dcc7915961e4243fcfeb18f617c42fe89550ead21de15d81f4878f11a41e3424b98f611f41254873825a21be021810885a731ec24282d290cb1f0408447c38f8631da1e8c01d07a11e8676885110f41216e06889ce909f1cb44a7483d8c6a2014556483b8baa341c2e946eb81ee035c37541199586046201dc2c300751cde639815d010608ca32fc2e3159a07d2321c80f18a61cda1cdcc7d0736190a262c4c50cbd17ce2e88b15096606122f8c5f10be616fc7fa483580ce160429f458f98f61ab45e988090cca31ec5718977126a163a403c7cd18ed20060f382a9130d1fbe5e9889a89430a1c25047d998a625223e7c893100a16323e6cc5313191b1e39686c68f87203c4fb47bf83e6218a202c0b5018210123dbcc530cf11d2e3a58c7a8f433b643d344fb98e21ccc27d81e88f3b314c43d83410cf10c5e18b8c768dcf31ec01080230dcd0bde011801d05ed1e6e5878500835f265c0d7479198f21a4c43b476f98ee24a441e414998f2268c6398c79175e05223b5cabd122d1da67968f428ecf27c44c744d198f63fa426889d4829331e4561869312c20524427475195fa2f245a9473198fa0e342f687b68dcf11f4373464b95862af463c8c7d0582192a38fcc530ef10d7e152835e846b2f2411a439187220e3438f46518ca21e4a38fc87f18f90bde17182b905ed0226168864a8107020c04481c085a731ec16988ca8e0b314c41a467d921a200c33e46f79792294229ecc53157a14b443d86f2814f14b429e40a5814e0292375c2270dd50f1e63e809f0bda0f1a0d3c9ad034d1bce5558d6915511bae5e38a0c8dcf31ec17d8ac88dc3200c43246db98e6) (ReplayFast.packedGroup 6 0x223c3ca832903fa1e241a784dd140904e6785849f022623440878959027117ce50d8717022623444ac86c4859f09742d6421f843e222a12dced1059d04e609c825a8b6b16d42f9464d936a1e522f9c80711062c5463a8c770e5a314c2b786788b6b064c63a458f98e60afc4c08c770e5a106e629856f0cf10ee62fc864c8323127c78584730322206c1dc44199e161b6420d84bd08311446525859309e21c72082cf0b1c6a12844d8810489a717a46298777097f26b44078c530f9a17ca25ec37f110e1e8a012c02518ed062663881890d7a163a105cf0b1c6a0a1c7898f1f1e523b4410544918e5a1daa120c94b12ca0d02012c80f18f600941208c7507b30f6424884b3124e17a4350824f0c6a27343968747179a10d45c4804c892312444028521144a28a441943d987b21cb40d38abd18a626b412b8601144a2c4c38744918f9a24221ecc39f07b2314c2f4898d135a17ca1ecc80506f7259425443438fee1b9a167cc731d7a14444884241832631d2105c20b03a906ae72581ab18e1082e26986c503cb25743b341ab852a082c4f889a8820b090408283d8804b31ec1bd8c77004a2f344078880804b00946388c77125631ec3568c75101e19b2012cc770f9a31ec0f28bd318ee31f42da86850e5a17b41bd81ab100a18d4683838d075e31d44e687db0da21cd4639824512ee1584399883311ba148c458820302a614a412b8ac30912192c0238781004a01540de41ab98f607945e98c7718fa16d4342872d0bda0dec1c685d7075a31d458a89cd124e1f6c45389770e66063421a83430356124424786650ac206f4101804110e1079663b8c7d0b6a1a1439685ed18f612f41c684bf10f2209463a89c5100a18bc3148893124e079453b852311620b3c63982790ac2010452a81bd0376197c10d81150e61079631a880515b61cb449381e515b61cb4421888f111a2aac3f68a310fd6199449f875d1071079630d87f30a4620243f581e5107a24d43ac87e68da31fdc41b468598ee0dec3218c788b7320243f945b5832631d223fc47f0b690ee64d886d10b710e5e23f848c86f731f463d85f918ee1a140b1837b094e24bc58a81a686f731dc1bd87bd18fa31ec63c88e5072e0e3447288930bf2242c259883b0772273440289970f16209463a87db0b562f4c0db468598ee1ef463d8c730d0a1ef4449837b18ee31cc3fb8909100a20dc63a46858d0a0e5e3ca8c74847731f463c82bf0ab2137425985f90de620c4235823b07360b021bdc7bd18ee224463a42df92ee0b7c5e9837a805331f41cb80288d4727c44ac44918d4621621eccf0b0b721d9c24841d59e3e3ca463a86c507b207523decc7718ea314c45d47858e4a0d02143c5cd050d0f1615e83c484e309c43c2478d98e212043c643859376043c30986f509ea187c1c2450d82de143428247978d4a209c4314185935a061230acfd50cb618523bcc7230ef10e0614a90a4810f0e040434719975e268c54b47158c42113a0edd0a103b518263cb8608837f29640df898909cd0b9e2b582e68c2b1b7438a4609933e18520edc6090dca12640d981db04e51c5681686158b9641042f785e10c2909fe088871904fd1ace3018a1b0bde1ae430ac61310aa1c521c2c2730d6606ca0edc1db0c2e18541c290b08417125c82b820a852b415414a45c18b82431230ac7bd0c2918263de90b88bc3411c82d45cba08a1822005c00b0bc113d687c84f4874f43e42e541b3a1f20e9a0d8c1b303611cae39588848c97005c32546758cea31f2373c90518ed0be63738c7a82a308340a84193832631da10ac55f0429022617c80888f4f226c463467791c219dc0dc8815135d09fe13f87a69243012c31b44d198f23f4c268491d8e7624a4338433798f231cc2b58337123913ee6388ae309f516d624685b482931cb440181488d2331e45d78690923b24740fa469198f22ae43484479903a11e2268cfdd09a1211e4018baf1241187e81c861e8217094423e810a8ddb0bfc376461f8c3e16fc8224757a0721824301904503a6408c32d45bf8eae16fc42347ad8e861eb24aece610f4a397a1ccc39f071a155463e4333901e0e62180c301066525563ff8c74918f3fa463d8a37118d0cce024856b056a0cca373c2cb0dcd253e49484fa8dab1b2c36a48db98e615ac272862507dd22760ce88c486ff3cdc44e8f348227008c010810e821b0434089837e91a3006400d810e918f286c523865a8af715ec63c47918336231a0e3cc4f038e2aa23b0cb790fe5057e09c89f102bd1a5622d86830626294a2f3cc5311b5022e3c8808a88470c4c31a8ac0867b31f422b842280f331f42f3856b057e115c3b0807905f623441528695008e0cf22a6c81d0a99251e189827c92730b0c15f854092432f1c1a08b9c91b7268c2b64079857e179c03c489b946e1c5a32dcfdd1135068e50f81a2884731f415f85e70ec201e421144b98972196a0c3c19d0336061a44dc5b111b5213e2ad84b30b9202bc47e47fd978e1ff2027c049009e213a43cc60b097a17623b0cc7d057e179c1e7435598f60b642458354852f203c14b41af9586071c0d74545962a20542a28b908e5f31cc0f385710e211c5e50d872f0ec118367ef8feb0e363fcc8168847208e1834146905920b6136c81c90408ceb027c38b466198e6226c33a45ad80d22482275c27502c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d62188075023d01b6038806d04550416638876301662ada064c44b01ca145446b88ae80ef21dc02ec16109e61392016cc7504b601dc63c8105005a0324094805d100a17a40d48cfd137106a61dc8c7d0bd231dc2908a2b13710326402898c80bb31cc01681050252096c40285e918ee243453c8777137100b609484ad04b620142f4802500ee31e44c6802d02c615ac1dc84e918fa141c284805d18ee22ec1a3880f0e42223444784070e9e0b9c02381b903f6032455e859d1792230202ec12900ee31e401683b918fa15ac08284ad02c6128c12d8805004a26342f4855718e231dc30589b90916166c51589530e5a26dc03d805c819331e417d863108a60ce2016cc77124e009403b8c7304b604144028129005a263425685e9104a182c4dc8c7d0b3628ac4a9864d0cf900b640285e918f20bf42ac862f0c5231dc407872d0da2249c2038c730fe6058c48f88930a1209841ea8367008e06e40ff802d01920bd2094c25b100a04a40d48c7506f631da0d4c12900ee096c0828c7918ea341c63b88050da231cc2538c7d101e0f62094cc7504b604a463b88050352096c094834700ee31e4639856b02c631dc39085e9044a0aec0b441a991762f24446888f11821e720b4cd0718ee20142f48246825331d4638802500ee31e42788fd51c6a1734785800b01be0a1c06885db1e96273c26a8feb122a292c63b825b020a20142f48f131da21f6c4938129091605a40d481630ad6075403b8c79035215ac0b18c7704b620142f482251a0e0aec39686d1048d075645d898d1792203c44785ad03aa31dc4078bc910be0a7c414872906822e620eacebf0942075409e82fb132210ec39689c90672101c4ed89230e9e250c274413da19e31e4830858f027906a663b825b100a1b44639413da04604f20b4cc7704b620142f4807718f231f415f816902c624bc45d8bc9101e2234447893c82d331dc12d88050da231ca094c07718f2096c63b8805185e05a463981a918fa14b42b58163124e1f6c2f488bb131a2f2440788a1111a217c09488a3080e14f43a784af0c6a258c4ed82bb119213a20d4c16318ee17a4253892f162a19e445d8bc9025105a663b8927100a1fdc48687f3022e2234505413d9faa42843ab85ef20723fac7ea8915216242847ee86dd0c2a187c81690bf218221548208b6f0a3e12740ed4105832631d2005c0df001501de12d8805020a06ac082825b004a01dc09e8c7480ef096c63b8105035224ac03b8241004a31f463a811b18ee201439081a918e6247c12089490186156c2f4854b101e05a20d5c46518ee203c63a89a503032c44280413d835231cc48f8c770482252406182c30ab6058c31a87210bd220141b681811126203c265411b871a31cc48f89490186156c0b187210bd2201444985b70f9e1e84333842d137e29fa082ce350b9a3c2c06f828701a23d2c4e7823f1e2631dc12d8805053214045898b111792082c08d8c731da23afc25081d50be2058c16285b5131a203c8678e4b18e201dc81c82410bd242840128c751e3e04f449387db1176101c36189cb0e663f7c38d885f111e1b4c3a789a71fd616c42c9861f0b7e1c0c4b185cb069e1b5c06183c3051a13cc2b29023021e07d481684af20823f4c08285bd0446076c8528295097a06aa105c29918ee096c402850116262c441628bc90b6a263440790cf1c9631c403b9039048217a471a85cd1e16037c14380d11e96273c11f90a1004a3b4463e902503a631d478f820b1176101c41c87330be2223c4868feb07a61c0c6398ebf027a1e9c301834f0dae058c253871b0d7223f43a78fd3205a0a340618565020a41042de82230701060663b88050da21cb4561874f085a13cc0fa848f0a6e151c458888d03021f2c34387e512760d9c1bc857286db31dc493872d080e199c406880903021f2a14ccc7704b61cb412085e9100a31d43688c730ab6247c4a480c3048f152c407898d02d3101c09d407784b631dc120880500ee05a412340778b6a17a412d8c77100a01dc4c685e719fa26e2123cc77101e11942808b11134a31d20b4cc77100a18d42898a3502d231d2120c805162a341c280411b8d2624345d78a870e0501de7258c710b6a17a471a85cd1e16037c14380d11e96273c11f825b18ee201485080251da231d478f836d0416249c3ed8c2f0be205a431a90cf0a02203c5e488a104821ad44c686c3068227ac5ca885f1fd6046c1a78baf0dae28dc2038c731d7e17d427985330a221b4c491816311fa3f7c38d87e100ee030c2df810f03ea15944f884af048e3f4c81782990bc2136c85083b7078641348128605053a125c146838089b731f481184db0c1a125c14e83818702076a0b4cc77124e15b40b481810b711ab639689d284c3058c130468584f224340e0419191a206422dac7af04b50416725810518e116465e489a30c0228942c8449ba1421e9c7ee86b91fe621540ed8937214a185c41f84f5208209cc81681b30dea1264468849a8b230d044e8449f8ff61c62227c4570051082e7858e35050e3c4c78f8f29041631d21bac451089d096e2da8c7704b61f34484425b98ee203c6278c750ee631da09dcc7302c6164209cc37509d204ec1f74105820a3c2c71a849f02720434104888713d1082e12f820b04b5091e40d89f1048d0ca649387cd18a60afc5e4858f0cfa) (ReplayFast.packedGroup 6 0x314c0108c75084e3afc088823f00f221fc78f80051fd628dc2888c710032085c01390cf09e240e42f490b11346034c03588970b86084410681fd094e1a2463e858b102e1f2a035c6691346085c213803b0ad641840b180510c02289411384070da618dc035832d0149034e10b802d18a6268c45480270bee140458a8b1314e2129c0fe87cb18f902ee4c6813d00a10296020897a80a3428421589bb017500ee2b58163008e189431d819d080d009e2b5816318f6122c17e85810966066c4a4827d0f5221f4314862f06ca0d8c192832313f6150c19b81ed082a01ec05987ac804338d42e68f0b001631ec7a58fd306fa31e4561802d0252032463b8c5320c2085c0b18c710032122c81c85e900ce42c47f590a118ea3c7c0108ebf00f2001443f89150a221d5c2f7802718f600b409480c918ee31d4010821718e2122c03385810966066c4a4855b14b205a408e4027a19e1ba44d188a90242203c54b8407069e18dc01380a50b8616dc10889c50e261b5c47e840501d202bc16883e5020a0adc01d80ed01a61684028805902020dcc1478420814b41840b185e90da61d3c035805901d2076c05280ea824331e42f48501131a214a08ec4b31212297c2a7402198f2085c197890d00420c7c2598a91129220e40a782c3103a11b433140cb83de07ac1c240c998ea31cc63b8c53084d02ee63e902503a61aca03ccf0b1c9604447898f1f1e5231d471a85cd01be03446388a490502079424640059e16392c0888f131e5231c471a81a90d8a097c002895913e21232036c0e501ce2714504405998fa40940e9849a8043314c63b40198032016409480c9004231dc065872d18f631c424282fb005a31d408e8cfd060e00a455e88970ad6058c318862b0bd2019c4078839080e243403686d3124618ec05185830d2e011c3b681e1017615dc29482670282075c090402998fa01e415f84570052212208ecc71060e225c2fb856b02c631ec17d8cfd0c6218ac24285e900ce085c07284390a2a260c4248197040a1f4415d859b00f2059c067811d0a5a0aac1968819147220e208ec33903ea01d414481dd0e79032e63a8021084e31ca02ccc7700b207f4396802103aa31d202ccc7718f200640648635065e31cc0b189a3089a1124561872d0c6218ac0108c7b18e212142f4802d00ce31d408e8349143a16ec2968add044e20e4203840f1206244c036834f17420b54252863704261a5c10581fb04221b4c05180590b0e1db409182c3027e0d4c27080cb03c1047663a8c7718f200640648635065e31cc0b189a30e5a00842f4802d18fa2f244c6880f04820bcc4b18407069e0af415b86d3023a04ea105c1db1282170c4e282b711f9076e04b83c312f5047604b8196819331ec6388019090a076c17d80c9005a0474639830718ea225c2b5842302c6008463b85e900ce1cb4105880f18ed082e41c84070c7601b402380bb0a52017458a87890f2a22c20edc019005a04746398c7b0846008463b85e918f2076c1878315138a110c429850083b7076c0fe802118ee31d439681d483b731dc396802118f60064016811d18e6108c63c81db143a16ec56e89a3069203246388163090a17a40338c750a5a089c41c8407081e240c489806d069e2e84252820b072a207c1e083bf128208444bd420b83f608441d588530a0107ee6398163069e18dc56585e918f621244bd86d712ea030c01d8587085a028c0cb892d015a0dbc17841db98ee1cb40ed81fd004231dc0ea8c7483b7006409480c918fa17a40fd821103b611ea0fdc019025231ec63e884909722b120eac80f114210a2064c019025231c408e8c7301ca039c06488970f91032608e802118ee00640948c71005a31e40ea844b042e31cc07380e518ea31ec21183490a5a089c41c89131206101c565884902c612142f48067088e10f450e85bb134629c432085d915ba103c163834f174217944bd80cf019225d431b84a5056e02b42c485af0076161c178837907c6028c1bb820904ca21a20eacc710032039c09480e5109231ec63e84b915890476010842718e900866298c76803331c463d848b18f631dc39681d518a600644db82fd05fe1bcc55e846b18fa0afc1cd898305d231cc26e834f065500660168c7b18ee07546298c7100ce07ec00c8c7718a6109c63a4019845e006400f80210416047463a422f8bce31ec629872d18e2019c1178c7d18ea047650e8953136a1cb455e87e918e617dc2f4852d0a7a16ac3f8822705a6081413c804d0c760974020889703ce04741fd422f98e615ac0b185e918f60afc3e384a709c202ec2e180a909e608bc63a8407012e06744c18041066d07ee0168c7703aa314c39685e903f631cc0b1856b04b6006400f8021041628744a98247112e31d40cc80410a5a28e43f8425b83aa07ec639856b18ee00b463d812918a61cb42f48c7100ce096c50e884513220984319899d112d098639685d714ca29a458a8bc916961f5c29e8c7484b7075463b81fb18e6058c2f48c7d125e0ca463a42478e9e09e44168c74841717a463e81ff871a197a0fdcc7718a6109c63a41db87f20fb42ea41d598ee179c63c41a982223c4c71a8f290d8a097c1bf83968253064c63a40bb83ea1dc463d82a503ea02ec56340c7818e31f208fcbc909fd047602c806b023901b63b1806d0249031e06382bd079d)) (q (ReplayFast.packedGroup 6 0x642c280e50bd212b403984c500de0b64305800d08fa022c2cd82110d96092c017805e801b31dc006872100e6016463c8acb18a61ba44a68a251452089c05d8c7480df016463c800d140e31da006c02d0032039403984c5095a17a463b805918f631c4037802d18e200640728073098a31dc63c85e7025a00340cc89c511fd01be1d281e30c1626dc3658c5312a620bc4c685d2801b01bc0168c7101ca006463b8c7918f601cc2f384c5025a145436a800d042223fa037c0e718ee006463c802d18f612b403985e7098a31c409685150b0a121403381630bd201bc4078c7680df01bc1f780d302de0322037cc71090a01bc35f825d11261fca069c3ef01a607d2073cc5318ed01ce63b8c73121a052202fc47d05b2161425684c50552143402f80730e0e1d544f740e5832631d2069ca5913dd016600c805918fa12b463b8c53131a2092064c2d90c161412045cc7b0b0a019418a824a80b3064c63a405198e624340a4403985ee197a01acc7712521c8401c88910c4e22743a787c4805331dc49487210ad6224c44b876f0c7a010451c401998ea00a402c802d00a2006401a8c770e42203c45d856f0f2a101c34686970c7500d663d802900b2006463b8721006a15ac01681630bd2022c11282bb02d102ee63b8721134a130c203868701a50166028801918ee1c8448688031256045a01ac01918e60d1c00c803518e6014463b8723100624344b689090bd2175c58a8c7512521b84447888d10f62f244554035803200d4639405198a631da014c05900a231d431a8029003231e463b872108ca203c0c0842880a331d463c8051159601640148019005a1c8c63b87791346274c300802b144a02ec1138407019217a463d85811a0e14bc2a4854b1292130c52e88930275034e44988bf0da61dd444a40c98e46274c232859080a301640148c790032014431a81aa8007000c0c84051805a00640148059019231f463a8c7900a20dac39189a302662b0c55480e518ee02ec0d5892902c617a463d8d070a5e1524314854b0c5e247c4a4811b03da20ec06985df139a101c3338b8516fe20645c685ab127206b40db837716aa0ec43d48b6d00d21aba072c02918ea109c63940c980b21eba04ecc7d02c617e427182bd0e42189c01c81c1085a0274212826b14fd01e663e83890bf20b5c32981f480b30164014898c80b300a463c8c7700b224244418b150a01016663b802918f21e6c0168079003231dc0148c7918f603242118058819300b463d872118fa032423e8313006a034c3138c74819331e45618721029a268c08c8227019231d2069c5f90336156c0b18c7b0e9e0ff447a8637038207d40d882cb158d032644884c280f331dc639890d02910166391873880a32b7c3bc402b98e624343908c790d1e07da014cc5318ed009e13b856908b2178a010cacb08d605f200cd0b118f600b463881290bd2006424580c902c631dc0108027073e108c867802b060e0be46298029112e1afc028902300f231ec0168021019231c40138c7718ea108c2f4848b02c600ac18388970d7e314c02c82f90e5a268c01d81f51792203c4ed840700b901e663d84f11fd638d42e68f0b00163d2c7ea837d0bfa0f4c78f8c752072392c01690a10e5a109c01d8ebf137607d403c80050412245436e8fdd0eae187c816828d2082184c27a827303661264863893704460a744f183930832257414840cb8b9a3c2c06f80d10ed21a8c13f4051912e15ac15f81db046225ea015c051131a032c63b8c79048231dc3968027019600b40648c7b004231d42118c7118f201442f4848b02c61afc02c8bc90a02203c17988e7080e0d3c36b80c30c6e13cc09d81f503b200aa065cc7b005a03240138c77084631e402885e9073e214c280405980d61ca439283410a0101466298c76804f0084064802d18f631c40338059004e225c0cc86ec804f31ec71a85cd1e16037c0168c71003231dc064812900b23d2c7258c5318ea109c75f8111047e01e443f8feb1e3e001451b85110e5a00ec01390cf09e241840b190392162014409e8c53084e1cb44d186ad0c02289411384070c760cb44c0811e80b331dc629898d18f600b40108f1f1e16392c0648c7718ea02ec75f81111e263ca47f58fd300f2245471a85cd01be0344005829310fe058c638848b0bd21afc02c8a4b0a22044c468810d021e2564104847e80b300b409485e918e231ec00c848b0192058c01086bf18ee1cb46298c7901a6268c454878b219e3c7c7858e4b18ea02ec75f81111e263ca47f58fd300f224548309039216242847a58121000a3f743ab8ff30bde01643008a25044e101c54b80cb069e066410590230be6126c826904f1512147430440cb93461e2c867891520c240e485890a11fba1d5c7f985ef019601644fc8601144a089c54b40d398f600b409480c918ee31d405d872d02c631c424580670b0212cc0cd855b037e05a408e40bb98f22b0c629872d065e1a4c48684b3129220e44d182c30a99008609480210176314c63b40bb889a17a463880e501ce21244c685d680d724344018838804300b463881290032032463b82170042009c8678c7b09e2314c8308f4b02c640e472590b11fd638d42e68f0b01be31d478f84271d7e044403c8005047e21fc51b8511007602ec63d8e350b9a3c2c06f8f4b1c9600b409480c918ee) (q (ReplayFast.packedGroup 6 0x340168c710042084444b802918ee065c0fe80410c9e18ec51c85630e5a08640f589ad18a622a453a84b10d9a205c33d402198e200640018c730bee00b40068c77005600dc22e8307073e120401a8021100a18d4318802f162a12ec2d98849006208c405c80a3080202dc2098027033a0612017c003003231cc4bf82bb0bd2058c2728021100a00b401b8c7518e20c1c01a848118ee15ac226872d157a1afc01d8633006607d420380a9033a2334469402798e615ac2f481bd0f8a013a010c005005a000c01b800d18e200646398307178e0e7c63a8035090231dc2fb856b02c617a4017872d0b9e01b442987c900421bac10182310172205c0ce8abd043a089c0518123004e25dc2cf879f0f4a25444534037805600b40018005003231c463b800d0e5a016401b8c7518ee1cb462989ad11522f1c639803b008e14843008a25044e101c01984b313b5011e5e38c7718e615ac0b185e918fa10ac15f84a7125e139c4c089630b661514222879312ee1ec4113891b0406029201bc00518ee134c006403382c617a43a7807712fd00ae0168003003231c463b8c730bee15ac0b185e9001a00ac22e8307006633f43188037095a131428584e503ce145404882e70c66011c02d863b04de1ac409c8086806f00b4001801918e231dc0068c73005600cc31a8cfd100a31d45e3897d18e631dc0158307006a17dc2b581630a5a00dc58a84bb10920d2c3c9851501220fdc5c88545044e193c28c81a2806f14b46178bc712fa31cc0b185e912fe0b0c15d81a3014e089c394803b080e017452740358ad631f400582bf12f500ce0168003000a00640068c7318e231dc63a802b060e00cc40c8035072a0eac1668c7d10921974296834102e900d650483b5001500ce015839f004100be6388c73060e11742fb856b02c617a446f84b3044a066c3c8859b0ba20aec0f685750afe033c1d582cd190e05640a8847503ba077c03a81f48057058c2f485e70e0a2b6c39689ad076a314c5188a3518fa08ec11382bf178e258a014c307112d009e0f483f70dc500865e385e90ba2214c2598a0c803331d463b872d18a601aa005cc7d057e113a002c19318e9000e0018005095a17a463b800d18a6182c3bb898d0ba500160c98c748007001463c80030016006431c81aa8033003400c84d318ed00660068c79000a002c4cc8c770bd631343fe81ae8017000c0058c75000a31dc00680210059002e006800518ee00b4005800318f223cc6398c4d0bd6266439084b31292108c07f8c7505860d344d28929020e06545bf8236801731d4001800b005a00340028c7918ee008400c8c5318ed00864948c7913321c8431a84b30e8e1dbc5618279121a00ac0cd855b1292230c1618697070600843b0400b98ea002c002802d001a31e40018c770e420e7c612892911222f1c4cc8b0f0caa313463988f1030e189c0b181ed008a070431b8647118a07c434b8021005201e401380d50c62171404e402782c60e7c24085e918fa01e401382e308a21d0c54787b1117a2d52014c70107660592010cc7302c617a463c84b3123e2dfc4a482c301860e0c010842c801731d40068b0f12950016001800d18f2002c63b8c75000a18e400c4005800a000c1cf8c770bd212fc006401991ca12a2005c02d001a31e400180050bd218d4259800b159600640b1855b123e25244ba899901862144484824f18ea27344c6819b18f22b2c5c48b790df20e0c21b8697040e27d200ccc7900162b2c0068c7718e61a4c486830913320bac1e68803175e19840b982ef0eca05dc0b68729058a211c0c1817f11de0eea005c0050966000c31a8c7118f200340168c7d12160e5433783510032058c0cd855b042a0fc44a4854f1332033c03682c3158621440f6800b0491006600c8c5318ed0066002800318fa242c449800d18f231dc6398bc7006e25a43948784801711d41ba4005832631d2001cc79001a000c57186e918ed000e63c800d005e01bc016803502c6003463c899718ee00bc3968ac30966066c4a48c750586000c019805e800700340148c79132e31dc017856d1e3e3d2c01a8c750966252416180511d7e00140168019139e3f4c71a85cd1e16002c1be84d5158621b42ad819b02c640e4396877b1c9631c483090b1214231f481281d307a6180c2f7865b0d72215449b861700be27847f484d10546429437290b5074e09cc0d984832186170486084730536057c2de8291000501be63b81a7101e31d446a88230681017e378854116fe101a028c479106d00d60288c76805f314c63b4029805231d40068c7718f2265c6278ac30e5a053443a8a3d112627ca014cc77189e0034014802d18f2265c43a8a3d15861cb40a6802f18ea31dc1138c4f11e2061c0b18165015631f42fc872d12de101c34288e90e9e01143238633012e22f415e817b09c629ec0e3402f98ee313c4838c748053014463b40199c9631c471a85cd1e16037c0688769019609fc1bf898a801b00b400c800d005e00d463b872118a600a463b8c530e4201ac63a402998e601640148c7480b331cc2628163095a17a44dc85d711fe01ec0cc88da806b0064016800d06aa31c2017c00d005a0064017805918ee31342b58163095a128c63a85e90ad6058c014803480b30d54638402f801a00b400c8c7318ee31341aa8c7104aa31d2006c02d18f6) (ReplayFast.packedGroup 6 0x192407980690e160a0a02bcc7109fa18840e4403d81c6015a003c0370c6a0e7c002807704ea066c48f81630ab617a4259808b0bba071463a824f0e8e190404386210c0e153c003880f025d001e2ba827b18e2037424080cd08e2243c45a81cb064e328c003403798ea001401e8c7d112230941cf80a7000a00f463e845b073e00dc04d40a798e217e403b827518fa027c22d80dd10e60f2c17180a6813709d40cd81630ab6037c04d81c0817709d40cd83fd12f100de4488036807b00f400280bb1122001401b80fd04ea066c36d40fd98f205542118c7a817731c442d84fd18f20fac07e8a27017503f604380dd0f1a2a2c21188f318f500f6627819b000a00f412c8c710e7631d43a2808081e7038c01e8275013e1e62076c69d0d4e1962075c72d18ed02ee6028c250175033e63988ad019d03a610287d501d102de05b871f00960202074c4cf0c41039e63e82a7078d039620789db0dad0306060867481bf0f1463e40d598fa17b41c683ca81a731ec245883481a3314c63b40cf87ce073a065cc53160e12da063c04b0092074205dc8910df902e60258552816f1a7c38f40ab8f5631ca054c08502c21392052c27904ea0292053c27502ba08ac1348486814b14d46394057863a069402b403798ee313c01b40a398ee313442e409d8fee2044360409398e6158402481b8810331cc2ad81cc808331cc13a8c790092158420f8081008206f2048cc7307e21cba045c5e9012502160428356811331f422d8674800701dc0014087923e030c4a4407798ee1ffc63a407598ee1ffc63a406d98e609d4024866a80cb2c54280405f8e821f7a004cc49001101464998c7b0d7a014202cc9a30d51014663d87ef15c601d2020c2c109f100ee1818058807304941f982f0805300a463840318ab6058c30886ce8053233c167877e801b2f1c138400580da201463b872d18ea00ec0148c7d001a01ac0368d07000a31cc0cd803118f60224020820d138a00e40324041801a01ac0368d07006231ec3d7802918fa31d463b895500061cb44028825075e2734045403180da20144c6802918fa01ac0368c77001a255400187af071a17b431a8d07100a20941d789cd006100e60208542806331d463b873512ee0142014cc7713f60034002806b00da00c463d82fd18ee255463a80030c6a201401c81e3123209141658afd00d60014639856111be31dc39687db101e2f2404388bb16a2101c51285ab16ba2d7c1fe802908ed00e6006806b00da31cc0cd8c750c6a20146388c77125201ac0028c730ac21cb43ed880f1792021c45d8a250b561a94395805f037900c6035806d18ee00344aa8c7318ea066c00184b5100a31dc4078090801b01ac0368c770e5a18a43178d07100a001403b8c7d18ea00c463980250ac2022404e807718fa01ac03687af18ea00c40068005004a0bf40018c730ac21f6c1c685ed18ee1cb46838805104a0ebc4e6854b101e190c3a884070f8e2d8439b8038813b31cc63b892718fa0e342f68893138a22c43338a55008206f40dd821b0e620454366407780da201403b802f18e901de0368c75001a000c03588050c6a0274002802505fa1f6c63b892718e61584396854b0a722bf45e48087117615bc40786b50d86217c51285ab11f2042c2038069114a24ec1268076813b31dc2908bd3096a28a439989f280db01b43e68c7680db01ac04e8c7d18ea1f6c48482db00da028c002806b0ab212cc0b18bc9094e0d6457f8b52814731cc3168c76813b02743e68c76813b01ac4848c7518ee183c430800280a32f4c49387db0e5a01ac639819b000a158446f8051012216ac33284cd0cce054c1fe848904ad02465e987db00d6001402889ca805b2bf4629802d0689019663e838d0bda00140358c7b05fa160443e81ff0d9a0d8416582b9012e1f8c032886a811731f42f6806b000a31cc2b088df0fb61d444078b61080e0bdc1fe81fe810f15bc4a94077854a186403b407b92ee1c3a03cc92718f62f4c0c44077840e1942035cc770e5a31d4035800315fa106a03acc7b10160fdc4924073883631da037cbc9043d01b64e68c250759002656e800880d731dc3ff8c7480bf1efc42b405d92022e544da834080b731dc629842680b30e8c156405181e631dc07b81f2809f03dc07e82de808f12ac002403b80d631da01bc91d18ed00d61808c7880632014017c6d118ed00b64d989b5124e1cb42e3402b8b060da40ae8232801b201400640298d021a6c11040278916019c17e835e804331d44938afd101e00665e48434800b31dc63a87ff0009003663b89270d8d002e4a78c70800b31dc63c8643000700b4001801918e615ac2fb802118ee1c8400288930422225c63a8197008228e43b7400598ea0064016800d000600140108029005e31cc63b872100b20e640158631007600c45e38635004e002a018cbc712521c842fb81630bd2166c2728033139a101c33388190b562c444bb84410df2229c3c984110fba22cc222865d02f20c1c018402f805600b40068003000a00640108c77178e0e6401485e91212175c2e786070016009e4d6835b0ff1002e639845d0bee15ac0058035067a009a015cc5318ed00a663b872118e617dc2b581630bd215543ec8ae318a631f42358391057e10ac1cd80c70c6625ec013c19713250086001801918e617dc2b581630bd2)))) (q (q (ReplayFast.packedGroup 6 0x1f4038878b105e015c50e85a304a21ba2028c0030e9a31e42f489a318ee12b405580510176254a02bcc7d00ae014205dc82f100e0222055cc73033600c2054c4eb0005026e5e6809a80a301ac02884d918f101460288c7300b2314c63b400f8dbe224c0078c7480a331d463b8c7d00ea01ac62986df11261cb4407800e809f01ac1a78a92807b31f43c382a7007a079a024cc7304ea055c3dd4041800a314c63d8bc7135a256c6398c7d00ea0e8463c86c90bda027c3c38469014e31d41c680a905ae012410885710081012663e846918e6012413a809f0262028c0fa804f11be01446384097809209d463e80a7013e11a43c38864811f31cc0368948807b084404780d9012e17b401e886e801b003400240a980460f42053c011002e039a037c0f701ae01ba013c581004d028e3dc8c7c813726cc06540958152000a048c34318ed0196259806480af0244001402d805a000a01bc62900ad003601b800c811b00dc47f4089806e232a03dc037107501e601b890880c300dc4444053806e220a009c55b0086004c47a82d10ae1013e3e08108807b03041e54037806e31da01ac5e90966145c01a403798ea249c448872d014500d6639819f0061001e0038c7313f500c60018c7304ea00c200cc0f10459003e493804c801b001c639863518ee003463c885b18e2242463a889305d900360068a9f18ee18d4003800f18e6242463a892714ed003663b801912e60e7c31a84b306a2273401a8c75041a0844337889300322ae40038c7318ee265c0078c7110b6072401b86910b52314c4b5800d175e16ec1a081030d16277c27b403798e203743c68481041200dc07d82af0b2e23b201bc123017e062c12e812700c2165c0fa40358c6a242200cc39f0c6a31f422d85ed013e0f2c00c8c7d18ea0e7c22d8635000e31cc449866f03920c8463840198d3a286426384c907be0f5c34180950e29003e3968c76800f31dc31a800718e224ac39d880f073e003c2d2889118e9003e2598a11101e224c629804c800f0e7c25980070c6a17ec4078c75124e1cb4629804c80172cec59182a0800f00dc31a800b000e013c48f855b0966203c00c804f000a00dc03a84b312920b0c31a808b001e068447d8571141203441f88035112600f430e40198a9e0e7c6298351142227342778c751126249c46a878306820062027c00510b6190c63c403d8e5a1d6c291403798ea22444938c4f101e03ac026400f801e2fe4007863511262422007c005006e03740078153001618d4240814518fa28943328599124e31d201bc037000e31c4495800f02a62a7c550882f000a18d403a861b05ca2a8c10e800118fa1e1c34a807918e900de01b888d18e900de002800f02a600dc03a86351126002c01e800718e224ac40686a518ea2f24121403d83d208740008c7d08b61e1c50c809f01aa1a0c1eb8144806f31c44958a9d15422a5451d889906e21c7c35287530471004e0dc88f7155d003e63a87db18ea003c1cf8635002623744e684b306a1004e4498908801f224461288dc801731d40078005000e0c4c63d800b0aa21124221831d0fb6004c00786a080272f4c42784fd07d60d4444489cd12ee245a007c30d0017002c007889118e9003e0058893017e112c2248443063a00140468a08801701d40038c75124e0c4c63d8bd3017e112c2248443000a003c1828c790892110c18e80050406052c0a986210026080c0a5873f18ea249c00580bf189e18840ab831b0ae2001413a830518f2112c21f831d07d61e1c33883dd010e247c055851700a5004e42783eb0cde1e1c0768c7c801f003c0098749009e30940b8870f0cca2c6409b4013862631ec5e9831d109e299c31083eb040a01ec444400f98ea00143508891184a313c493844b0886003c332804d0f6a19bc074400f8d420c4c07f400b8626001c0058c7b15c626dc24a874b0e1e31d2005c6ff18e9001e01b80070c6a0c7418d85c8800f01dc002808b006e18d4003800f002e1722003c037073e18d401e800b07d60d442ff800508aa118430388ad08be06d431a8089000e0014009828b0336298c1d481631171022634c8c7a8017001422f8c79000e004c01b86a10c6a0e7c0fe86b704b2192463d8c7100d21c2c25a89990e760b842598351178e31d44e689290016051c526403d800a18d41cf81c918e200f44948c74807b00dc31a803d1211015e2af85e4807b18d4002839f0392001c009819b18ea00f40fe86b70c9231ec03484b509f6083c388403d806e31d44498c710e76004c00386a10c6a0e7c1c381e707d603444e6800109862e1402b8ae3044e03e451485a90dfe04d401e4057806e18d45c286fb000231d44498013000e1a8463d858108fa0e744a3818f05a20d741a78c7915fa089c2bd8143031a28a42d487d307c500f657e8956802718d41cf8077000a31f422d878700ae31f403b8005013e00dc22d80d50c7e102c1cf85ed05ae31d43c380890c6a1cec494809b02ba07d401e864507ae0f7c1ed80a70896004c31040a7800a00f416180770bda1e1c31a870901c21a0c43883eb01a20acc44986fb14ee163405d834f0c961d7a04dc07718fa31d42f680050f0e116c31a8275142a18840e4809b000a01dc63e82750bda027c115889f08b60354204840d0c7e08540cd860701a229dc0e180cf0086098c171409b8c8a) (q (ReplayFast.packedGroup 6 0x2ce44f387b303722a6c063401198e601d439b807b074615c2007c01518f6122c00284fd0032003c4fd8c7304ea31ec0028c7302c6004a007cc75002a31ec245800f00ea001427e85e90032000c00b8893041a0294008812b016600d44008467139a137c21784868023006400a8c7b002e297c1068c750fb6249c245800509fa000c0fa8059059600e44b38ab901a60044031872f150626445e4880f174e29e41b7885f1042154a00bc01518f6006463a87db0916001427e84b30bd2000c03c801d12ce2ae400b8c75124e01d40028029012231ca00bc1f5059600ec00b815b008601a4033804518e615c40174045924e2f24198404398f6017454180c5054a13b42ad85250a56280c639403b98f60b2c245800509fa000c28d80390022036c03184170e5e26445418537176e0dbc05c85668073119c15881e6806b036c425401d98ea249c00a8c7b000a006403a8c790ab20bf431181f5005202446394015800e00d463c800318ea00743fb805f00722ae400a873f052d00e663e838d18ea17a400c80030072224c2d5807b011227344bb8734807331d400e803518f2000c49386710e7e0a5a00ecc75124e00d463c8075000a13f42f4801918e609d40b1855b003a0064639855b124e00143a0880d0a061aac0258a930cd9007601c803518f2001400c84fd132e000c4b38ab9003a001c63c80030002107407c8296807331f404f838d0dbe1e1c11588930e5e0adc23783c9128a01143968672803b31cc00180750e5e15c4102820d0102087400e89bc806b00d400c800509fa000c4d68bcd10820b042598005000631cc036872f04ea0e8c01d857d0db609142a58060806b001400c804f009231d44938039000a00640248205006a1ed201cc04d111e081437b8002806b026c001400f801e243418b400f8e7601d400284fd003217a4639827502c6156c007800509fa1cec495803118e6001c39d800509fa006455c833f18f600d44db83110a36135c2b88205144a28a405b4035800e0064002807518e6058c27e8ab90e760cfc13a8c7b0916004c49584b30bd2032c491802f0ae219cc00083a300f60b1c63a89cd04da1f6c447888d0b2a1df429d400f98fa027c3c3800f071a08ac397848f0a1e0adc47a8083151a07d2018c01918e6156c03a8163000a09d425985e918f201b436d8093009214c42b881a10ce60b0415482c911260cec02a8038805f31cc002816300061b04040804b1531000e018801900a631cc0018075011600bc01a872f01a231d44498783000231dc021872d18ed010e40784288063006403a800300a631cc04584b318ea31dc0238927005e00d43978949015e156c48f808702c617a403c8029007200c402188f70fb6123c29b81b90866015412987e2808f006400380750006014c639808b096631d4017803500ae023c63c8ab912921cbc05680af01a202c41618c77123e058c2f480510156081c04c822b00fa01c40328c7101a603044cb83ff0806011c4e68ab505ba204c37c4065800e01d42f4801900a612cc0558c7302c600bc0018099045601c403e8087123e02a401c808b006a015c0478c791572252439780ad015e03440588c770e7629cc19f83ff18f616dc3c7405398ee27ea017cc7718a6000c13a802f18e609e453c402f803212cc017880500a500be001827518e600bc63a4007803231dc003405d816a02f4541405998f21564311404f813a1fdc433401584ae2894214400d802a31ec15a830318ee003463988d9071d005600a8011002e0ad423340338f9a31da014c0991425007613a8b33166e0284369401998ea007463b8893003231e40678029068224c2014cc7718a61e0a00ec5e9003231e45e4806b00ea268c0198805093e31cc13a81630e9e31dc407801d01ca00a404281f48073021452740339346014c58a87b718ed00a607280c312c500765e48927101e1f6c0358c5300e601646398163008619dc10081ef10bd006606780cd18f61f6c5e4806b18ee203c49380d500ea314c039805d069e00cc03289b50d92276c2f4809500320ba40ad851709ba0aec0fa88370e9a213200cc07518ee203c6298bc900ca26d4364803313b617a404a892703fa033c02e834f00e603540668c7b0fb600a400e84630bd20d3c5e4806b02b6145c2ae8019054a07d4077833500b2013c426402980ea31dc4078c53179201944da86c90066276c2f480950f12033463d89270fb6033c0378c710b5a01ac245899100520a94157803905e204941f483bc80cb31dc6298795117500ce63b8c5313190076629806b0c460194035801d0c4600cc02c8c72807331c463d899100520abc152803881ab033c035806f09fa31c2039cc53101e01ac20380a50e821e52037cc77101e2f24629805d124e1f6c03585a700e61e544468b1100de03543a6407398ee1cec03940d583d21e5c38640cf98ee314c46a40cd935a03343fd8c7718a6249c19981a715762c4408b8429105624fa066c0cd18a631da066c06b18e609d44d68c7711aa203c19981a715760d04066834f127e058c49040cd935a2f240668c5318ed03365c88b1318ee23544b2879c8197224c3e140c18e4e31da00cc0f5003102ee396812b00ea025c05d856f18e902ee50e895280ef31cc0ae87f480a331dc00180770e9a31e4639827502c617a4262808b18a6268c02880990456) (ReplayFast.packedGroup 4 0x22dc11a86ef048a08f429f84930055004e0098c7300b631d2009c00f18f20064009801718f60c6400a8c770035005603a8c7d014e005200dc001000e287439689530ade31d200bc01718ee00041da8019001e31e403a8c7d012e17b404f8469197208a4019886e802f001c03a801918ee003c63c8001136e0bf4181830b18f6124463e801588d200f2009c00f18f2001c00080bb18ed004663e809f071a00640078c79000231f439885ed07c201ea007cc77000e179c000400b819631c2000c0d118ee00040058c710e7624ac338800318ea23ac44686f680170004638873b1256001403a8c73011600c432180028003000c002800f000631d4000820f0015003e26c864318f1002e46a86f68003006400a800f00ea008c00f8c750fb6249c00285e918e62a2c13a855b000231ec0028c730632156c13a84b302c2008c00f801b091613f4305857907de03240b5807f0a362004046848f050a02fc44985ad16921332000c0010016273400188930041002e03c854b0e6d000600a8c7b00320014639855b04ea003c27e85e90022297c407801518f600640028c730632156c03a8275001e008c00f8a8b02c231d43ed8927091613f42f48003112608344e2861b009a119c400846300020b4439f87b5058602fc63c84c10cae1aec471800b03f2))) (q (ReplayFast.packedGroup 2 0x1ec051807707ea009a006c005001200640078c79000200fc27e8049001a079a004cc77002600240168c74801331dc004892718e90026639800718ee1cb4629898d101e0004004800315fa2f2400c800f18f2009417e8075009a045c13c890318ea30bc3ed888d071615bc2d68c7d0de617b40da867f006e) (q (ReplayFast.packedGroup 1 0x600080070006149c6384003800627ec63b400380ea00646398c77001a31f463a800f18f21cb41c685ed0012066c0008003101e314c02087cd080e) (ReplayFast.packedGroup 0 0xa0004001800b0021))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88008000000000080002000000000080020008000000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88008000000000080002000000000080020008000000460000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88008000000000080002000000000080020008000000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 87, 101, 115, 157, 175, 219, 231, 235] 0x88008000000000080002000000000080020008000000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
