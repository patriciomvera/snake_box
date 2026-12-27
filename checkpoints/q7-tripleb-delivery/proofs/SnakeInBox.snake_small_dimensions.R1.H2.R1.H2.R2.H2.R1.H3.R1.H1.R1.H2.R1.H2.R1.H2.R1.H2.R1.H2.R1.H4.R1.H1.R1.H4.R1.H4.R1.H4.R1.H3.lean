import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x116a2b)) (.fork (leaf 0x1021c43786d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb9d6c236)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16e27c4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf0dda256)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c22844e891) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10a60d264)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc9d8c240)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1541a815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfedf63ea)) (leaf 0x10f1cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e27c4780f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe3dc037e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f63ac5d8ab)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11562326a)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 22 4 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da39471865)) (.fork (leaf 0xf21d439855) (leaf 0x12be50278))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4e89b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf8dea25a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023fc4087f)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10fe18268)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x620bc1682b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x103e003fe)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a22c448889) (leaf 0x1478de))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe95cb252)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb1d5c2b6)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x11c63126e)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11d88a)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x5d03a)) (.fork (leaf 0x1422644a889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf4de2258)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1922a444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x20238440861)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10d613266)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x106a0b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xcdd94242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x101dfc260)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe6dc6250)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c668cb)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11862926c)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da39462865)) (.fork (leaf 0xea1cc2a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc658523e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfbdf03de)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x19e2444788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12781e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x14227c4e89b)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13583a)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd55a3246)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844f899) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x107607262)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb5d64234)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x139842)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1d439853) (leaf 0x125e44274))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xbcd722e2)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x87)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12c828)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15224444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x12589a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xea1cc2a853)) (.fork (leaf 0x14e29451883) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1338b6)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2844f88f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xffdf83ee)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1288a0)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3946a8c5)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x116e2626c)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3a472865)) (.fork (leaf 0xfa1d439835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc4581300)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d81b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfadee25c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3ac678af)) (.fork (leaf 0x15a2744680d) (leaf 0x145683286))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe05b924c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be33c4f88f)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23a473869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x123816)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4e891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x105e04262)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x148860))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xeb5cf252)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11a804)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11e635270)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x79072)) (.fork (leaf 0x1b22844c889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12d8aa)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1121ed)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b324a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61cc35863)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10e615266)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x122814)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x102dfe3fa)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x16224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac728e3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11a62d26e)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ea1d432835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xc7d8830e)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12f82e)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e27c4788b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe2dbe37a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3945a8a5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x104169) (leaf 0x11462126a)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63ac718cb)) (.fork (leaf 0x20220430841) (leaf 0x141852))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x124818)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbe15c27847)) (.fork (leaf 0x1822844e899) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x10960b264)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeedd63aa)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb7d68236)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12263d272)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021c437851) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbbd702de)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x85)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf1ddc256)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd9dac248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844e821) (leaf 0x2bb))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10ae0e264)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcad8e240)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xff5f73ec)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe45c1380)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba354668c5)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13683c)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1d439865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12e82c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3ac738af)) (.fork (leaf 0x19a2744888d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdfdb824c)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba3344e88d)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x110619430)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x104a07) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd259d338)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1318b2)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16626c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb2d5e2ba)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1388c0)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbfd782ee)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x6a054)) (.fork (leaf 0x1b22644a889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf5de4258)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3945686d)) (.fork (leaf 0x13623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdcdb224a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xea1cc32863)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10de14266)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e434839) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xced96242)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1422741081d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1025fd3f8)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe75c7250)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b235c6a8d3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13783e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xea1942a835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc758723e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x19222424809)) (.fork (leaf 0x1ba2844e88d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfcdf225c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023c4748b1)) (.fork (leaf 0x19e27c4888f) (leaf 0x144858))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe25bd24e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17e2ec4f89b)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x113e2026a)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63bc758cb)) (.fork (leaf 0x2022043e841) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd5da4346)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba15426845)) (.fork (leaf 0x1822844f891) (leaf 0x1578fe))) (.fork (.fork (leaf 0x103163) (leaf 0x1328b4)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2744c895) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee5d5254)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb6d66234)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12163b272)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc31833) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbdd742e6)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf3de0258)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdbdb024a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xee1cc2b853)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10ce12266)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee19c2b837) (leaf 0x13f84e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x121892)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4781f) (leaf 0x152874))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x130830)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x11518f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe65c5250)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de39c678c7)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11762744c)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3b472865)) (.fork (leaf 0xea1cc32835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11f80e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d88b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfb5ef3dc)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de39c5786f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x17e2dc4f897)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x111e1c268)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3785f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd45a1246)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844f89d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x106605262)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2644a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12a8a4)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb4d62234)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11f637270)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf7de825a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15a2744688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12681c)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023e440879)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x134838)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd0d9a244)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xea1941a825)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x154878))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1035ff3fc)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16228448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x129822)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb0d5a2b2)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x11b62f26e)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21dc39837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x120810)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfe5f525e)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe35bf37c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c5b8a7)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x114e2226a)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd7da8248)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xa213c2684b)) (.fork (leaf 0x1422744c821) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x109e0c264)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1aa2744a815) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12b8a6)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb8d6a236)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x10616f) (leaf 0x12363f272)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021c437869) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xba56d236)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf15db256)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd95ab248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14227448821) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10a60d418)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3a473867)) (.fork (leaf 0xee1cc33857) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb212422809) (leaf 0xca58d240)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xff5f725e)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe45c124e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc5d8b3)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x115623444)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21d439835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc357f23c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d81b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf95eb25a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15a2744888d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdf5b736c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x17a2b44e88d)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x110619268)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23a4738a9)) (.fork (leaf 0x102a03) (leaf 0x140850))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xd1d9c336)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x131832)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe9dcc252)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb255d2b8)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x138840)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x128649276))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbf57723a)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x6704e)) (.fork (leaf 0x1722644a889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xf55e3258)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da394668ad)) (.fork (leaf 0x11e23445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdc5b1360)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd219c32863)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x10d613424)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43b869) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xce595242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1025fd260)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe6dc638a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac668cb)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x118e2a26c)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da39452865)) (.fork (leaf 0x1ea1d439835) (leaf 0x13065927a))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xc6d8623e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x15222414809)) (.fork (leaf 0x1422744a88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfc5f13e0)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023c4748d1)) (.fork (leaf 0x15e27c4888f) (leaf 0x146685508))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12789e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x17a2ec4e89b)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11361f26a)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63b47586b)) (.fork (leaf 0x2022043f841) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd5da4246)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f899) (leaf 0x15787e))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10760740c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149862))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xeddd4254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb6565234)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x1398c2)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d639c728e3)) (.fork (leaf 0xee1cc31853) (leaf 0x126645274))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x4f01e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12c8a8)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdb5af24a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbe16c2b853)) (.fork (leaf 0x15629c51883) (leaf 0x63e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10c611266)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc2b837) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x121812)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1be2844f88f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1005f93f0)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11018f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1be35c678c7)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11762726c)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xea1cc32855) (leaf 0x13d84a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc4d82302)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfb5ef25c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2744680d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe05b9370)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba3544e895)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x123896)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844f89d) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x105e04406)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2644a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12a824)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb4561234)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11ee36270)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf75e725a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdd5b3364)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023c440871)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x10e615428)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x122894)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1035ff260)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a224446889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe7dc838e)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac738e3)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11ae2e26e)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc39857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x105147) (leaf 0xc8589310)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xda1341680d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12f8ae)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63d479873)) (.fork (leaf 0x19e27c4788b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c578a7)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x114621440)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63ac7186b)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x124898)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844e899) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10960b414)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12b826)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb8569236)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x10116f) (leaf 0x122e3e272)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x202384688a1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x7)) (.fork (leaf 0x16e27c4b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf25dd256)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12581a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba16c2a853)) (.fork (leaf 0x1c22844e821) (leaf 0x2bd))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10ae0e41a)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d239c53867)) (.fork (leaf 0xee1cc2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xcb58f240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xffdf825e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x128820)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da394668c5)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1368bc)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1d439855) (leaf 0x12d653278))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc3d802fe)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12e8ac)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdfdb836e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x17e2bc4f88f)) (leaf 0x1111a5)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x110e1a268)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd2d9e33a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e899) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x105603262)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xeadce252)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb355f2bc)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x11de34270)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc05792f0)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x72064)) (.fork (leaf 0x1722844c889) (leaf 0x14c868))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12d82a)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x19623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdcdb2362)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xee1cc33863)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x10de14426)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcf597242)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x14227c1081f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x102dfe260)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224446889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe75c738c)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c728e3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x1378be)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ea1d432855) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc758730c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2844e81d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfcdf23e2)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023c4688b1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe2dbe24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da394568a5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x102169) (leaf 0x113e2043e)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x20220438841) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd65a5348)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda19426845)) (.fork (leaf 0x1c22844f891) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xee5d53a8)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11b806)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x121e3c272)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x13b846))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11d80a)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x5702e)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xf45e1258)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdbdb035e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xf61cc2d853)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x10ce12422)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcd593242)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2844f81f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1308b0)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c6b8c7)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x117e2826c)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da394628a5)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11f88e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x12222408809)) (.fork (leaf 0x1422744d895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfbdf025c)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x2023c4768d1)) (.fork (leaf 0x10f18d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe0dba372)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1be35c4f897)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x111e1c436)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd4da2246)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4e821) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x112a23)) (.fork (leaf 0x16a2744a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xecdd2254)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb5563234)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11fe38270)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c71863)) (.fork (leaf 0xf21d439865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11e88c)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d88b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf85e925a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdedb624c)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023f44087d)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c72869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd159b244)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x103e00260)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a228448889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1298a2)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb155b2b4)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11be3026e)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc39857) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x120890)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150870))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfedf625e)) (leaf 0x394368670cc1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe3dc024e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1622bc568ab)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x114e22442)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f63ac5586b)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd85a9248)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844e891) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x109e0c416)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ae2644b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf05d9256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb956b236)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x10c16f) (leaf 0x13a844)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 22 4 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d267738b009e8f3b9c57f4ed99db22ba27a2ced915cd3d0e76c8ae49e833b645714f3f9db22b8279ecefd15b13cee7728a829e733b945404f379dca29fa79acee514f93cce7788a609dd73bac5284f319dd6293a776ceed14853b867768a409def28cc77b8ee114493cbe77b8a209e5b24142d24f2b92121322794c909098d3c9e48284ac9e4b241c11c4f2384461c0c48b4f218e26212278fc90b00fe0d2c0654f1d86520c6278dc2c51d653c662d686209e2f08d41464f158c4e166c3054f138aea15dc4924f118dfa216c3954f0f9bba3aca786c0cf12153c2e6078c111e131c5411b89129e0f2fc47608bf29e0b058c4874daf9216032c6d780d09e072294451890f0086244a6d8c2771b6209fa780c90d0c16268c3044eff9146214a76eca5914b63b5e27e806f12293b6656e8ebf15bd3b9e57d8afd1dc716e408a890e9dbf2bac4ad8aec9db72c247638b0a9dd314a44884efb95922b1c4aa8a9c9deb2ac405f8ab29dfb3bf45618ab115663bbc77e8ef31dca2b0c77a8a7315062a5477e8ee51de22b0c77a8ac515522aac54e8a9115023bec5384eef950e254c5444ef595662ac4534894714d53bf677e8ef51dca2a147798a771dde299c7758a571dd23b6c76f8ee31dce3b6476b8d891b0e279a76bced713e93b6676c8a029dcf3b9c5064ee39dc6286a76fcedf14553b6e76d8a3a9dd33ba45244ef59dca3bcc7788eeb1dda2a6454d8a8715122a0c5398a7514d229ac5318a5114863bd47708edd1446289450f8a131c6e284277aca33145a28bc0608ef49dfb3b947798ef1155a2abc54e8ef9152a2a0c53a8efb94c2296449f8a5a9df32a74543894f15113bde77b8a0f1d76284277bcedd14253bd62a8890a9dcb29e47628a7a9de73bc47778a649de33bc47798ee51dc23b7451a8a37145e288c5128a1f142638d45084ef39dda2912778ceeb14a53bbe7778eed1dd2291a777ceeb14a93bb651e8ec3147d3bae5258ebd14993ba676d8ee514713b6e76f8edb14513b7e7718edf14313b8e7738ee314153b9e7738ee91b0e36144f24ee99dae27ca773ced914013b9676d8ee1144d3b6e76f8edb142d3b7e7718edf14113b8e7718ee51b0a360c4f14ee59dae27c2771ced913fd3b8676d8edd14293b6e76f8edb140d3b7e76f8ee11b0636044f04ee19dae27ba76fced913f93b7676d8a051dba3b7c6bf8d7d13b93b7e76b89ea9dbb3b644fc4edb9db63b746c08d7f13bd3b7676b89ec9db727ec76cc90713ed3b5e48189e89dab00244d0800a9da700244cf800a9da300244ce800a9d9f00244cd800a9d9b00244c8800a9d9700244b9800a9d93001449a80069d8f001449980069d8b001449880069d87001449780069d83000449680029d7f000449580029d7b000449480029d77000449380029d73242448289209d6f241c481891e9d6b2414484891c9d67240c483891a9d6324040054eaf91fe002a756c8fd00153aae45b800a9d5322d40054ea79166002a752c8b100153a8e457800a9d43201c0054e9f900a002a74ec80300153a6e39480069d331c9c0034e978e4a001a74ac723000d3a4e39080069d231c7c0034e8f8e3a001a746c71b000d3a2e38c80069d131c5c0034e878dde000a742c6ed00053a0e37580029d031ba40014e7f8dce000a73ec6e3001539ee370800a9cf31b7c0054e778dba002a73ac6db001539ce2e680069ce3172c0034e6f8b92001a736c5c7000d39ae2e280069cd3170c0034e678b82001a732c5bf000d398e2c680029cc3162c0014e5f8b12000a72ec519000d396e28b80069cb314540034e578a26001a72ac511000d394e28780069ca313940014e4f89c6000a726c4e1000d392e26f80069c9313740034e4789b6001a722c4d9000d390e26b80069c8313540034e3f89a6001a71ec4d1000d38ee26780069c73125c0014e37892a000a71ac493000538ce0038491000938c6003848f000938be003848d000938b6003848b000938ae0038489000938a600384870009389e00184850001389600184830001388e001848100013886001847f0001387e001847d00013876001847b0001386e00484790015386600484770015385e00484750015385600484730015384e23780089c2311b40044e0f88d60022706c4690011382e22a80089c13114c0044e07880a0022702c4030011380e20080089c030d5c0044dff86aa00226fec353001137ee12280049bf3090c0024df7848200126fac23f000937ce11e80049be3085c0004def842a00026f6c213000137ae10880009bd308340044de7823a00126f2c11b0009378e08c80049bc3045c0024ddf81e600026eec0f10001376e07780009bb303b40004dd781d600026eac0e90001374e04a80049ba3024c0024dcf812200126e6c08f0009372e04680049b93022c0024dc7811200126e2c0870009370e04280049b83020c0024dbf80ba00026dec05b000136ee02c80009b73015c0004db780aa00026dac053000136ce02780049b6301340024daf809600126d6c02d000136ae01580009b5300a40004da7804e00026d2c0250001368e0028023000d36860028021000d367e002801f000d3676002801d000d366e002801b000d36660028019000d365e00080170005365600080150005364e00080130005364600080110005363e000800f00053636000800d0005) (ReplayFast.packedGroup 6 0x178475a4f9f82063e7c4864edb9bbe37c47594edf92163c344a280d2a197432c76f8edb1dce3d1457c8ed91e763ce477e8ef11de63b9456c8ac715b62a1c77c8f3d15122b242978a5a9e7b298453a8f3d15122a1c5648ac714d229ac05d854712153cf65418a7115022a5c5548ef5157d3ce679c8a911e7a3bec5524f3b9e7a3bec79d8aa915823bf456d4edfa17a2c8a865cb37166a432c5928edf164d432e7a28af51e9a3d54776d0bd16413d167a28eed1dd62b048658f3b15553bb656b8eeb15762ac45598ad51592255c5634eeba1962a9c5528ef9219f3cdc54650cb9e6e3ce45494f379e6e432c8678eeb1dda433477b50cf9dba297a865d0b914dd433686690cb121628b42618a2ea19b244c86690cb121628bc2608a2ca19b243c51780491459432e516903d145d43265f18ecb17c9431e60e8ec9183d4316615825518594306860890b19c20d3c66f50c199be3fac67050c3a186430448b8d2f112a34c2861c90d1a5e0f8469850c19a5e0f746984fc79f8e353c8398d4c9f8f245c7e38d4f20fa35327e3cfc712313cce6b58ed31ad942fe6b98ed51ae93cee79c8a971e7642e47798a729e733ce485f8edd1e6542fe85c8a70a17b2c5c48885f1163142ee5ce81ef173d42e6534808114d542de5638ac90b0615f475c50b598ba31c46398c6318ca315c4c28c4ca167019c02f50b1893a14ea857ceb9215b3b1475b50ab89461832854c5ad0c3d4296760824f2149428e3bf90a2a14f22744428880a14b087410c502386660ca4811853ea1471e1475c50a19116220284fc51f093a126284ec91712261bfc41f8e8f1d321db284dcee3010219f40e150998e5e425e4448880a12b244c48788a91f2e42543879092a12b417c3b550939f2e3ad2848c73d06313936487861d2116393475c508f922e20ec4e4883ca11b1e7c48a508b921e40fc733861ca1130ac41558eb6a10f243c36985b1207d42166f0908380ee3ada840ccb5196e402c3f289149e370b0478d507f9b8237140db507d885e41ee8398916a0f3105c48c4df785da37dc1785077902a205c75a50758c0e2432839c8c708662462838c90b0aba394c837c5691d7141b613f8db1122e0e2c1c18dfb1bca3ada835c941037541a64868125121a03fc0b88140a0cf074c07f81bca0cb00dc48650638222070a830c18d00bd417e39c873b1d69417604e890aa07b40f4022890ea0b70dc41b78eb2a0b33fac4855057922a1e944e487a69ca7242c2ae8e530ab141563d08914a0a710ac1af841ca0a320dc48b504f83a6072a6f0c1c303923784826c1d51d6d412e2bf85811249412642e885910ae216c75c85790af62492823cd1710be3462822c7e10fce3ae2821cf611f4941063f087df0fce3ae431b8924a07f18644874fd7856a3f5a81ec047098a244a81dcb9d03c22e7a81cc5850b0e249281bc4f10a7540d64338863124940ce6aa844f1aad40c62d98eb4a0572444358902a9f8f35346a78fc711962452817c6910d1a2492816c621134e187a815c9110b9e14843648fbea053257c0b4502790c221944925025903a206c75a502389ee2452810c2911225407e5a98b68a03b2e740ec8b9ea03726a42b150199222173c35450178f52245280ac35b1fd1404e3888eb49f6b21344e688509cc339847da50118b2e163a807c5b31091403669f8ecf1a81402e65a82fd196d402668b8d1910d621b475c5007856a1052802c2b5082d400e4e188c0a0030c6c4c383169fff174c4404ffd990e32727fdcce91d9a33aa7f7cd591fdd3fe64058415085a245a7fbc2c3062d3fd61b484109fe7262420c4ff186be104a7e2cfc51ac53fbe7e28d609fdb216442b89249fd71ffc1a689129fd310ac20d4fe7883625ac2084fe39fc6157a7f2c6b10a4214f27f1c9a70ac13f86487839d073205a27efc90d0d62176c7eec90d0c0e39b43024fdb867e244a7ecc51d09cd3f5e21584149fab167475c4fd388623f460c784169f9f19242c74fcd8862105a7e5c6290c5a24927e4cd17074e34627e3cd4d086e353a7e2cd5d1da2357a7e1c98f063d3ef67de890a9f83242c25f8fba9f7f270c3544fbd8ab226c42ad4fbb92161b2429085589f73262c18c4fb791f224427dace5f0c093ece0b6890e9f6318644df861a9f5f1c343b54fad973a076c5cf4fab92261db44e8876a9f5323dc4884f819f0224527d3c9131f4a25ec1484fa5852a244a7d1ced108ad3e861a289129f3f041c2d189169f37243435885db1f353e7620a89189f372434253888f0c093e6612682471d653e5e48785b30c313e5675f85950bae163a7c9c2fb05f23ada7c8c167121d3e3e3b789cd0ee53e363bd87791d713e2e489873d11461daa7c4c3691f0f11142084f7f8fa23dfa7c2c33106323e0e16682cf1d653e0674987a51eff1f5475c4f7d888a01e40e14f7b921e188c4dd861c9ef3111c03e81c29eef25bc3304f7591b2232420c4f73888e10427b8c6ff10b620e27b7c7910f2a3ad27b6c4111ed70b2c1648eb29ed31dc44894e93922a1e8474987a49ecf0aec15b8eb29ecb094478e4f63857e0af47594f6185360a8475b4f5f9af6362a783cf0717f93d767838bfa9eb73c1c5fc4f599e0e2fda7abcf0717e93b6e76d8b149eab3b6c5894f539db62c427a8cedb161d3d3e76d8b0c9dcf3b9c5834f4d9dce2c127a5cee71605)) (q (ReplayFast.packedGroup 6 0x34228efccfb1a0d47766688f30a3b732cc66251d9996233128ebccb3198547566588cc2a3a7321c64f51d1991232728e7cc5f18e947366308c74a397318463b51c99e823122783cbc11e0d471e5e18f06a38b2e6c5d651c397322eb28e0cb9b175d46fe5b88b849e8b2dcc5c350cba1962d827a1d0cb16bd3cde55b8f4e9e9b3d3479b8a8e9e9b2a2c5514f5f9aca3d7a7aacd651ad146f68de8b489ddb46f45a350cba37a432c5a54f519ea22cba8ded1bd1dda3d547a68f431e8a2bda8decf51166546ee7a88b309ebf359c7af4fc59ab63f127e3cd4b1f8d43f66a490fca01b34b480651b99a564032770cd291dc143066938ee09e6333747984edd99b63b727fdccd91ff643046714ffb9ff633b28dbcca3236b323c8d9cc7d2363319c875cc511e17431461d4f41981a3d027a4cc0b1e913d2e6048f4aa18f30147a950c59eae43148638c031e16304a863d0c7184143168628c2e9e0f2f4c7834f5d97a23d727adcbcf1eb543265e58f589eaf46bc7ab90c9179243ac5ec50c9a1922f9a8d7cbb3235b2e848d5cb8b23532ddc866cb671e5f2d4479fcb3d1e8f42f45944f4f959a42e285ed0c3217a3d3c7a38aef15963cfa85ed0bd1635430e55a8f3395162a7a79aca1f1e6942fe50e8f349ebf3d7c85f8f331ae142fe85f8d789ebf3d7c8618f331add430e85f8d76a01b403469e90c31a6940368068d449dc33b8469d90c31a653b868068d429e633cc48608ce69e633fec6784edd9dba43046724edd9ff633ba7a0cf411dba3c2c60d4edda18e30a27a0d0c5186d3d267a48f411e1630627a0d0c7184d3d268628c349e973d2c7a48f0b182d3d268638c249e9743146194f539ea63d2c7858c149e97431c6114f53a18a30c2783cf071ea643ac5f04f53a1922fba7aecf5d1ea643ac5ef4f53a1922fb27adcf5b1ea643ac5ee4f53a1922faa7accf591ea643ac5ed4f53a1922fa27a8cf511ea63d0c5798f4a9ea342f458f50b9a1723d447a48f4115e142e685e8b1c9e6b3cd485c8edd1e623b8479790cc9fd73fac1a7890aa13f3be482f8eb50976427a820c7e520813e8639b872f1f420c5a7b6c91908863db28d3cebf025a043407a50e5996a32dc84090e4a34b3af427684e6a153243c31390a8a3473af4031805ea0b30c741a39058a3430cc481150ab921a18ac85550679d7a026403c805ea0d7074c07f906b20cd3f5e7eb8918a33f3aec84f50119d7e4042824cebd00fa017a830cebd20c1413e084904ea097215c42c904b2091467676687dd101141763fe87fb20ba0c7a81bc525206d3f6675e8fd89dff08c411582331dfe244a78acf151219466e77286d49e233b247884f899f1224628ccc53d1356150a8cbc90d027a256409f5195923210644c784149cc339844864fbf9f7e24428c9cec5012d464630e890ea31f106448c518d882224628c5c41b1231462676586e4a30f187c48751858c42243a8c1c60d1219460616b8914a2ff3b04378517d9d9e22e28bdc839122d3b4676888f0a2f33b2439551778ed6244a769ced308cd45d6762851aa2e71e9c48a51718f4624528b7cee3121216ea8b6cec1043145ae3d28914a2d33b344044f8f9f1e244a8b3c775122545963b68912a2c71dbc48951618706245a8afcebf01e9457616c8914a2b70b6c48a515985ba24528abcebd00bd455675d802ea2a70e2c48b51518702245a8a7c387122d45361c28916a2970e2448b51499d8e047a8a3cecf080d45160b2890ea287050c4865141827a243289fcec300a144f609c890ca27704fc48651398282243289bcebf0b1d44d6765820ea2670a3c48951319076245a897c83d122d44b6301890ca257182c48651298c0a2432893c83f122d449614b8912a2470a3448951219182246288fc835122d4476066890aa237032c48551198826246288bc55f1215445675e84e6a227158c48551118ab2242a777c56112153bae2ad890aa19f1aa448850fb8aba242a76aced508e13cb64868917020a399472f8f2ca0e7245c449907320a13d0e7a190fb15a23bec5638ac915a615bc5598ab71542433c5438ee9151143ee87d8eeb15662ac47778eeb156243ec88890cf15462a2c79a90b91dba3cc477090cd1e5e287449c8a1e9ddf2a745508eef219d4446543809f1511443e09d890ca21b029c0528eb2a2171abc27d853e9fcb129c7f25109921e04240b88fb2a20f2d343178b4ea20b0acc7c982dea2070d8c7595101921e189c78c50ff8fba1f8c4924db392260a3414882271b663ada866d0cd14613bae7758aba9f8f3f1c6a950fd9f8e354287dceeb15793b7676e8a5ca17342e453650f980fe08040e150f79a6e229c69c50f598c60a8c63250b39d7a0aec85950f3973a1a2c5cf50f1996a1f5c65b50ef8c7a061c75c90ed9d923ada875cbd71dca2f52874cba917562e745cf8b9112e22e22873cc630efa3192872c7df1249438e18b894d0641438613f893704f5437e81e84c3121543760b5890ea1b70acc18e50d9863a25fc18b50d7922e087c21a8382a1ab1f4c3e78924a1a71e4c3cb8f879f0e2462868c1d103953bde192833d06413cf61f6812507953be62eb85dd1d693b964888ee504121b344874ee58da2242a779c50d0ab13f9e7f389189de3243c2db903e9dfb0a4c4894f398bda17bc75a4f3b922e0d7c1e683829db33aec24c4ee78bd2) (ReplayFast.packedGroup 6 0x3d841149124a67b244c87a8c70a67743d463653398e5a1cc475a50cb88c2246447b8910a0831cbc4404ea99d524102997c25106623ee67dc831aa66f1be48284f439e6a3d0c99b8b39266a4cbc86553379dda432a99ad2e3164942fe679881f19e93cd65758f9f15d94cce9998f35095242fa999c90d217e00e479a533199ae4c0466a532f9ea246f2944d28912294cb68838b26a6570f3c994c101221d3a3e7478850a64f08d419f82f4a55b4ab448753259d6a40942da8f94a647243475a8ef90b2a4ac2990c03122a938de71b8e3522214c7e88b8e3d22214c762b5856d12494c6e48585670a02444a98cc9151e4613ec82a53179356405a98ace971d2245c2989c90b1d7212d483853119226243c45484bf1dce4902987c90b0ace140488b530d87d20f2a985c5071fb14c263898854a60f15ac35a8542a60b244c45484bf22ed4c0e116916ca6030cdc3f88914a5ff00cc8aa4fbd921614347de4fb19f62243a8abc07122ad3a3e7478848a5fb15cc2b88924a5f7096497cc33f21c54bde64192ab993632b495552f58a1a1a02979c2a51d6d4bc63138eb89f9334448f492a31a3a347c7e48d0b1a194bbe379917ea5db2d340be8b4ea173441c59d91b49df732546548cba9e9b3d3477d90b8a5d73a9c49252e998da4b9e6208c56a5cb2d3431f8b4ea5c72d340bc8b4ea5c332d41868cb6a5bf243c2d688511ce2461296ecd011a194b6e48592d980fe446a964d2c9121d4b1e4878ef10b6e4b1a96bcb4d0c7a2d3a96ad2c7207d4b4e5ba8b7ca5a310b420e5045996a411465b4e59a02e396482a51639226458c4e58f68a59f165475a52cd991a3252965cb4d0c6a2d3a964c5b7114a3bc4963ce3f23094b164898feb06863e3c25a890aa557476c8ff91dd199a477c76e92aaa587020417652bf8d064afa960d07721314afe3448924a57b32b465f515780c2455a726ce2d1c52390472652bb868a242a95ccbff24ca300295bc04124354ad6117916ca5670cb418c52b1a252391489552af910a22344925297a52e244a956c8a51de14aae8f18cf925464aa668192a79a1e3472952c34521c54a8e8dc90c11f8a43f47aa8fef1ebd4a863438eb8a53f0c744c08318a53b1a0c86a529b96fa2e4294bd29713964a6648984b711523da294bc913096e22a48b1529589e64452949c90b0ff6242c28684bf22214a462779114a51f41447379126a51b444c4d790faa51712942b48540a5133dfc75c86fb22e54a1e48b8889101648aa942c90b0ace140c88b528388624462940c3cf1e7949fe48a870111ae415293ec7ed094e49ee27d86b70a7541ce48b87010b4241ca93cc9151d723dfc27c9172a0f710e483d5277a1f249d47718848a4eb113408990f8a4e7392c723853ca4e31e243c38924a4df159c27a853ea457245c911922aa4db492417650238662159c811526b8d5a4062934c4472319499e05080a31d65499679182211229498e1e8803704ed49860e3895f0391497e05080a3241d497675a924f1db1496e0cc81972401496648c84471fcd495e48c84471fa54956461891920fa063c83c5253893e3b62928c1d302123e42927c5e30bbe3ad2926c1291d65492e825922309464662924c08100fe4442923c343013a0c8a922c6bf0d9e3fb2921ce5321f6392c9115241a2ee458c7458e4ca47f17642ea8eb4a47b17cc2fe9050a477128476c523981f2043c8af5061858a0284830523781f204848af523584f225dc13e523383aa01dc0e352318baa4042917c4f70ace14fa916ceb91f1a1c248b3522b922e449c89786fd2453167c75c5227a25e3a548285225901e204475a522390b6217475c5221921a05d490fc035232d3e460e58949039940a648790291f21440e1b09102a43b07ec1018922a1af245c08083db043e435c4c99150a43700c4051812322a9405680a89189bab375c6ea918c9fa73f4c48c52199232111c8c692178332065c7595215923210b40c99118a42700cc9035211821a457a907c36d06d63aca906c90d07b60404905d13d12c2443a904c17102ea3ada903c21f07b609da830c07d00c64182902c90d03e603e488752038a564452900c25d04be3aca743c70d22fd3a067408e87109147fe65f8cc1201632a46458c94a3fb324465551fb992232928fccc6918fd47de8628c52a3eb30f462950c7987a31628d5d1ab218d432686490c6a19b2e8c5da51ad97462eea8d7cf2f17193d665bc8b8c9eaf2de45c94f3f9e7e2da285ed0bd16893d4e5958b44a36742f459f51b596562cfa8dbd1b1236e32e28d8d1b1236a329a8d8d1b12366324a8d8d0eb23623202875cf0b21d631aa785d0c51e163152862d0c523563d4c7ab8c06a18b431461f51aba3563d648d78bcca35746ac8d68bb6a35746a48d58ba4a3533cbc8d48b8e9e5f3cbc8668b7a9e5f3cfc7978b6a9e7f3d1c79f8b549e8f42f47a38b40a17b3d3c85e8b2c9f33363c6c68ebb007e3e6401750af85621e0c3c582ab215d43be31a818121dd3f3e2ef88111d7e16cc2cc8fcea3e7200426651f191de169a8f7c8fb0dad47b647d85bca3d723ec2654fc7841604d2799c4510475430e23283b89e6f118c1db4f4d9e9a3cda85ccf4d156e42e48618ace9e9f3d347a78f33157140368068fc6a37346e47e351e99a2a348a8f3cd131a45479668a8d20a3c7344c69051e199f6))) (q (q (ReplayFast.packedGroup 6 0x248aa1bc329064150d648786d31de14d2627b85670a814d3648b88c324464d349d4859d269150ce68d8ee09f7b242c3fd8fbca33f3be48cf5431973a07ac5cf4f4b98da43d49c75371923210b48c751c1919e3b428e2d1c523822e745cf8b9512e22e2272ac53d1caa14ea7dfcfbf08c22462921cd911b2e3c6c115833f05d94d3e4858ab1269e3d32922c90b248a490a8eed1dd26e13cc679893709eb73d6c7a54eed9dda2d6a8f0d1bd16b94dc69b891e09e834dc46824f499e924ae47a08c4aa85f3d2462353739e9231127fdcffb26e53b766678edca85b402c48a90450c7618dc872542b914a0fcc487542983ee1ae4486522da45a244aa13cfb51226214442688ad1e120a32a06ce2b28194c0e6ca9302a79f388c9e74ea99ce23aa29a6d34d122d50663f69418a7bb38949ee4f238df23c8a9bec3d126f942fe48886c9217d4d867159360a58b0cfc96254258a421afc2b590faa4d749ac48852698c9a24643279268a62b192c2799202a473048491c4fe990322464405881f1fd2245a7b8cf71122d4dae39a936aa64b389c9925321807a4c829e0c4b927814c5e3c190890f164a8a9b1d36312293ece7d9890e9d2f3a4448a8e97262e4c52a11c35d058208c485254218c9216542ea9136a0fb118483e88bb20f13d4e8dd8f52a83f0f641ea8922a83b246482d9118a83313eca0c541ba0b645b2a0cc70111ae1eaaa0bcccd1db9505682f8912a82712fc81f5411921e2294845540da81a245a981d20f2605503e25384a904ed5036911859f22f5502e486849d26f550262cc9136a80f206448c536b89724daaa02ce8f1d714f7671087910e224f72a01d34104fd4c46487891326224c127ecc4f11fb14c463869310a8031c2c9648eb8a7ff4c9475a53fd86ca0d9c75953d1a7a2245a9fdc49b1db14c967118e1f0c8a4c928efd1dd23bd4c8604d812326414fe69ed93df12454fde7a38f3f203e4b8c59c50dfa1be13044874dc19b8237140dc53f599764fce9b98cc91ff54fc66d08d99209a01cc93053ef969a05fc5a753ed81b615bc48553eb9b9a374c0dc4dc99b92373c0dc53e98a7e268c2a052f18c564bc29f3c6530ca23ad29f2ce711d714f8e5648ac701b64d4448553e18d8a242a9efcc63055e31929eed0770df245fa9edcc65055a318a9eccc63130a31929ebc74d1871463e48c9119131a463a7c5c9130e263e2a9eac90d228624ec89c53d38c8e142c9484f2191463c829e8c5a1111641429e7cf6f2529372e0da8dcb03754f365c88ba6a68b24342539344a7974304954d371255142d685a933ca09b074c82653c9923211140c79194a0a70ad42239052a78f488c4284efd92263bf44bc90209fc73f8c48553c5897a17449e1c49d1db14f062e8919ea77f09ec4ba8278a77b060c0c28922a77732fc68e8ccd1a1e3b749dcd3711a054ede4ba915aa76b13dc75c53b3a236252c88e53b19f3e447a9d7c4f10df23ad29d1d3a3122d4eb642989bb10994eae03f82f0a753245c461880d27454e9e35784fb0a754e7648683d127394e967618eb6a74745ec4db9126a7431f9c911939f9d860c1c75b539d806e443a791cf231e754e6e388917ea28f217c8a353998396250c0e3539781f24e560f981b4a72701fc88e53919e1a370c88d538f989a244c6368c6f21ce30e48fa538d806e0f5c13b538b8fda4c0448a82b306414e265a68b4f0302061c75b538786964e1603f82eca0df159c8375383843e0f3413b4de3a21e378c8a05381921643ec4d68eeea6ff12fc87d537d921a0f3448b85a1112a44a29bdc90d0b42222c8944ff1923210ac7f850df8092437c48953798a4614fa91dc52d0bb212ec91d52f788624602951cec71d713f2677490cea1ef245498b9170a6974d2c87b8fc8a697245c87b8d1123d24d2c95150bf8a42433a998d0f7266242fc6398c8518da4bda7a8cf351676243c4868b2725c63d445a18b56a55743dc99890bf25554dde87b92a2a3bb4cc48ee4ffba6623fea8ddcf352375432695c90c8a18b3cd495c9333218a31627a5d2b91e953d2695c8f48a3934ae48e44eed9e6a3bb29bacf351ea142f69998f35217946f679a91bc9e173cd495c93331e1546ae99992b91e6a46aa8fbd3331e6a4ae48fb51af9e6a4ccc8d751a99e6a4ccc8d451b1a6664ae479a91b0a1d74ccc79a92b921d631fa8d9d3331e6a46ca79fcf3526663cfa7a3cf3526663d1a7a7cf3526663d3a7a6cf3526663d32797cf3526663cbc5c951bf9e8646fa7a2cf431e8946e687b91b8a01b43dc8064ee1a1ee3b82860d0f72181478685f91e0a3bf42fc8ef4edda6623b72798d33119a63cc29b9d0bf19ed4dc685f8cf8a6df14942938eb4a6db044c0e5536b8a3e17a49295369a03a2ea29b3c883110e24929b0c90b1c5a12cc83850ab921a42ac251862b26c14d9675c92230e12213a9b1d171138a45aa8c1c90d23064d864db90749f6745144b18fb2a6bf243401b81f324194d7663190af18c94d6e48984bf115645da9accee50da607229abc3010612248a9aac24f04a63aca9a9c90f122622a47269298a1b70cb486d4fd19232111c7e85351959215bc563534f950e148c5444efb922a32348058efaa69b2034911912ea697411c68e53498dfe3ae29a3c90d093a4d1635b9128a6874ccc79a8f47203e3cfc8838b3aa6830a7414f8922a67f) (ReplayFast.packedGroup 6 0x1b14837901ba036445aabfd0250b6a2122abec9130ff612ec8bb518b9232107c21d918aaaf73afc7c1557991d2202c3898852aaef24648c5896d223155d6290906f0a8955ce4858345062d40c681894c2aae30c64ab7c9510641543e980950eaadb16b442e94c2a80750e4a0152a18d0a4a82ab5c66f288555a6039911caacf13ec357852120de150c8859565aa22558e9808276aac303ec8af555f91d2510a7ccc033014e3e62aaec03322a9556e080842d22c155663fd9304aaaf54ac1618343032e55568868316aaa70d0c7fb5551921614843fd9285262543ae7348e73109d498e19892629e1754bca3694f11e1647e4a9d90eaaa9f54bca788b75235240748d6554da9a249aaaa5c9191fce064c7b555499d96248aa57c90f096618f4a5753b19f3e45ec4ec93b0a48312fc7299240aa8f079c4915545921e12fc4549190aa8746b47ad55419dc640faa9fc3491da954f60898f90aa7731349ec8c4e9e8b54bc5b78f44a1d32e5c874553991ee2462a9bc53f134a150a95dcee90a424aec800553584aa3ba418b83430a42242aa99c44311da510aa98c5eb024e243a967c49d259d484607d9210aa5f2d8c0c88b64a6d32e245ca9368aa5b246421582b9223154ae48c82c3088e534a7f8c91908be0ae47f855299c3e244c25e9414a9cb2454190833329c9549e7f590e2a9a72464a69918ca2a7454c4ae914eaa4b346c6548d0d266732ec9995523866253f2a90c28104fd535e22394d6aa3f087c9fe8da704ed54761a1890aaa3752dc9b95519a772343a7ebc91906be24642238fd69fff223c7ff5517922e216c8935515922e087c79d524d82564932a89d0cd2191544625480391219543e01c853aaa1b092c9a0892307c64492a85c91710b64e8aa84c2f312920bd2745ce8b1d324eb2a83d4f1220e24349c493e327ed54165ce81dd173d540e5ba901d16fa4f3274dc42d03753a367468e9b275954067cf917aa9ff0d1404e831aa9fb0d14a7dc09d063d5056a0a9162a9f30b4418b54f7888e43e2a7ad301064153cea78890b15624d447a34f4f9e9e53c65438ee9151153be5bf8b91292953b67448e95275953ae980853ea00b111c80254e9a6e6316aa73c9150fda539627d908ca9c710ac1af8ff112da462aa70c09d0639537e39987351d69537622382b508623e744cc8fd2a9b73acca6cc07d05d9535e1af845f05864b42a6ac9171112449aa69c99520f15346324864b1d69533e1af9370a99b3d840f29340a997117ca274f4f9e9e3d349a88ab2a75f245487b93af20ad5326452880b1101531e3a387490a7553162f69136a987213c4e78850a9833e7c0809050a97f04b40978f82a97b04ac0948f82a8730c9ca1c52a3860e1f849515385889a4e12a5dc235089a4e1aa5ccc6321123192a28cf5b174e2ee27aecc63262f4c5c63251b79bb6070a999d3f31a014ae6142828304f53d2e8638f4a9e6b16dc42a515981f645826e6d1811b9a45627fdd1bd1ff63cd495c9333236e332a7add1bd1eb53c1e8de91c5172e3c1c5d491c9177a473c7ae8ffd26e6475462d91df18e2478c642945126ed43268de90c8a96f46f47ae51c7a37a471aa5ad1bd1e0d3c2e8de8f0aa3ef46f48fb50eba37a43aaa59c91708560d6c8a954b18b3e41ba951d2a31d6d52be2f286c9232147a66858f411a1e4d2c8f48d0126ee33fc8238d1ca95b0ae41949090a2ab029c01e9154a9572444479931ca95310842139454a94f36e46df82eca94b0bd46e382eca5531fb4253853aa24324644648793224147466208c5d216a472c64291d11932475465691df197e478ca0b92a926ed42d662e90b4a893389c711890f097e5122a51c195059601ec8d154a1a1e23282969cba921d243cc969549f88c223dc161918aa93b243c2d686312309526e5a68641169d526648784bf0d92422aa4bcc630f163192a4ad01d174d4f9695893e522554a4e94986d312153b4e2148ed2a92721244eb884aa92312dc3c59164a91f12dc3159190a90f521c48a548d893a3ad2a45c069017137966f29152a91314248885487a76a3e02a1dc9150fa250eaa42d2230e16214aa41c1d703a2248a8d2c4ff234952060e9810b273151fe48983ef0086448aa3ece4d252d51ee2da9136a8f302ac054827ca8ef0f741f0891711162432a3ac8f7122151ce9a489a3245d51c603f834305d946f65e39429178947868f091bd28de2d0a8ded1bd16b551be5a68b4f1676259c59c546d98f60b1c63c542ba856228c48952538a4e494aa35c45f25670ae49595469a23e275c82854678d862442a32c85d122a488c27b8f80a8c7392475c546192d206caa2fc64d0c9e246422282b908be3fd2a2ec90d0d5a4deaa2dc91722f6271c89754598a5614b475a54579226010c1a29122a8ab05dc0b98922a32713c488a4dc19fd60c829f5c2550631372675b904d00d637249f58dc1232536be48583431b5d514e194821f1b61514664c8d1d195a343c65f94172771513e159833f286d51365938f53121a2d5c5ac92e3167246d2a25c33322d550de1249436a893243c773903ea86b243c25f9434a88f1b142909116a88b32ec65e90f1194247ea81ec90d0c4e167489550dfa1be40f448554438b6e2294424544180723b62a1fc90b0d8215ac889543d9e063c12a1dc6ff21ed467e710919ea78b417c9e25439865e)) (q (ReplayFast.packedGroup 6 0x36646ce8f5b27122ee480f94eea3b72c9c9ba91e12b223d3ca26958f170643a45de94b726e6316c7a291c5296a47248e78ffd19422434783933125c2579462b938918823cbca2852ab9a8e3284a69907919fa10c49558c8b2b2632649748cad1eb6476c5dc91df2862478caf39697a7764ddab4acd0d192a340465493f4a1070bd4178822721055a4e5dc8f5aa863367c6d1943127122e9c80f8b7f17215a4611582ecad1f00d4150827aad1b244c0ea904d1ec25a2e1138fa49ff3207c40c8ff8ad1308ac8b655078d5e541ab43c43b084641e2a01c24928055a16a528f60ad073c247d24ed383ea3b4ab40cf5b2cff4ba4ac9567d84fe24ec13e52d1a7fa4b42a02c917085a04041ed93fd22c14b7e96f9404acf7207c4059679922e0f6caad5677831e53dab3ac0a500f6446a953d1e327724a9c9bb5673904a405ab38c36727fa4d54aae4e7987620ecc75b4e5d89ee415c72e90ff1cf214faae1d4d31052570ab37c80b213159b678482ecacd7202c4e088a3213159a640f9099122d4dc648c93fd26e1599e03f948303fa0712b32cd1710be3462b31c09d265d523ea47890eab3712dc8c85445992e32a4a22959b197559862da94089db3516475a84bb1db14c867f587fb21c6242c9908f82acbb597448b565f8b2216aca625211832e4842b2ec8d7250d47ae8f584aeacb7236c42953b380fe4ecab2cc1f906723b4ab2bc5b32841595646a965391a22492b28ceb52c9f142498a51f7a3ee43d48fc53119216243c4899311097e1feca44564da8b2394aaadd55b122d592e9fc9649a3ea47e2b23c6f52735591686f92acac871e0cacf4e899d2a3a24427564191d2243ca009442ac7f0cc413b563d8dfe2102b1dc31b2002512ab1cd05f2af958de48c82b929c53e562d98f94ac6b392429c517fa0be45fab19c8f71221580eb01898b2be158c69289084a2bf03f48af527198c649c4632562f894658b62b49198a5df1c14977524785860cc49235625922223dcb12509fa13e3ad26fdc1d703a237ea84fcebb213d583eaed960e9bf750e46fd562b921a174c445903ca2a7454c48b56299fd6438ab13c7090f0645929e2ce1d27893dce1618f72ac4b24641df83c105864962b11d06f23315886380908cabff194caff561f91b62492b0ec5ad10da530ab0dd3011fd61fec6e095f11216029c7c14e67921a21742ce94c31cce3c02b0cc90d0c56128c83a561790d645e2b0ac9bd2bbd584e48b8eb9244639b484756118892214aaf0cb392bc2243ab07d5df26255836721853eac173d64866560982b2446a6d7cdaf1bee3782974cc4f122630e487a92e8ac0b149cb02936eac0f1484aa9890aac0b3dbcaf75603a6020c62b00c7132abd3a1e82f8e86abff142c8c955fd9fd60d0c98955fb84d6465aafcc80b0b66530c41594c4abef50a486755e1a3665782afacf7f09ee415aab9c5212ae557ce25e8ed8abe34c0418d55a58f9e3dfc86a8fed0f1e5692743c6f9102a3a1aaf7c6f91d0d49fe27d927ea6234c44489520389e2142490155ed83be3adaaf5c8f7122157a647b8910abcf4b8475b95e5996a0c1c65b55e383265702af0d01f265a53c299dcc4f1226310c62b933aabbf38b47188fb4a6274c3c98955dd9c5a4c4a9cfccb5196e4b849cf9044abb738ac7178fb4abb3245c37f9516a2ff1be4387917eabaf55b4aead43b290d574e37c90549cc718d431e8eb8ab8b242c48995c51cc65122ae8c90b0d925542962c78b2589573e7188e2f20de444c4d4930eab9b242ca1d956d290e572e8379361096657264d79112ab8f12c49fdcf3927f63ad27dad22310a63ed438485af1d71571648589130ff6243c25f91111c9e4c4682f9310ab8723b47da55c181f2457aadfc2c31fcd56f6837853eab771be4a6855b99d8a3d82adbc8e91e4156d6ad985411c7639148c855b39c7a39248c855b18b5e3ed2ad7d46510a54a0e48c82b925054b661a192d8ab5b3b1475c55ab9efe1eaaad4c5b520213d961598f64a623244c48784bf0ff6394c9885563aa6e558c29f5521aa420c82ad3d1f723f1569631d917cab4732d41818cb6ab4338f429c557faafe3ad2acfc9131ed226a48b3559d8f063ae2975cea125d5566e8058c8aab333c2442789bd1dfd565e3438685257e1e0475c55958cda19ac42452999c964a627f7c4bd288143f687e8feea18b381ca1c89231bfa0c829fbc41f084a248a8e8d07b11ae4582819c2c325f5541e27d927d2b0e443aa97d52f2a0d51b6a36903323a147a681991e8a9e354bca7893f69ff751b4a9794f11ff53c1ea3690331e0d4d2e819934aa66351b48199330a68754bca789342a55740cc9555377a0664dda8fcd46d23f146f6a9794f1237a43128e9d46d23a53ff6a368ffca17b53c485e51abaa5e53c48d551f7a9e254bc8fb51afa9e254bc8d751a9a9e254bc8d451b1a8da54bca7891bd236146cea7891b29e7f53c4a978f3e9e8f53c47a34f4da9e23d3280fd52f203d3cbea9794f11e5d46fea9791be9e8754bc7a18b71170d3f168198fc49fdf40cc7f75593a8da320aac8d52f16dd563ea978b6cab1b51b4642558ba872248c19d83209bf709fc6d88dfb209956260f881732271543eac3950f04fd561e3f684ab0a7549fe3f6927eab0b0404216838cab0713ec35795651c8614eaab2c6af221655948cc55819216) (q (ReplayFast.packedGroup 6 0x111c161891724aa063ca848c4d19fa5a34486967b1e6624446638a9d28564c2cb0389110586432c47b9256ac0f322cb038343040253dc03f947127e2413c771810d2d720bc47848ec3109e4e8491184f721b24434a25824f2ae1581e61c8b2726ea47847a29591153a3d3ca26958f170647149b491c723922e246269047121a4b8c6858d2529e6407ca778bbf296e4dccb038bb11771581e7ad946d11ee351a985c447031e245c1618cc728564c2c47b917f1a8e495c7e892591916581c12a824f110251dc9108ecb0686080403f90d91bee4434826810d039d3b2e48585211d95581e223818f0586331c48696071d960d0c100807f2aa651c40538df7014a37bc75980f9021a073c0ea81a124124f52765d01d122e411c67e8c39121a4b8c593937523c23d14ac88f4f289a563c5c191c51a1650ac692890b156253cc9a886c5203e2dfc87491c723923b2c7cf80ff03622dd47ab8ba7177e52dc9b98c5b28da472c7ad8ffd2a9e5a5c59d95db10ba12fc47388dd0cfe423c88988872d513b2e61c8b2726ea47847a295911e9e5134ac78b83238a243497194f3203e2dfc87491c72392411c6858ecb174e2efca5b937328da3d6c5d88bb8ad53220c98e4ecb9e9e5134ac7890d25c62c9ca79901f16fe3d5ca8d8b75167606b40a593d4a62f2434631935d04c2098c0b8913aa8db316c8e58ffd18723284620946d18ae32d465b93310fce318c62d91cb1ffa30e46508c4128da315c97093172661581e7749606a557066c0d29078ad2f32849ae939f18e24754ac691df1932478c6569696aa13245cb4682c321963ccc488890d067e0f9c1f88287050a513c7fb83211dd24c041978327031e111ca4194712a120bb44858081255650e4a2a921d03e244d42b78ecb029a3e4436296a9288d3b2e865944f18722c9c9ba91e11e8a564454e8f4f289a563c5c191c5121a3ccc97182c32d1a0a1c223947129e6407c5bf90e9238e472480e8285067e3fdc774891106424c04485832f07e20c9c48b818f07ce520ca8492ab28aa50e40f8921d226a15bc8858b751eae2e9c5df94b726e65294663942b1d954aae211830b20ae3b5c27d91db836e25640dc4ef5a8ee423a765c8f5138223cc48b88f71a8e4c04645904719fa2434b3d8c391a16328469294391cba3b2c7cf80ff1dea220c872946d1eb62ec45dc4ef5922e220484787530eba3fb482593a122d15a3616190cb122223dcb46842d1fa15a3648888f71a8e0b0c489824921960cfc1908327065e513c6458ff71e660fc41f3890d25c6331c54e8f4f289a563c6858b271a4a245c67e9047203a063c22394831fa25a34b439439243a07c489a8ef523b6245c8238cfd1226092487a8c4f121a59ec61c8b2726ea4784ac88b831a1632847a28d251f3e03fc0d88b7516fa4aac48b904719fa244c87a8c4f1872342c6508b2726ea47847a28d2528ee423c42e939f21254aaeb4795e72125476e72e814d02ae2ec40e78b3b00fe46d4485901f26a22dfc8ed509397623c1a72ec327065e2434a1c945503e24f52792cc5b18e25632b5bd01f16fd3aa60409260ad73498496acdf720993966a1c967ca617149427886532616464c485867f0cfa51c4a8bcf091091546e4858ab126a23cba8bfc5ed22fe3ce2799c9111e66432c488890f0bca50ac161818f088e3fe4a8d87ed11e623d447b907d24ae54ac48b88890e022204828951720aa396489395351cde3ae4278904b094a537c8cc85b30d364b52a8dc2c3031e111c7fc90cb1222331c593937523c23d14ac88a9d1e9e5134ac78b83238a342c486942b187223cc47a88f71a8e495c92c952b1916245c67e90472a362ec4a5a91c92d72243c2f286c30b6e4b1cb579435230a242c03f947105e23c24ab59443109e19fc82592231d525adab5ccb8926d22ef4a5b93732d720d0c79290d8aa37063c865891111ee54ac48b904718720b0c54e8f4f164e2ce48da8cc726ea47847a29591289a563c5c191c51a162434a158d2512260cfc12490d906423ba49808bb1296a4724a8d8913031e23dca9589170586495c223907d11ea23cc7fc890f0bca2a7436185b7258e461472e884f1e124e1c4858ab12125546e5c493692a364aaa799c8f7123147a679893f323d15ae6487890b0d92243c2f28ca11a4a242c558935129325514af0942d29de5ae2792d42b00fe51c405280a71bee3c241438def1d663c946ed8f3303860ff470983f4ad735a4ca3656b789ee45d2a8dcbbd2a355ad63649412ad67407c7ac56b185663e4c84156af867e0d0c48994351215397642b8e5d24455ab665a8cb725c24a8ab55c27304e24502ae7c5012b9d5aa63b39112a5a3111c96851f9a3ea3d748fc56a79886315a951c7e72545424e48b904719fa3d3ca26958f121a4d44af08b7f203a2ce44878d0b1a4a351c92b91db0fda4dac44487011cb2220489390550e66488c27884b31dcf243c7739092ad4b02048895541aa82071ab51cf592a255a8663695931929476e6278913198e30e4a2790f51916476ab4fc1d3038d5a7638094d4ad3753048875699a446213ab46c1492d195a2e489822705363e92b46c913127a05d40a281712d1a073c03b8f612d163adaa18cb4d169e4e247628e62a557111ca698cfd24ae322c61c8d471942244c62790f5239e316c7fe8c712662563462b92ab1882) (ReplayFast.packedGroup 6 0x46f47858c6d2b26325465791fd197e32eca0b91e8a06b15ac837856d0b5a40d4a615673904659cab86c80b122d5c2e47487111036510ab84c7c90f8a524ab83c70b2e0b1bfc8bc554992261c4caac55a3ab46552487257039ea2563ab80cf0929495bfea26958eadfb431c79956fb98de564ab7cc24925f15bde39c94d0adeb1fa488556f39882528a856d0ad174d5bc615996ef86520c7ab76d44f19155a1611a9684ac27243c3699612add712cc88956e99592038456356e78d7e5b828d5d1ab26755b960ba913eadc71abcb70c9c1219d5b7e8c98eb4adbb23dc48c4fdb8e5e09547ed50ff922e222487f56db91da2384b6cc9190586534a87fc4fb0fda245c38088d72832449c42b904b2a6e150435a84a521fe597278fcf1f121542b68798b88ad935b2486450099a2e346480483b3076242b2b6bc88929914ece9d9890a9cb33b8c42856438e12590aaf6c1dd2bd95b4654e8b27121a242c558935129e140ee42d870910a548460909210a45348a484754fb868653ea76dc919058654ac90c81991db53eb61248fad20765b4472c56d59c6638b47189364ada7167c84756d1973a2e7c0ef81dd1ec153861a194e0ad9f3d04687551d9dd21484a8e90d89e57437c79556cd98c61e1c63256cb8f060aac86494312d935acc866552f98da318c593890d1e9631b48648c65219a1e0c1559431235159863229660a29f453c4ca9150a48f2a745939247203e3b24a9756c7a7fa4292b62cc391226313c87a96489bd3318c63294972b393de6387935a9e9730e47a55381896a4e02b25cc4d2c955836b06853aa71f2c9c486890f16764b8c7d153d9ab264f649c754a398ae3ccab61d01d174d584e2d89448a95f32d465b83030616248aadfc919088656fa79bcb3b02be2ce2b60cec71d6d5aa6b54891111ee2464221846105860e647f350d183f6434289ad10d2aa551b6198925f1f715afe5de94b6a43f24349de921f2bcd3f6e7ed8ff6a5470c349514ed388b20cbc7694e9b82023a6aa98c0372c7d59661a1831e9f8f2d5cac75247953a2c9c486901f29e24b2c85b54db9e36536a9c6d4830371401e2189006a1df43bc5a754d985965362b5ec3db2b093cce6369592ad535aa448c88f712213c7e1008f1ead532444b5488f71e6659ac48b842d08c20b0c7e84ff9831e111c7fc4f33ad5224444868f3303e650ac01b967b08c25af4230890d1e6600dc61c96a9122207cc6858b2726ea4784ac88f452856349412a8331198e4fc413b938d1f720b0c9238c4d07b60f7c77480a321c6242c9a7891719fa2ec47f58e110676513482383f92b1e0ffc5c18fc7238a52d48e496592a6204dc5a688f71a8e5afc0a8814d02ae2cec8da901f16fe43a45de94b726e63f444b584310846322cac5946d1eb62ee4a7784472906073c5c4913501021b14b60565998725aa4799846104aa0cc47dc8bb1164e4dd48f08f452b22491c9a7944d2b1e2e0c8e294b52392243401b827707b6245c82382c321c63fac67e89111dd251dc9f88c4d198e59ec0f98d0b1a4a23cc4e088f511ee351cb2c84612d52095479982c321c63fac4868037066209dc1ed8917248e242c4888fb91dd251dc9f8967b28563cdc0a586c9097e52bcaa28e532c26111c92a909cacb32d348a18f9f01fe423c42e935d239e422459d91b5203e2dfc8748bbd296e4dcc62d8c712b1a474cb4b925719155af676594772d7a270447b82c32c7e094c198824f04ea381cb2c96c302a20534090935524ce065403191a329463de418e80b90102242c29086c51fd637a2b61d42b07ee0ffc7e396be9bd315bc88b5659849e0cc41619659121a00dc0f99197240a4d54933819500c60c7405c96871c220cec6f48922ad83039c88b56bf8266365c6ee9218a113216442b890b0d9212fc87d8e531e273c4c9114f3788c23ccc12a96a9248e4d3ca26958f121a243c9718b27167646d480f8b7f06624e349f8942b0586438c70883f907f63cdc9ba91e12b222e0c01b827707b6245c823833b176233f41ef8c4d2cfa331c61c89111a1632847a28d2502ea05c40b994552bce10ec85d8423211244146458f0711ee351ab5ec283050a4382b5dc2a929053e8e8da901ea113245c632935d27f24224155885d03da0c241da8fa2a20b01b48824e1384aa4fc2849c193032a3acab54c4611e66244c124891327e30b0c97c568d8142455a9deccb5196e579c185830327793cce4888f3311ee2462799c9111e66432cb4693f1085a0b0c47b8fd09d97270444053f1a7e223dc48c50c39112202c4e08880a7e30b0c48b966b12260fc41f3893d067e1c04124968b06420cbc136832704e609c47d2822b088e23dc16189171112202c48693f11fce245c405817128aa48242119687061207b40c98fa306e6217c1ba90c307694fc68cb812102463acc0ca968720fa562ca6081f122795a36488968d11ee2462b03c18b2a37043487c4e799cf23462b46d68d085a0b0c8658fd111ee2442985c3432a13443486c568dad1a24341618c3921963ccc9718911198e2c9c9ba91e11e8a564454e8f4f289a563c5c191c51a16349448b8cfd208e5424626818f088e4c2c0a8814d02ae2ec459d94b5236a472480f8b7f21d22ef4a5b937311ee3d3c8da901f203a351c92b8fd1191651b47ad8bb9174e3d5ca8d8b7500fe06a40e7530ba196))))) (q (q (q (ReplayFast.packedGroup 6 0x3af482f85b32986111c1d8904d03954b5e22381caa5ff0b0c1904db597625a4a705c25526a6056c0af816102ae2444b54890d07e20f9c7058283050e0a2cb0087392cfa0cbc1938db51dd214849b792ff2236242c75f80791f063acc223957322da1034a4181ca9b6b0954141967d064e0cbc199960107ce0fc40ad815f285636d419483332c0255b48388e2d031e53dcae84db5922e0f6c95c951100664e9c0c79483020210b4a028db50399382e9a996a91c164d4c1f383f104aa056c0a5815f02c2055c48896a9121a4b5c774852125fe242c1a293911e1a446c7e1890d065e0c9cafd8fa51e12557c0c780792906072c21e94391cba037407f80f92e414b5e12a890d25ae4d4c1f383f104aa056c0a5815f02c2055c48896a928560cbc19395fb2d06063ca418f90a5af59f4140846105860c82705c90d122e0f6c1f383f102b6052c0af8157285659e4080842d1da6465c1b383652b1245440198eb3280606547048e0b075e072c2db94c29b6b36d40db5297859e4a5a7e1cfc306355c86b908eb2ad071b0caaf97392d0557ee13495faae733fac1a28dc8a8930ccc7e195f0ae5f5aa4488890d28565cbcb3e828108c20b0c19052979f064ff4908572f86660ca4b9756119efe4354355857f0a794d4e48893532c220cc4230890f2d524a5ca2482552a925244485535391ee2462a24d4491dd2584419884611f715126b08891106621184b54942b252e5244a24513789fe4a52aced59d2e0d524616194e0a52f5844230824927e158464889611121a59ec94b561191ee2462a87d50f04f5582e141950f25714a5e48896a928564a5c77485212c16244c47b84610d4a584448785e52922095476596050b6644dca6154918a42242c7749552ac23245cb088253049e3b6ab08d553121540c65d39542a26f209c89b560b92224a5c290890b1dd209242309552addf0ae4b77529792224a5c48b8461031e23dca9550ada15a53bab68d0c92da2582a702ce0507b63b4c0c782491c1e10f46fd940303e23a6a94bc9112d5250ac94b944911ee351c23088f511e6244c6638c4d121e55b461c8b2726ea47847a29591153a3d3ca26958f170647145d894b523922ce48da90f1121a34940c7901d2062244c389890f2ada179448688d72c220ccca4882b9088e3f4aa48d4911d96220c9a9818f12261c4c41288532af25ce447581a9058641e29a9d0f71efe4d4c86a503196ea2df48748bbd296e4dcc62d91cb20620ccc96b82b924ad4b5e6458ffd25ae3dfca978255058655c2a97cecb2a922acc9238f57174e2ee47ad8c41216a315cac68c9923ae525c67e91df2e3a111c161941720fa32fca1d8caf216e3254a979592a06340740c7846111ee244c6638c4d121e55b42f28c3921e23494818846111ee0ae492b503199163ff496b8f7f20e2415c76593dd09ee51dc8188eb92e0e3fbc3c1827b12fe09d2a4bc831105a43daa24c913121e242c98886c928914b5e6a392d7292e407c6388f572b1a2e9c64c8bb923ae3d6c6208c5718da564c64a9735995e5cd2838d56d1efe415c27b84f126ca16cc82f53538d7a4d4aa48d72b1f9e1abc27d89130e2655b412a87390e76417cb3e94d1252a13fcb708eb90d7a524483887c710a55846885972f20960ae4b088fd2abaf3dfc91184f70f555ce64898713121e530c4298ee30b6623ac9cc9310ad775aec8265297921a09242309297066659f414082c306414a5ea1596a9121e55b46928b2721e224442f28bb111ee1184486944f19162a747a7944d2b1e4a5c5ba818f203a2df461c937523c256445c190e9177a52dc9b98f45238a52d48e490f5239a3ff4b9c8f7f0492575c6458c3926ea47847a291c5296a472487a90e9177a52dc9b991cd1ffa23dc6a38461198e50ac487956d16723d3c8da90f11a4a51dc1ed8ecb19fa5ccc71692d7216e407c7ab8ba717723d6c62090b52b1a111c161833f193241f48eb91df2b9a5c7403f9417197e5bb4ac992e91e960a1c39d90c905ee43343eb91a91eb24ebc55996131711575eaeb90572d1e41ec76b84f71d723b2482691daae732ce454e8f4f236a243c61c8e2d25ae42dc80f8f57174e2ee47ad8c41216a563464c91d72e6e564c9748f4b219243348d48f59156650d45c457379a8e331cb769735997e505c798952b2e395cceab68f7f2bae415c27b97071d723a2c47582c324a94a5ea278249121e5cbc199967d05020b0c190572fa74e442c721972eaa430924a905031a0ae59cc2789030ae0f3dfc91197071d714a6694c92971c8e150a988c90f12161b2498857318a9a3b9ab97c8d72bad572e4858e2d2b953c7615c8f1ca89316cca24572d8de645cab95c8d728755b8e32196e2ae53245c444870120a15c9e2158f632aed5c9621693fd223158e648987132c713726485850d11d24c3c88b931f2446530c42985af0e1641baa90c2b906525482b76ccaf2dda3252835d06b08623722b91c4472c615c864898f611d6e08947d2571f8a0645d27ecc5091fb141c642b8fed21aa1fa482b55c9921641bcae49070ae3b342c48b8cfd208e4a9ab8dd4df2c8e3ad2b8cd3fd2aed5066ab68f7f28315c5e80f8f56ae2b3d64a18901eae2746bc80e90ccae233fac86c5437857250dab87c4b9207d47a606c8edeab9b243cab68c8b12164d445588b392baa573496b86d31712) (ReplayFast.packedGroup 6 0x322cb9594c31ffa16bc99090b715663cbc5d38db519fa20cca4b929d0cc145b65c494ef177e52dc9b98c5b18e256348e9950f050223d4230904b2a42530c645972b22da412c46b9321263a39a43e98dfaa2db242c1008db52ad233f47b094971d8e1f5486a857f1d7137ee46d8ed0aa93244c48895491dd214849a9893d1e3d5526627891321ea30e4593937523c23d14ac88e0b1ea2563c5c191c5153a3d3c9c78b7f21d2471c8e491cf2a922dd47ab96c3177e52dc9b98c5b18e256348e993531676243497189112d5243c46928dfb189e244c87a8c39164e4dd48f08f452b22382c7a8958f1706471454e8f4f271e2dfc87491c72392473caa48b751eae5b0c5df94b726e6316c638958d23a64d4c1f383f112225aa4878890d1a4a45b45c48fad031e3d648d68f5b25d2564c64d91d711ee1184b9b4dfb922e59e447b84612ce2242c55893512a9d59c612483452ce1381648b83db085a04048a88ed304925a3c1f383f1031e38146fd8e9b24c207c483f9403075a0eac75b516d989e244c87a8c39164e4dd48f08f452b22382c7a8958f1706471454e8f4f271e2dfc87491c72392473caa48b751eae5b0c5df94b726e6316c638958d23a64d4c59d890d25c62444b5490f12856349447495ff11ee23cc47a846122da351c4749047122643d46278c39177e52dc9b98c5b18e256341248a9d127a24349718d0b21e22c9c36293512e72553c5589437191636d467e96712d7a217ca6188531dc616bc2da8f090e161c447d2906f1d6a3aec71c91992852483413595711f0604848af516d9566553c564904b2986214c2d7870b216d457e0c9915eace30d9c1b2910d062e0b3c7c181232ce1553e489954f1eb64ba4ac98c9b23ae063cb9b50138d661aac7f64f85973a2e7c85d81e728055526489891126a624f4aa485211dd23e12aa4c9132d52244447b8d470492313c87a8c39164e4dd48f08f452b22382c7a8958f1706471454e8f4f271e2dfc87491c72392473c9a9893d1a1643c44868d252a92245c67f83db2aca5a3c80989130492552448b89112d5250ac47493d308c245b448886c52dc545b6485916d12260d1423082491c724e9c19982c3064145b68b68e810cee5b8a809cb8929de2efca5b937318b631c4ac691d32012242c1a282012ad239e42309521191636d273cce791a2d4026489890d0492245c1ed968f19fe342c2b4900908c254846458db5998e244c87a8c4f18722efca5b937318b631c4ac68c9923ae477c8f193771a3a343c9dc9417197e5bb4ac98db525d145b6474957f1d6a3c2475f82c3226a0d948b65549aa92244cb54891109f609247059353127a2434a1588d720265cbc4858345040223cc47a846110e24c1cab4904b23da092475d8e39274e0cccb3e83211ec23e0c0909108a3db47b473f912707b6548482a833328920c840539296a3db244c485834504921cfca68874123da47bc46b86af09f6412ca61916f211e210433083db0dfe39a472d8e7d1d72466cac18fc928914c1e885833305860c828b7ce5f0b3e45bab97c90d26a6244cb548911049250ac47988f508c221c4b9786af09f6092475d8e39274e4c1c2a183330fd23fb42b485672cfa0a8c14097070642167c94b908eae5f5cbc73f8e0911ae412ca61912710820f6c73293209c13442c199967d05020b0c190572fac9e244c124890d1d6a53442cc965f2e5e412c7049320ae5f442c199967d05020b0c1904e0987b6423a809d54912265aa448886af049250ac321966108c2404c35786430d8a433a809c90b068a23cc47a901312260d1423082491c724e9c19982c30641404e809904b22161fa4af88fed0d763f22aa4c9c112213e1678f8912a02723a49e9901310a555a648593ed2ad14c8612495670ad2159cb95970706520a8cb3e521b8b3e3dda703d5ff2afd382e9a989112d522434a15815702c2052c70580371c0e23cc47a846103e64d7c8cb93d5122e51dc7cf80f91d96423c12a921b26423e14774809d211156261428283066259f2703c9131c16092423093f09c174d4c0ad96a9121a382c70396012b125524485818f29ed5626b00815b02be0fc41f38249050659f41978327031e520c7c84e07a85624442f28e0b08c223dc440947726a6052c0ab890d12260fc41f38e07122e59e48cb8ed3020210b41b38365006656248a88f831d66500c0ca8e0920f1381e4888e0b28561794230888128ee244ca90824926a6052c0b081572d5224349ee8e071c165aa49ee8911122609247e7936f2e5d381e8cb80331c0e3ba49b7957b2ae5381e6458c4f122643d461c8b2726ea47847a29591153a3d3ca26958f170647145ba8b7d21d2471c8e491cf1ffa23dc23090f11a4a063c7039477232e244c12486c32d065ce413582c30641381e5c49503177e52dc9b98c5b18e2563464c91d72e6e564c9748f5b17622ee29c8c18f0346072a705d6a91c16244cb00935302b6052c0af8157121a50ac9c896a91c16244cb00825526a6056c0af890d031e381cb5489111c16244cb00942b26a6063cab6815b06660ca48388e2d29ee5742703d67d1c0e3f0c703818f02b6057c48683df08c24bfc7088dfd29064b5a7e1cdb11da63f0c7039601031e056c0af8e0d2d763e427e1d2ff1c225aec96b5391922e0f6cb3c818f020210b4910919706ce0d948a880331d66)) (q (ReplayFast.packedGroup 6 0x43a48e391c92b5e2dd47ab96c3177e52dc9b9960b189a316c8e589112d5245b4663871321e250ac39d873911ee381c5c4901d1eb246b4a328f5b219231047a590b52b26563464d91d323ae432cab256bba8563b2c5ba8cc721e2349447b88f508c2576c5c4901d031e3d64a3291ad21923d6c6218f4b216a564cac68c9b23a6475cb9a8c9519160ae42238fd2abb7221c44193dd0e2623a4adb95792bfe381caed85b510b2208c412904b2b8e3ed4aeb8f7f09ee14148ba95838fd21a3c4925565831e43c46929735192a322c15c84471fa5426ea61885311d6426a703c8e91c0d56beb0589112d5245b49a9942b2b5e55943898ecb27ba51dcac188871106577c35784fb11ee24340c796bb0c96192432c94d122fe58e4ae388f508c2242c1008f0d0402063c27d8713121a098c9c8818f10ba412c9118f7f233245d471a808122c64f4c0e990ae9e1b09d4a8894410a86437c82594c310a63b8c47588db273240e40d49079062a0c4478656bbabbe063c3898ecb27ba51dcac188870d5e13ec47a96bb21d6063c443888328ee1abc27d8713121a098cace890b04024e4444388d70d5e13ec8258827221619843f48fed1cea5b82875c2752a224e9c2a187e921d55596a1596a9122245b4389960b2b5e3b2c9ee94772b06559413b9511274e1fa4b0d93dd0c9619248bf8ed908c2242c1619570ac3750ac76588870d5e1c4c47a90eaae6b351cb9a5391a986214c77188eb27324e440d3920aab3b4f7446b87132b3e55f43c3878b1d6a1664b2f86612b3a1a5434c8924ad77235c75e964f252a4d544858081021a08040e681c31eee11244138852a1d7412c42988db26ce39dcb70558391ae1abc27d833312fe0ca49d3905720aa560c7bf882f104a43ac42986610f5a534471a9176ab5f21c4486825528565aa4488916d2b5e59f447b871326a623cc4e088f508c25aeca1595df121a0f6ca1595af0e761ce4a68825511ae1abc27d8713031e380c82f8ebf0b32502484790511eee2114825910b2c361e6c3e684471d515aeeab28277209600cca61885311d6063c39d873929a25aecb2792952286242ab5dd05f1d7e16647c194d3211d450e100909a9c07243475e964f252a242c04082012ae2380c1668e438246048475955af8e761ce4a6888d70e260ccc19495af274e442c9488e4320be597caea4e03921a24ec1ef8e03031e4f4c0d181a7228605d40a296bb1c1e070a9e9c447039156be46b84fb06660ca49d3910b20ae390c3d895aeabbf235c35784fb0e2623a4adb95790c86577c9e985b522fe417c44093dd104e55fc33095c72541582e488916d2d521c4c9a9890d28560fc41f38285050659f4197960b1c0a24448b6890d050a0a0cb3e8329191630e4593937523c23d14ac88e0b1ea2563c5c191c5153a3d3c9c78b7f21d2471c8e490f52d52582c5ba8f572d862efca5b9373239a3ff4199935307ce0fc4878942b1a4a59cc5c48fad031e3d648d68f5b188242d4ac68c9923ae51948648f4b2b2623dc23097369c0b245c70283db020210b447492b92d1e4544429803307660ec41d794051d6e500c0ca81f11b9551965d890ccace71c4c47495b72af257fcaed85b522fe417c44093dd2ce655fcae38f7eac170a14141967d06520ccc9d384fb0d5e442cb058e4328ee0f6c48b88d72baa5194b69516da2da244c124846127e1548e12483312a46263ca7f516d922245b44898ee90492148448584612aa545b68b6891728562444aa48ecb28ee313c48990f518722c9c9ba91e11e8a56447058f512b1e2e0c8e28a9d1e9e4e3c5bf90e9238e47248e7935307ce0fc459d890d25c65aa48788d2511ee11846a3952119163ff47c28c4f122643d461c8b2726ea47847a29591170647145bf90e9238e47248e794772a42322c7fe8cff122e2434124968f127a342c8788d2509f61abcab2950f050253bca3b8913122e2434b95890b2ce2556aa77cb8929de402448582012d0236d27c2cb751da659e47ab8f852ce22e9c4858ab1177e4d44a5b954f26e63c92b40d5691cf15cae36296e2a2db5524489824926a62444b54890d27ba45b4774852126de242c75f834508c24364aae8f82a2db50ac48895491d96221c44196a927ba51dc627891321ea30e4593937523c23d14ac88e0b1ea2563c5c191c5153a3d3c9c78b7f21d2471c8e491cf26a60f9c1f88b3b121a4b8c8788d2522da2dd47698f571f0a2e9c5df94b726e6316c638958d23a623dc47a84612a42322c64c91d72e565a04aff8c8b1a8e411c68590f11b6a33f44168829292e50eca6187d50fa643542d785b5263a1aac75c90f31d695a065c4818f1eb25a04b9b572b9916351c48990f5189e30e45df94b726e6316c638958d208e342c8788ab31b6a553c67e8ac9158e525c3e99038aabb048caae5681a35a5a02879c49b233145b6a1589112a923b2c44388832d52411ca3b89130492313c87a8c39164e4dd48f08f452b22382c7a8958f1706471454e8f4f271e2dfc87491c72392473c9a9893d1a1643c44868d2511ee13ec35795651a8e45b4b54891111ee351c46b942b2a923b2ca3b89130492559435784fb110e220c8238c4f21ea30e4593937523c23d14ac88e0b1ea2563c5c191c5153a3d3c9c78b7f21d2471c8e491cf167624349a992e31a1643c4692864321e6118447a95212096) (ReplayFast.packedGroup 6 0x48c2794d0df1e515116a228efaac172444b05918f2d5259ac48b88f72196063ca955713ae264322b54d42b1222582c8c796a911ee432c4898e1305864be412d8fdaae374094b8d5035a7fa5c9a8a7d14f122d527648786bd2939384e48989171c26430a8c7c8f712313f6e12b8edaa53f0ae4196929ea7c302749f096e0ad53582c48896a91dd250ac47b90cb1232063ca9588f71232432c48b8fdb21855aa648888f72c165aa448889192cd6245c0c790cb2a555aa6b54880b122e207c48888f71232432c216818f231d5aa6b05942b12225aa4861891711ee2464865818f2a555aa648888f72c16432c47a88f32d5250ac81a81910d3a54ac4e989190fda245ca3294df09e240dca9b84a52096530c8478e651efe59ec15c9256a06b50acb5489112c1640d439a873313a6095447b90cb11ea23cc8c98eb5252e50acb5489112c161cd439988f711e623d4865825513a640d48c98eb521fe244c1f383f1121a4b8c48c89c1153a3d3ca26958f164e2ec40c7952b1232063c80e937523c23d14ac88b83238a2dd45be90e9238e2ef4a5b8f490d5650a46638c4f12262a748788d25122e1c049018e5f10b63fb485b8ecd0f9e43d48e78f5b122e216c3558fa12b564ed27d0c7ed25163e827adc90b156653c47ab96c317723d6ca178c5b267a56348e995f9031e0ae4218957105aa0cac9c655f9991643dc64c95f91056475cb9a8b3b28f632545c491ab2b254a5ea3288f7219624640c7952aacf7531c8b95465922e397c8259419094a466297ac8e90b6a4bd272fd4c31cbe423aad5c7ed1fda1f3c3fb878d2b55480e42e85ab29853e8648b89191efe415c15c9256ab57412c8b48feca1ff1cd43998eb51d7e23dc48c90cb11ea23cc3f686af09f64e9c88590ff2cbe531c25287431efe56ac8b9907b11a20ae4abb83651f424c74837870b10c245e28c9c91307ce0fc449e8c4f164e4dd48f08f452b222a747a7944d2b1e2e0c8e2890d2856349475e95ff09e2464c9018b8926d2020448591c7068a080488d911d1762029c5de94b71e92519448589190fda1abc88590ff2cf6038c072929727ed5196a818bb91eb650bc62d91cb267a56348e98e6f28ca1aac2c29536a8cb24640c7901d16ea2e246638913153a3d3c3f690f1122e5194380818f04020f9c1f8815b2ada56940e6917303ae074415c8ef71dce248aa32d38f1eb25194864933b2b26326c8eb9735192a322c15c92569cdf24640c792972e494f5e21691189dcf0cacab853f7a7ee55da81ac7350e66331c47b90cb11ea27044798c4f12262c9c9ba91e11e8a564454e8f4f289a563c5c191c51a4a243c81a819129a24f9c5d8869d0d422e249b494b5177a540ca5b8bb91e923d6ca178c5b23964cf4ac691d31dce064448c87ed21e240dc87a93d71882315c63695931936475cb9a8c9519160ae492b4ee79d6a3b9c2d994c3230a38fca0c952b122d40d648787350e6623dc48c90cb11ea23cc489890d206a063c73788f711e623d48658919031e274c4e0919309fe4a44278890f0fda55b4aeb890f2ada24643f686ab0d365694ada90572e0e3ae415c8fd308923a2aaebd037094a1d0cb835291aa56245a737ceb50b66530ca628f9f1cde4a4447b891911ea23cc3f687012bf2412c42b95d7094a46642a0961128523b5c80b843103694a46a958916a833412c91184f72a6d56ae3f6853b298e1294ad550358e6a1ccc48c87ed0d5e13ec9d3910b21fe531c2529035094a506427d86af12321fb475e92912c9e44dc040967b2a5940d675a8ebf0b66597ca618f7f22e60ae4215957706ca40d47d0c90b221a3e8281ac56d0ad6409c81a552d92320404216818f229a54b4b0e9288acf7242c1a2836506ce4ff4886803f22363b94b70560b921a582c40c967b12314fee9b78e3d27f5582e488960b11ee2462aaec2532ab9582eb0589110a425aa48b68ee9121a4d4ca1584611ea25824290890b0a4e149438988e91c1655fcb028ec1122e59e41b39530ac13063cb04553185864c2a7a8c52112163ba412a9552ac13242c1a196089c1716d4adb5589832e06649aa565985865962b05d60b2d5224448b6890d2b123134705935328563d449a9960b26be245c48696a9122245b41989589006e1c4ca15953104aa094c76593dd28ee220c44382752b5e4d547c18ebd032a018c27d86af11ea419c485957d29a25672a98d16d28562444486960b2d5254c4a3b8ecb0e761ce4a6883312cfa4d4c9af891711ae13ec35795df031e5b8477289c108c2380c82f859928123ddc7718f909ea330e4593937523c256447a8958f17062dd45be90e92bb62e24a818bbf296e4dcc5d88bb91eb623dc8658cc718722c9c9ba91e11e8a56447a8958f170647145be90e9238e472462d91cb188242d4ac691d3203a0cc47a590c9219a3d649c79491269d3d2e8788f4b2b26326cab255dbabb61c4c39d87391c0d576e9af89171d9623d4aed531f8d8a4c7aad7c90d0242481294ac50b25295826485820100fe5824a7b560b88c22444b0588f72b5d55968eb9564ab5f245c0c7952aac17582c6268c39164e4dd48f08f452b22382c7a8958f1706471454e8f4f271e2dfc87491c723922444b54916d2b5e2dd47ab96c3177e52dc9b98c5b23965aec61c8b2726ea47847a295911c163d44ac78b83238a2a747a7938f16fe))) (q (q (ReplayFast.packedGroup 6 0x207c7ea907b1fa1553e1519020ada70964875833f05864bec7fb83211dd24c04358962f28e60b0cb699577122e41ec445880b1fa936d681196239fd60c827eec5210d623f74b114fd5922e488c89795d91fa95a069a38eb4a7cb4f9489756238d62588a804c33f008601fc100910d01a9556e87d8e531e253bae77789b51dd537ae6f588f7123159c60bd8eb6ae5700ec81054efa21a0c7a7c2ceb71ec200ec14c56519ede59428a1c12f2285548677186111e0955260f681e91d6d37ae1618deaa9ff04240e75239832648e26f5c45f1bd5454685c8ea9a66a3f1a9d4c90b008608049d44deb84b237ac1b88ded1d52555448553e98eca1d84ab75183894646647249182a497492c82584f727d137ae12c8ea91216010c1f69571068a09bc133831705320f2c05380a51bd6450a8d1c19523454a9612c92a49d533aa48a882c32da710b41af845f2aed4546161891722a21484358962f24ca096422f96d3103e0cfc223832124aa4c049d1922f24455b4e22f8ea9088e3f9a6e5c49d2331500e0c890cea2a3096422f93f0ad1f3fb442a52b9831e111c7ce4f1390ae2164789553f887e54fab9bd0df008644427d6c44724a959ce46b90509c0b111408981c2a6db11149b64e0f96fa4f369e696929e7b0f4479e50b99ea63f1c85c958e9de71b1477953a992160d2c9d9534da10a00ec1508efca487242c02184471e3e01fc921910c9d533aa4358845f04b249949a68ded06be103c1b889172ae64ea4aaa890b2c5e488ca399301067e0c82aaac3452aa94d36161845f269a09641f683452ae2010c18b80a7014a099c14c826f1bd6450c1e5534d92163aa412c845f2ae61ac4b1794d7122e222c9a65143825a3aca9a6c33f269a0c8498094729d53096422f93f0ac3757e468550eb88c223dc48c516391ae1664a0484fb0d5e3b8c7bb81caa7232e9ca5b4f0da7fa245a8ded1bd1e655c36a3b83db2e1a3b2aab7c853137a213a8bfd17f04ca09c4ab7517f84ca09c418c51ada3d63caa7afce2b0b3e3d7ab5dc8890e5e3b2ab0ac80b2c29381e7229198aacb12942b4853cab27149cac9534f8a425b8a71bc90b0d8a38da866cdd5221d584662196109e97242c3629312abb7129429e4e03922e411c67e8d0b26625c74650941721e232faaefc8dd1da1539e4ea94e6ab3b31c4ac64dc99b92242aabec91906b6110c7ce50e7a1ce30e27c6cf8d1225419e12b9688a7bb1bfca7255978efe565ab3cc3312ae158169b796e2ab4732dc18595a2ac1338a48225669a9a659a48c654a39226313c87a94a29ea313dc7a45097a9be425a7b3cf671e89421e1d394b2a65307cc994561198ae5a827c6cf8d2c214a4e83d88c92aed493e487890b097e1fec9279293210e51626e4c7fb1b913e3e1618f8ea6a748049339048a2db141c888535b92261c4c3fd935aa49f1b242ef924f28b25222b05d6252c154a26784871328e13e3e1a193aaab9738acae5522d92263e3491684b51f1d3b7665d8edcac3b224442b9126aa0f067c0ce9506aa5b1aac29f570f921e1b24b8751c191b6470289bd42f18b5405e65e8edcac2312dc7b455b591be1124a2655d7921e16dc963918527ee3ae2948d013283140e65649039158d4eae22393aaa0a33ad4912859920a1546e22381972a355b5637c939aa4c709449314f5f8c864a843304e8f8b6e3a3a7e2cfc51ebd59ee2db967aac2b5854b6a533b9222190c36190ce9dcf00cc82d56cb98723cccb7d8c6318ca5b2c8fa54d9888e53627e6c2b51f99552e221954b1ed95696ad98eb8a7ef18c431989249db3242c48795b32dd538de485850d0ff638dc76c55938fda127c9d351ab89f214148ba538da506265ca2655f9873e0e648c653b5932e4462ad5c8152bdd3e8635790bea8fb51f44874f5b9e9a46d2766cc712b21480e15c8f45865255c2b05d60b07321184b05891111ee56fa8c9c2c32325513615c8fcca1ff018c05c529784aa3ee297cd0a325f14dde6a390c923ae477c8f193771a3a343c9dc9417197e32bc64a82c324ae322aa62c8170ca2164c2d494c4a327110c8c64fbd921612fc3698fbcacf723a43899492ad872dd45be8f572d8539966578cbea7930d6c21693c8a8cb11140c793c903524e627edcb7523524074a8955478332551a97cc58122d15336a6681e326813a1e2f68e871e71551e1008f7ca90f38bc7149486abff1494aff50bb973a2e7c85d9546a1df43bc5a64e139a2e217c68c4e63969a398c5a74ff7867e3fda8e9cf8321b13d2675c8f7f22e9571e2938e1d2b8d573eae7890aacbf2074324965ea38f471c7a454b5a96a3d228e4d1c723913d56a5a91c89f8b3f147aa558dab1a474a864d58d19355646ac68c989ddb3bb4ac851e1a3c25642a5bcbbf296d563e5ac958eab872084ae1550daa1a244a882c32d22094b460c792d0ad530b0ca8e5727ae4e2462ab9cee92ae556661189598ac87590c4895675acea242ab43d6871231401e8038918adc75b8c488518f8c9a2442af7c7912bdd4f1670f93c4aab3556448955299c3a54a2a71d4e312315376a6e8918a00b401448c54d7831e535aa23d4471215467e70e919ea81b38bca0653cf9c3a4f3a981cd91260548461b39210acc32044b304ed387be3b4ab70d6e1122149fe93f8914a7634ec448b523b8e6248eaa12d42512153bee32888110b6a) (ReplayFast.packedGroup 6 0x224c2d09344a61b0f349865207866a00dc903579b879a0fb41e55563aec2558a9c5c33f27155e661e6962507955e5e2539128af2b419c489571f8ace1f54b8f55fd867e57f4489579385864b427cac649103a3e52bc8c33f06415e3e27d9378ab4b5264ad2578da856228c77e578b821a53dabc4c90b0ff63bcabc3c2b51f260bdab44c21d2d114816902890c9feb110c7fa5785889e237ca695783922e202c9e851aba5423dfc8d58eb8ac8f206cb235781922658e4812977eab5b4b94ad69388aeff228c82f8880aefb06443268f86aef7243c454948eade30d0cb78577984a24c1aab0c2591fed440e75991032ac15dde15c845f2a5d489e48b85a11116489abbac91908560d6c9a6533fa67e3adabb9c90f114a4402bb8d6d31e7a2432bb7d75726b95db66e19260aed709247c5515b922a0acc8ad55ab8e7256aa9dac919276a41e2b3bcee30b6a16ccb3b890e9ba3242c223807f040237dc88e8dd11d6d5da63619018a8c7466472a9462ae47063cb915767889a536a7cbc90f097e22ac7cb576592320da422f95beaebf1174baf576389de54da8f6c25123d95d86a888542aebf0d0476a4da5a32e36948145083888e420aa78c125261957867a795e0a6874d0ca78890ca7af4f5c48c4f1b9e364c2abaed44b24ca09dabadc4a70d6215127a8ce311c5238bc7a8525d9d6a12e492e5377a6ee2462776ceed169a47849ba8b27164a25945a74f2f922e0f7444b4f27aa223c9aa4bd4971225458e3249162a41b48344864fdd9fba24328c1d18312195196a328918a0a3414448b4f3f9e7e3cba8aad14322a94b5e79f92d69bd737ac48c5605ac0a2442b92d72512313e367158f8c9ebf38cc7af554baa9624629f0cee927c1571e71095c69df3389c77c56399c3a58e2929ce1d24a5456e8ad89149b8f36846e3515d9146457295cd2b912313bce779890a9f433e844884f3d84963cf2b86c3d12e194a563ca9294a89b513448c538da71a24627e6cfcd12315876b0e8916a327464c48c5627ac4e244aa43ce31290d591e3c896469fe724647f9918ca007400c48c511b9dca446a740cfeb1d013bae775890aa56f096c95b53c9a7922462affc7952bfd593e3ca964ea0b34c0482c50b9a1725bfa9dbc06b276d5d6622f825124055d5e6d18d9f271138de71b8eb4a3b7174c8505205806e4812787cee50d8a070aa96c56b2a594b5696a81ce9b5b37c46d68f0e9b7b36dc6de91daaeab488c75c870b27594bb627492eca417482c48651b7832241ec45e91189bbf377c8db57538322113c45f918cae9f5d3c48957518b3a3c02ba7d685046a44927d1c8cd11a62492af0d5e11f455d367b0974b92263e9449e9124ae93222c7ea528186be4a027efc90d111e129c7ef513d8cba196ca9b4ef9921a3be4447913cae8f38c4b9f5745a4ca4602ba1c1d302e24522ba0c9130e0e3eac8b2878304fd52167188e2d114a5212b9fc90b20de3ae42818eeeae7b0494486537b921a1adc9bd513d8b2a4d12929c7351e72494ab1cc913114658e29dfc3d1277d4d3e9a78910a9df0d14a775329921a07cc080932912c244f2b9dc9612289584e357853d0a7e129427a9222a2b701ac17d915aa9fb0cb4a7e53af911600dc486513392260fbc021913328fd45468a896fea157243435885cf215540f648685cf2079506ea0d8eb2ab9b43ac48857339b2e36447b5844705d954be83d88c52aed5c862f389109f472ce4487890d164a441c7d1500f903a22948074e5d9e121c4c1774e0d9156524a96bcf2f2d25543e0408f770cc219949304de1997a4fca6e3cd991b8e3782870d0e12a1d45668ac8916a0db37348364dfd8d7a1b2c86a4e1183e206ea9a6d34d12314bfe2239386a2bb244ca158f03224644ce4be91329ba337446e182f0a76f24549db915ca2a346ec4878b3b16864542969cb7d26d22e5c9694fc39dc616dc0e1567b915659ea838cee9062d5a0e7f5831c9b7736e46dd8316aaf70cfc704c23529495a76b4e8916a15b01c47594f2f9e9e46ec5a18fc716fe3cbc856901ea70b08c49c24e7da18259c288ac64b222945be48c842d06b64462789c90b24463c4c25a90faab47568c65a51559d6648048aa51ef8fda40dab38d00d21fa43ac7e252ed89fe44529c4cb4d169e4e244869107121e4bb4b38511b8102155488d5109821243e28f6c329270546a6933832d05660c62994d32912195b0e48987130ff645da95dc25925755a8e5ba8b89203a5a8a80fcf4f23762d0c7e391b5203e5b0c5ba91a9203a550a983d24d07a20f2a9a6c4451f39525e928949726994e560809394ae5f4c04ab852f3854e4bcab8dcf6f2e3537966f291609d033c243b09122aa433b94a90515f9f065552906d2b11fa948f637c923cae73245c37f950aa0ff010414c50678582419a702c07d1c09525e14d94969d37245c445880b21e54ba67fe91d49bf7063c93054ffa09a53fa734d05b24b1552614d82a12a914a76114829b05314c869338318a2571ab42d0912aa1e7245c2ce885d211d5336101953eaa935524a665497844e4492b6ac80f2da95b4eb6988f712313c9635f90d49bd7424c9eb56d391ee5b4c485825921d637ac1618ff7014a029c82d90672431515e784871328ad5b4e47b96d306be245c44590eb05864becb6982590d623fdc774962f06be0cfc190930128e6)) (q (ReplayFast.packedGroup 6 0x3d0c85c8b83238a4da45c486af2a0652dc8e3818f0d6626cc87588f517625134bdd82c32d262454645907d285e43c48e68c5b1ffa4cf4ac891d71e0e2464223818f289a2454878952b122e5eec40f8c8b300634941618913069601fc7b68df11bde5cd418b957105ee325406380c526021f5cb3f81c91b8e3e94b4e929103a64bcc82591689e0f0924c0251698fee45a2c03c919088e01fc66397fd153a3d3c8dd91e11e8642e45c191c526d22e2448886af2a0652dc8e3818f13661ac4a14980706860b0cc018d250d3a43ac34d869f1762495cbdd952b2d262454645891719fa50bc87891cd1ffa3c1c7b68df11bde342c18b957105ee228cb379047018e37fc61c93d31b8e4e3c5ba8f4f2dfe2c9c9ba91e117064b4cb5f8c3926e646fc8e291c70586111c7e98c8b122a063c80e80a5014e4ff448b920f208e342c67e905b1a4a01fc6638b892a065a4c62090b518ba472c7fe947117120b0c7e88429031e5a1c80e80a5014e4ff448b920f208e342c67e905b1a4a2c9c486844700fe331c6ee8dd71bb65e2c6ef93d5038e2ce40638205017a07f40e9948315664ef49fc8ac72fb64ddc5a791bca8e354c46f7947121e24ddcb7691b521f2051c93092ab029e4f528dacb8918722dd4593890d167246d49768ab3248e5a8c8638f332a765b2a9c7cc4103b24e3c85a971f2d465bf49bb4f0785860d0cc028f07121e5e2c98556fd9eba5bf2c01d8031231601e48c84471222063c4d98343058651c434e90eb0d365eec6f798051e0e243cbc5930ab00b111c03f9135062e031c6ef580388be51f41b7980186e20f1c89a57ff8736448a95cc42d257137d6a1588a511463c0c8149123121e40846fa9208a0c7111483157fd92325ff48758910affb0cc4a70c2c329c142e685c8b270d62244278bc913067e3c5a85cd0b92bd224644888f4f153a0cc47a68ab1058643aca7057eb897e5faabfdc34305820c5aa45c0d729155fe64878b39220e5f8aa80d2d32d7d378e48b8de3221e4e84a805565acd6244a777c56d0ff23bba8a0c913067e525ab5ad6b5121d3e7683c89991f393e1e90b8f86a76f3e4c9db8eb6abc357847ac4ec3922e32d465b92e12bce4e847619140a5234a448099564aa7f0fc4a9f57f78d561acc49257f5abb2513c48a528f922e1fb4380922f2aca4a3c75c4f6d9b2e364448c836b1ed95fceb999216a4730db491c5691865a4c828e6d1cb239a54ec62d537fa6fe242abf8c45f2fe13dae7598f6b2d2150d64559434afe33fac1618df8ae670d2c03f822b2e655fbe7a791b4a3a347448b957ed8a1a5fae3fd85649ebf1abc27d88d71ebd3b7e0598edea3a349948e84fafac9e417c7d751d3aaba474abf4c2c328e1405615c9014afcf245c37e885b22615256a4a9692afcb3c24ab74df9a402438a6f9cdf31bf20bd2b60d3e32dd25b0485b4f799ef2244abf1cb431f8d45b6485945922da3ad2bf0d35506624c82898d131122d51f622f8f72af9f244c6d08da32f9d55069309540a5db504c7e1c0c71f853c1e0c788a90bca207c1e3825511ee1184b709429176223cc47a888128ee351c6928df106860b0c2238cc720fa54acb34891719fa30e4441888b21b254c4124890d164e027475f8ddd06da375c6269375153a342c88791e10d5e1aac7f78f4f208e098c7a18b752dfe318c80e8fd317022df448a8c8b21ca3c1c65097a32cf656ac7b7978b1d6a50ec976947d1d715f7e1619288a99b116ca6657dd85ea0bbc7f59248a8d351a448b5337922e203c99b57db831218bc4864faf92261fec7d79650afb3246422f92171ee55f5e42689db1095374e48886c52dc139ce48b859f1ce61a5c3499367225d5f565ca8ba8a94f244c11a8443294e5f526e2cdc51ba60bc2beac36d241e5e846d49122afa7113cbe8c80b114a2142ad6c8a92825526ea4d95acaf9f0cfcba657cd9eba3ccaaeece292bb95f2e74d8eb89deb13ec2a25141921a4b84af296ad241200d49ea91411f3e3bd28b1c5ed101659848b157c9a1be095411a833f07de1d7c89155dd9c56577280fcb3b121e2434593901eaf8f41bcbcf538b84b24e2a79ac8a51e695f169b394b0af87488cab7555baab6242a87dc90b21f63bbc0408f0e9feb3fd448c57c1922e202c9118eb90dfa5352bdfc2c311ee2462bdec9130e5e48b2989c85b26255eee7b98918a62721749895127a20e24329d1cfeb29e94ec69d893a3224e51dc905579f8d5e5e7abcbd7971219459e47b89189c8339048b357b99d724a842828680af6f14d42999056af6b16bcbd9c85d10162132bd8c90f021e0fbc782570f921e16b4b8757af921a129c89657ad923211147f957ab82f218fc486533fab96185c309922329855cae4898f6107de5cac99f57a9abfe55fab8fc4f72e3d3ab68098fed1d5a48babd3c4411dab0fc476a57a5a8ee222c9104dbfa8ee4ebc13b52cd8f764eb2701c90b0ada1fdc88b56ed922643d4638958d189e331c6a38cfd2946315c86496eca263449c4dc9130addb475cb7691df2e6a380c96655438d92572a8d7d1af203a550ab30c5ed2cc14a36946890aa963245c46b95d92962423aa1ed42b2879547e48a821f132a547c6df8db79b6e460280fd2e3203d5e8e452956cad630cfcb58574d92260924ba657a19be236ac7595413a826243abcfc4f52a6d5e7627a8eb8a68b) (q (ReplayFast.packedGroup 6 0x315a995d2a92b0e4caac04c52128e554567cf85a1122e10aca8a546f921a224cbcb558f92220b0c47b89189e9f3d3c7e3958f28de5fbab9dd73b121d5bf68309354a143242c05c85210ade406a8c6d4d3231a245c40f90a0ad4741ec4629078a48f113c2228852ac7b3ae4911963ca5db245c37e950aa1f3544c9c496b2a36b5c5c80e9450a583242c5589351236540667e393351e993ffeb5993351eb14e4e485820127255ac60ba81712d614ce690482ff060a515291dc91511ae45c2b76c043207d418e0cb9062a69f4c047c050b1a6de1ac4858512ba2562432b7fd1af26d14a5e76887db0fb23ae28a1c45f228652fc0528316a29b5fbcb595597ab2e4a828a5d14b12ee45329e6cb89203a2e449c8550598723b34ac8935d18ae5d5ca828c412d6e4f329bbd093299d3d367a68fc72b1e51bc7ad4f739ee64ddc48c90eb04924fc293fd26b1686563cbfc8b271eb5539ea738914a7b33d4cb5b8b27220e4f6459254e78e02235ca73927eaa0346fca804f7386624ddc48c90eb1ee64a5cb7f8b2726ea2ec48de86c5269d3dcea48890aadff5bfc3538f7312265bb461c90eb247614b429588a3111e1cbc812932f110148ee1989377123243aca48890aadff1ab4198929717624ddc48c90eb2dfe1ab45d885cf267646f4935949115615bfe59d8f431c2e4714a5a96bf26d2190c6e99491121546f67ab91af238a4da48de533f8c2a4cfa85ed26b217956466399590a19331cc864558d98e656328e6cc71219150bea1791ccaccf50bc62e5373a6e6473270ad37318b93bb67768b809c2f3bb45c14f439dda3d0a8f0d1e1170146be8f08b829eaf47847a15343a6863d5a7acd3431eb13d4e9a18b7e9e9f3d3c7a951bb9e9e46ea7a6cf4d1ea55c1671692a32e094ede9db89149e7f3cfc8d74de584ce37927c3cf87123160061e19800afbf111cbef579b84965e6a986c35926195536aa68910a4bb516492e4e1b888e54e28a2c81b22893c0e4528f02ac43588448a4eef9dde242aa3ed47d123153361f894cc9b7f22246df5689848e5a22a67d4cf12313e367148f8c9c33386470d8e171c2a599aae3ce1f2b8d454647b8918aa4723dc48c51a58f2a469277cc8f71221406e80d890aa2273b9404080c922253e767ce8918a80b3644a0256478e66591ab1cce1f2c71494e71092529c47388c77c56d58f225b5294ac64725294a5e94b8f7312264ddcb768c392a464544b7f923b0322192c3249339122643ac4548fff103e5eea7ffd32f1ffd48eea9191512dfe173c489923b0d5a1b2419890eb1232406429588a9258243ac99752c1a582245c7dc95892a554a5e48590eb26ee24641989490aa4743ac48c8f4d1562538619894e09ee7244c05080a321d64ddc48c96ed1872063ca958f73122e416cb35502b9ca656929bbc8f712213c5e48982491e2d54068e29500a37b5afca5a5501aa0252d284cc8a921315bb6b768b2726ea47848de937717623d528ded1bd17623d529bbd6ed164e4dd48f093772dfe3d3455997030da63d0c8e28b81269e2dd2b76d6ed23c23bb48dd8b3b1e9a2acc55889112056173c29086c90d6224647df833129213ea65c4901d23855bb67a196ed170247145d88f54a33f1cec8cf55adab5a243a935cf4d2375467e25d919eaddb2dd4b76891117623d549bb91bd24d63d3455986c5269d49ae4888b750c86454436185cf24d643ac77483311f5224640c788a9265e548c94b8f06aa4754ac48b54f186d253c2b76c91312222ec47aa96ed1e8646f48e28b8116ea23dc48c952312221b149a75523aa46242ab76d1e11dda4dd48dd8b3b164e3d345598ab12056548c48c57d597124074bea51bd97123d0c80e91c2a6ef3d0c5c191c4afb724449dec6c5269d5cf6b69973c9baf09cc61c5471b00a404a7cbc90f0bbe243c3648f96a6f34c049bc543d9e665bec9ae97572e25451639c939aab4338ecad04f039e0650ac487914512c250f2b77c2492ddd37967b082691bc9523e48788ab291e440475c539780da10c49cb506d922e245410f82b920d93b5610383511da94e5e0c99396a67b597c75a52fb8586117c97d546b858651ac92d933ca1db4f8cb7490ed216d472e1c89148a2070d0c86d524da49a440a6cecda31b393c7e48580431e3d42d640f88192f7550d6a1a890ea63f242ca2c931eac43235cb10538fa11a37fe9808320a00724643c988e320054cde48b88d7266d4cae995890cacdf242c25c86c9251939067209176a2d3129c72a53d9a5c6243aa51d4a327b23cca829c45f20a539c67368e71211d4d3648c842d06b6063c9a652f386d60d94b8e52918b6e38328facd971b1e364c48c905b2fb15bee79996fb2a7647d26e3c2032a7d59fe1f78f16aafb2464216957ca80b245c6ca94049be3245c0ca9093280b0874a024f079016428299ec25d2402499c0329048a2fb215c8be56938dee3ad29a5ccfd1a0243ac9a554b784a2117c1e5578f8ad61ad4bc752cd8f7e4b327f9c44f11be3fcaa81cac9158e4f8c2be8f5ca17350ac86f87691e2d601665a87df196d3c1612a9202ae775cec78257fd92321114875818f28995ffe1cc97feb00f244448c818f300e244c1a597fd2e6643ac16197bb04926012bc3cc4f122643d48e74d9d9b3a089cbc357fdaffa2444663980712260d2c6278919088e2a747a791bb23c2) (ReplayFast.packedGroup 6 0x38d486c96e1014a029c32494d11e1a3dbc82a86f92e4a245a96cd1891fd95cbe86f972f1dd21484485820125b15cbeb6e86af2e5e43ac35796dd05725b843269256ae5f246432696e0a8ff0644b7054a9a952515421e9078ae93245c4059748a137488c84d4f299c763ca2b49c1910c86534425d94f71215584eb5b93cca503096422f9280ac3f13ec32486af29a260d471a967912153ac6758961e9ecf2e44c1356dd8d425b726cbcd971b2a4d547b357639e664322b39c9170e0259cabcfc85d22615d16898907b2e89576e40588892fce1abcaed853d2f3e5d8cb098e351d7244c4b2f9692b05f60bca3f5719923210acb8c56ef868a5bbab3cd6792e5d4546ab9972ea6db3ddc0c7936ca65323a47f6871110a65f5ebeb8ee31e05373610f842b1b995d6e89b8e7c9ecb31047b2580d987253a4c06982718815cbeb97853a9deb245c6f893d6aca3597cb28583589765942836c91706be0f3483651458f224512836c25120d960a6b5b9828ad035adcb8b523f921a48fcb404e3d9c7a60d2896ce3f1c7644b2b6ed0eb2db960dead596509d0f17b4aff8f6f1d0d531ea639836b08f24342d08f9a9df3242c1a1951b221a4b6ab6ed6dd122a0acc77c9256adbb1abc27d96dd136a1524c2387ed1dea54dcbad951126524544380880b111213ec3f6975b121a235ca6086af2a6e0b0cab25329921a245c1ed9328b08f4544b6e86c5308e235c70d880b0c2a2cec7a18557156249ac5a190191c2e4714b7f8c392392154c2a489b50d7e1b3c27d8ee50d5e0b0c47b8d47308a3f4492c8fd3031e10b40d481ad191649448b181c919fa3e4403e80771dc60434a5c93b126aa342c16190471016331cb7c83312fc2438c4898c4d06de37b41728bb11146473c6928dbf2d7e3ff476594e90eb65a5c42e884ea76314fc8cc97610fd21fbc71a8fed27621be43cc93151d695596b7c9565121a0494b0180af27393c9e1b68f86b08f611c48b88f7031e54aac23c8f712315b7677286af21be5b743f698471e4e39dc40588d70e024ecc36395391dbe535435784fb1dca54e476f958711ee47a4486890b068659d408097bf024a048c721966b27fa4dc4489819d20ce0df490557bfaa7223dc76f97bf12160d0cb3a84fb0d5e506405393fd26e237ac0ce950726560df4b359794a833242c1a197bf21b15356a6a88f3283139de73b8f2b91ee246273bc8f70586245c2168fd0a767437c77296dd308e1fb479384fb0c2a1abc9d995372b2639dc79591f30db23abc8cd584792160d0c77290df1dd24b6ab6ec61521be3b9448583432cea13ec35796dd308e23dc48c82c31dbe6124bc986bb0d8e3d7c8c58e3d22c246b49d393012ae2092448988a33079462e46b880b12160d0c48c82c321b2029cb6e86af2216466498087e90fde46b4ab88fed0b42222c127918b225d5e4ec2488d71016437c772890b2dba23dc48c8edf05860d0cb3a84fb0c2a1abca8d979327264d54ab893011e4e14fc9d3857d2e9246b28b0c8d71016168444586610d0e58f28c5d09326e1612648588f712320d0c16190d9014e437c7728edf2cea245c9fe984912320b0c48b890b068659d486c80a727fa462c6f58fe7085a4dc4127821d214a10fc173819f2ae2458488e832701c6507ac24c90b0686246416190d9014e5b7488593012ae2093c6f5579392160d0cb3a8919058643640539792b08f242c86f8ee5068659d447b89190586110c86c80a7241e3f9a9f6c90b00ea4fb488e51ad9c6a46b2c22c919031e3f440d4953cadbb5aa4b6e4f65acce603277ac7ed1de9580eb018f651229580e128932f2c06442a8f4c4a712161fb493e8ef5013a47a276fc90b1dbe5242c21c45f2aa53d161598f44a777478c9dd546fa8de2432c20c81f2a5d60fe33d8677292560f633d86772fbe524ac1dc6790cea524ac1cd257122951be2d0946e9bf701fc2238dfa9e4f38f471d8ef4a3d715f4bcf51ad9c7646b276fc0b11dbd576e71e95daa2b30d9c8ac4f299e5247ac7935837a09644c2c1ace3b0a8560ce3319832a35b46b47935133922608d41a59132b067199c9508709292550264089408a463204491854dd831e53728c0c915043e10ac8c0583188624edac17c3a1074a5cea786c8d71e1a4a4a95cd2b912314dde9bb8918aedf3d64a898c392c925dbc785582d8d924dfa858ce1f1c4242c2c15ca9d26a242f2b4cc35f06d25a6448b56c997124074b64563788be58da73ed0f51d99383e80e8e0ea52f4a5c49253bba77639f2c14cb91304f4074a28582596ea46d2c11d6490fce3d729d9c90b06864ecac10d0f1194232a297bc06d25ed607e77286c303915db66e7976caec71abcbb14e159882385277ac6af1de958eea7c963ab03b10acabb56eda1be5bb2a3dc91921264e32bcdc35f2f353ce675a8f3928f5558622f9560b03724443268fa0a0db245c48a842b065241b2859c07b21653cfe980832920a950f661c8b89121a2c9c9719713287a3cfcc0ccc43218d605e128833108be4c82824c18d209160567ac96b327c643ba94ec3ef00860d1494e572182625c84487502b921612fc815937eb0270944b3c5221921a04941e89220b0230f44a5b4e09888638226f4cde921ea244a903c251240d603eace980b2b195b9e29086ab2dcd5fe67a797f9164d49fe59c927eb01b3b34ac8980baa76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246416183432aba4e1479395309c0b381472153bb99fa245cafc8de92cca4eeac1bc8f71232111c230818f2db142ce05290b2a9f70cc4a7d5357a7ee50b28cad093232951ee6cb947aa7775ab49dd5387989a244c89b9728ac7f00dc1ed821d2c7d5f3e11397ceab1f113411a958f270d5f1648b85670ad215b42b592232f89596604e9658a2db1b148b654a39886315ca5155a7a1ce569a841d08326ae4ce2b90cb9f03b22e727c4cda31b4252e26f4ce291c5637a2719ce311c6637a2afccd991b3652e26fcd0db014237e2b94cecd21ce3d928c9c8f712313aa67548f4ea22b13fc2759114a54f505c6a392a6a5b74b6c8c9517d9136220c8be4f2987d20da4c0854b7abde2e4288bc64327c155e64519578b0230494c0852fda5fa445aa5fc35b297e0fa41e694b6a47b41dc91e53e5adfa4c82913c917121a176c44585a1244e4f92b3cd67921be3ca2829d55d1f0559e6b3c8fe92dba414cb9482c308861abca3f90b52bf219347c496d92e424ed2afcc6af2dc1414e1618fe9088659e4b6e90df1872414c0c886430c9a1924325926924ea5b647fa93b52bf22e246a3881f073a242c558891719fa349483d8f1726a212ec25a84bf306e49ac91f96931676331c65092e32e761be410181fb281a5e0c5d894eb208a2c9c8de91af26d23d6cb09982926e63104b33980f23aa477c96d8a9d287a5c4c86390c9195a32fca0b93b926964fcca228cbb19523254645944f084e1084b255721922e41ec86188432d394b6e1b696fd28d9414eb6e86af2dc159feb3f8912acf359e486f90531dd2148496d5053adba1abcb7057298e5e5f2448956799fd21114326891505723f4a7f4cfe921be3ca2890c91911be4482794c5211dd24b6a7f4d0eb1fd25b7479496790d5e111ca3f82c3216a5b84326952b20f241ec32f97289fd323dc48c4f29a1be3ca42908ee925b53ca679489190c9a5b7435796e09e53437c7948ee90a424b6a794cf29122a0ad4b3c84471fd2414c48b972108be4e2c25d89a92f5e0644326864b24d25344b5191f5244a0dbc37b940d11465ef41e391a920a95ebeb6e86af2dc14e2e7f4845f0d5e245415a96dd21be242c96d80a5014e416c93496e0a36f5c5cc135721888e245415a8fe908be414c35796dd2cf2245cb9091b727160fb486f8f29097e40a4bd796b11fe25e7a8dbc45f12163c7c05280a720b649a4b7050539fd22454b6e86af28fe414a7f4d0eb122a3ca4b3c966b122e10ac35796dd28fe401432696e0a5b7242c1a192da9e53244c7948fe908be46dc48a82b524d2207cb3c89131fd24e2c32681910c863f5c2238f9d122e41ec86f88892fce5cbc9d4906f2066576ab90d721024a51ba7f4d0eb236e1924b3c864b29be190c223864d0322244c48a82b52dba437c80294d31fd241ec48b888921865cbc45093a92df25f1a9d4c44712164ea403f834b0402442488e8d9d23d65db49d297c0af5f245cb3c86af121a129c44985a12f5e44b4bd5979d0dfa216cbf39841223d5e76357979d2ae95e7e35796e0a36f244c8db8ee90a423c7a8dbd6dd0d5e5b82c23d6fb192940665a190189fe359e4444880b032259ac3268ff12fce0ae4b6e8259308e46dc25d836f06e25344aaa86f72f3e55428dbd84711ea59e415c825925765b748db97c7067e438ac23d679308e049415c82591dee0fb495d864d0322437c48592a5068a0804a2b9571200253d4bd3832b014a029caed94a920b655a47d997531bea524abe3c80b11125f9cb97906f0d5e5f1caed913d2a6e48ac3f987eb28b6195471f92d8a0ab38c4be34fb3a1be3b8c3098fb2ae5f38ac717922aacf359e4b6e86af2e5e192c29296e0acf323dc48c572fa1d65cba96dc90b04024b6a794cee90a423c7ac14cb8930515cbeb6e972f2d525b8ab97d6a917125cbc6458915198e30e468596dd0d5e51fc79486af2dba51fcb97891511ee59e482a96e10c924f4435796dd2dc21924b3c972f122a437c10098350d5e5b7447b947f2a5560d648b95ab306a3ad471a88f511e63b7cb9789152b56202c38988a30d5e13ec2a1904b109e3b8cb4953d1921658e4c1b952b122d3ca665082c3088e42d4bc5890b15624d449358f571e5212ec25f84b516762d0c80c91af2dfe47148e493d10d5e1934b7053d19a8e54ac83c891719fa41ec8238bb12dc25afc32494d126e648fc76086f91ffa4b8ca0693d1208a2c9c8ea8f5b23be5adc8f18b91304e3d946568cbf282e4ee4b8e8d0f1a4a34748fa9671302e3b8454e8d1b287a5a52794c6af2dba51fc85a844705865cbc48a84fb1226092419f93f1064238f498090232dc24e9c3268e352a5641e4a68891720f61be491197491e7e3ca474186130c2e213abc5c447058651fcbf4978b2dc254c46f792689cd71c4c45188531cd63c82af7cf53266a5ada82ad6790d5e5b74b9789150ebe092482a880b2bde5b84161961ea0ab23dc35796dd28fe54ac48b5679858659e2a75d26b1e9a40645938b431116168459d93370972553291fc90d1116168499b923eacf3244c124972f122a23dc35796dd28fe13ecb3c890b29d64a1482a880b267e235c19f952b27e20c8471e93012e923c349d3505591ee1abcb6e947f2a56245a786ce351e5153ae7f5854b0642438ca75567992260924b97891511ee1abcb6e947f09f655c4b3c83452602) (ReplayFast.packedGroup 6 0x417446b8eab013a0284051890b27fa1fec775920c9d573ab448685db1226228c78390cb04aa0cc47dc505d92261ce448685db28ba38e4a68825506621c4c451881f111644ac2d086ad2326245415c94ad2406417405080a31dd2497c8b293fd219e428c755965b22625d143c3926528f1491647b91932196063cbdd4ead9d5a117c8c94eada3263ab41b7837124ce4cba851c90b0ff6217485192449d5b3ab497d91929d5b3ab4b31890b1ece244c38988a324c659e48c9526392261fec7d54eada3263d9c756977112261c4cb3c966312161fec451887d22ed3bae48584f90a06198472d8eea9d5b0944198966312163d9c48a8ead024a498c01b83d12ede3cf4903926504364efc1e58fe91226464c405942b0e261fec15c9777281a4acc8b293210142028c8578197234d3ab68c9891506620ae4bbb890d11161684756946924ca4bda756c91505720cc40369180aedf3ca48c955478226551a828d26520a15d16ba2912ea5cb4b94bb750a392163a8485185031dd5596e48586bf248a3ac44295159a2b2245abf6c4b50ad25fb2b41c32905723c74b41976aa0732b2481c904b2cb53c7e1338298b073116c2208ed4b03b246415c981ca573492493057fb84ba5fea9e1c5d927855d7e101975e9ecf23dc7b34fa99ef251627a1cf431f513d9e7b38919257260e499782c30146028482d92589ecf246422f9838abdf246492d952aa207027488152b991ee4ae2754d1bb16863aa48d995ef1ecd4ae6c1c97652572245cc1c8f1f04a224647f4845f0586202c756888b3012495c48a4eadb072246422f82c31d5a2ec454e91bb1e3e242c558982b1d524ef4b7f96bf237a2c9ca79890d25c660a4a1792b9122e202c8238cfd307209447f48d0b26a2148448c845f0586351c66386af09f65f9c61c8c412cce603cc0591df23c64e8c3578f1f1216148495c84fb3072245c40582511232117c161833f06424c04811910b2c1a488c43994b0a747244c62693a318824b8c5c48ca11dca1b2459d9713294647fca0b93b91a1e3474b388ee11a36343468093f3288a5924afc8f892e454e8e4398db5245258349d195dc9d5b495c48a5809922e168448585210d5e235cb17908f1faa60246da87e90d9e1afc7564db5921636d47295229922e235caec922324515f9e48b88d710162224bf352b9b0722464161835f25714ef678f93bd12153c7ec1c8919031e600a921c6ff211941e6a819712a45f544489451a79d66416c07b91a6b07360e447b8919245e0b0c23096f8a45f48bc356983911ee246419f82c320f2490c29084610492513c1908915204658bc78f888b1016235c7ea818f2a553c7e48c8917031e54aa921c90b2a36490a83cc8f712320b0c2239839277a242c921820100fe43ac086819720f206a40e7522f91ee2464917891530721184a2757e7afce4a3a917c8f7123260e4917824908c24fc2917d839245e092461c8bb111ee2464161833f198e3c7c2238b2726ea24349718d471a4a328454e928b2cba1abc29093bd1e9e202c46b8cfd2dfe46f4b5f9373267217940c790bf11ea1184bdd944f06425e2c645833330523d947fe910b195a602cbe291df210232fca0b971d25e608d4993836d2ece1f9475d95bb29c94ce65d88b27153a3d3c9ba8f1f277a46f49178c392dfe5afc9b9965d19fa4a2c40585213072092447b891905860cfc663890d25c6351c6928ca116765fbcc148c412cce603cc0591df11ea1184a2783212cf2322c1998f65221632b4be29081197e505c99c971ca3ff32848ff558f865e1164190565d91ee24640c784612a554a2e47b8919122e11840c7952aa45f23dc48c8461245e23dcc1c891904924fc2917c8f71232118478f86af0a4213ec3f6922f251659740c7952a9b8b01dc6e292609e3f23dc48c8447121a60e44858f1f00860804b998ee92b1e490cbf48ef92422043478496e3122e3c0cc1f51ffa3fe4734656580b994247648ea8cad2016322c7b24e8f914a3a3a8e6d1cd301643229abd081300a4d5ac1cc8f71232118447b89193072245415a9256b07360e447b8461123160e6c1c85db0d5a23dc48c8447122659e4b5484fb306e245c2d0888b11ae23d447988a31e0e202c99b873b211e5344b708f770cc2063ca8786691cea37ec7778fecb06f23dc48c8447031e5b62c1cc8f7123211841619839122660dc48b966b18724a249de8bb1164e4cc454e8f4f121a4b8c47b891908c25e2cc149375237a5bfcb5f90470586331c6a38d2527764a249de88f712321184b54967926714eee68593bb24ae322abc5c8f712325aa435797ef29e62cec364978aa673044c48c82c3121a111c0c78ed324b23f440d881a9035a48cc7b6839b1f224984772820300fa5f74721933927a94cc647b89190586118499888f71232118416192db24ae322a96dc8f7306e246423089c12512245c96d8d0b122659ac61c8bb1164e4dd49de94e115623d34b7f96bf1ee6243401b904710160b0c66392e3088e351c69293bb031e60a483c8f5b16763f3c7d0864b2efe51dc0f981b124154cc692b8914a5b724640c792daa77731346208c5719424dcca7493871ffa32b467e8ca123b2477c9dd9330a513244cc1b8917114623dc48c82c308c22434223890b25120d0cbf4955d270a43647748f272a363c6c6f7818f2f753c9ec1f96e2a70b)) (q (ReplayFast.packedGroup 6 0x58ae875935912325dbc489890f115217941618cc72d52202c84c962b2b7e0db41b5930b12161b24ad694990b6e2ce454e8ab112164d448d9935912320d6c67e91bb16ea4784bfc92d3238a30e48e48ca12a0631345be890f17124f3480e818f24ae2e44af08ffb29d2322c8188ffd1882602c8ef8ed91762449a76ccc9523fe32a4a0b891906b633f4221904707364ee476c8ff5208a59e2b15ca9d23762dd48f097f925a6471448785e52ede244c9ac891911520b0c405909918724724b548cc71a4a540c5be8b391a16411cb15976f121e17944899359123222a44059503240e1b0ca1a92c72d5e242c47988f5058622a49d597df25225f0cab7956b0cfe13dc3f39174a40f5dbc8238d0b153a46ec5ba91e12ff24b4c8e2890f0bca244c9ac89190586202c84c8c392392331c6928ca12a0631345be8b89279a40740c7925717223feca958c8b19fa3ff49039777164e3a6c82292a7270e2ec4a28577796ea31349ac8d252ede244c48788a90bca2464161880b213230e4685904717122a74bfc8b7d2376478496993cd203a063ca958cfd238a47247fd925719163ff49039687172249642238ed3198e3284a8197772fd201fc6f78bb12616609c6ed8ddf2796386410293f8aeef2ce454e97ef2ff22df45c88913121e242c5589499302a4114bbb562b921a2c9485591070d62476c9e297ef2e2e58ac39c9663208a3fecb2d86c32d5e4f9c7e4565b92320b0c6508b75171240740c792572d6654ac645903119fa596a845cc4d18722dd4bfc8b7d17224074a288c4118ae244c79996cb21162aca76cc90f26c23b647f592c2acb73ff4b2d5175a09645d2bbbd0312cb54efe2238ee50d92242cbf4807f2aa637bc6ef910ca40f2a74bfc8b7d1722331c6f493cb176251427eccc4d12265afca7497292e42514284ac913121e12fcb1c87fb1f2e42547b78fd8aedf4d6448c8447031e245c87596d8a4c72464223818f085a0b0c7ce4daf9dca1b24485834300fe44346d75663a03a4e4297dcca1192a32a49fa8de125c257948fd93892b4d45364868b25220e45327e4cfc921b151e6a518c94a6b323dc488508b921e12fc7c495f926ba52e4826908b00ee4d62a81c9151222540c48c82b921d6495ab2dd387254d51ee48c947b2405540e47b8910afd7148436497eab02b2a74c0a96b2ad97313461c97f916fa2e44a288c4118ae244c59c890f1e665b2ca8191b2afd7140c2b397ea9e174d447855127989a30e46208c57203a2e244898b7529465b2c89396c8a41b40745c48b75153a5b24a899815a5963d64c0a8e31216d59f67258542a36f609c8db932d2685569e62689132b4e3c2a920c90f122649044855745a08e4ee28c0c4bd278559ce1288f1ca3f34fd46f092e123f247ea929c5ad26113ec648785b7115612fc3698fb0a04f161c813545399524ccabfcd1bb2ff14da670b93689cf3345c73c837728a5420e0ba817102ee05cc84150a3aa3253f669294fca1b73fac86d536da6da505a8c4c6c123114db6b508e64aa4b549488b52fd90b2215c97e8f12a53f52bc76790e4afc75f8c7a752fd8a024bf27facff5253e430669290c0ac7f347477051179dc24a7aa19cd011a3a3434a19929fa01a4a7a9e5d1371882602c62b91df1e66478c8ff93caa2ab0b348aa57e3a66a5f8a94fd0fd1f8949166548de92d4142f67a6933521794a9e8ea92bd23be4a9aa7ed1b91a3a53f47e2535384ba496c9a95333a66649129e5d1b9282e4f2c7e254fda18243f29e5d3cb21f959e69fa8d1d23cb34049224ffb989a244c8e790e726e546c68d88cbd1ff53d067a091e4a7734ee48f25245a772344295bccaf1981476665691d8a38732b46604f579eae470a8dfd1bf238547167ab91c4a373351c8dc500d9a8e403287ecd4721f94ca640a9328a05740ac4875699903e5a6277acef512313ce68128f38aebf112cbaf4ead91ee2442af7c9832bdd5da6bb48910a02b405448c4dcd9b9a2452c16d82d12154a76124929cb0030dbcc0053c38a4e4f0abe7d7cf12255376a6e8918ac6f58dc48c514ba296245ab73d6e712214d0e7a99342ab8f1cecae353eba1964faabadd75b270d3d4e7a78f52a327464c47b8918a327118447b9193122e111c0c796d8a083228c8204fc78d5e192485f57ed8d8a1484bf6547b84a651ea8c9d1931f8e092486593f09f8f3f1c7b38ead122656ac38988a3256e464c92286af1016432c4e088f32cf253f412a88710e764a7c04e8ee9222e58fc485964f0ff65e049b691652146397a94fd4fd04aa432c1988fb8a9fb3d9c8c990cb2cf2244c45183312d86524448552b79ece3ab48c992451f8e23dc44496472cd6539c48982b9256e53f4485964f219659e494f925301425c64b394fc79f8e464c48a90cb05725be27e3cead122659ac7b387131146464c48a82b9065a202c92290cb11e659e47e3809d1dd202b448591812d861fec12a887122ca428cba291310b3e4994748967d0f165cfa7e3cf672326432cb3c9682a17b42f47e3563fa42258fc93354fd85720924a7e4eeb9016220c44d8ecaa6db13ec35788d72326534475a96e10b323b949b64eaba87641ba82ecffd23ad5f36be68c94a48b464c2309245232609249f852459d5a24342ed945d111616843568f672326244c922881f219623ccb3588a32cf23c1c71c873929a2) (ReplayFast.packedGroup 6 0x5b1abf1d1bb2fc65fe280cd27f24d64062770cd1f1dc1403668e900ca183347486056679886599a8dccd2523715676ace91d8ab1b56348ec4ffd9ffa47628ead59d23a94326ac691d4a3af56748eb50e9ab1a475a7a9cf5321d15beeb7d90c8b04b5bec64b4f339e66325a8fbd1f72b4d4bf697e890aaf73190cbdc53bf8d864efa9a9c2c326a54f9619893e4a7b34f64c125363a6c65d726e9c8f712215eb6bd68918a27344e44865035a06a246279cd3e71e71423647b8910acf759ec48c55cfab9e242ab8bc8f71221365e6c88d96a7b342f49ec521f921a487c1eb94aea36742f459d91b327b25c5c4874ffba38e3fea99ad6bf2a023feab8bd717266a4d0a808c345286d4a86aae90b31d6541de9aa9202af6f551cbd64e878bde3a1aa05c90d0bb624547af937b2816128c3c897b6aba7245446b95d2a647244436196a92dc557d6afa8914a0a7245c1ad955d20a63bd2a41d4831d69502e321891509f61ac446b85a10cc23d7c44595ff0bb65174a05932320ee3ad49508f7f20221bfc84686630a625b8a78fc345049240ec78f9570a33f1ac4290919f27ce374ab5ec1af03564f52852c90d247256fc1b595309e3f0fbc0219303045a3c7a6f5c35b1bd63f9c10e90a507265af2bdbc9151efe235ca1d97b7235553e6bab90eca5f31f3c3fa87e925f158d67229634a03f3dbcb6fd36f2dbd508e16194232615434e869901f29f136ceadf836d1b654b9662692e51225526ea4d9712a13b244c45484bf0ff64274383887126094b9697295a6a1335d6c7b28c4f213230e28b8cb75121e2a748dd8b3b2fc62df455892c13049427ead5909eaebb5d748b8581f921a1adcc0f50efa57a470c65a8cb725c232a43f38f5d21de325496b96f2a4f7127493d526d846a0cfc3ae926ca17b42f4bfc581f8bba502ab65c5af11d2422e42e88a310164c22b9acca120164af27acca9d12162ac49a88f589fff2cec487890b26a23ffac12d82525c642eaa41c5b1202136ceadf836b22695f5ebeb956ea23700fc88d4f9b921a165c7cd574382125d0a801c9191186400aa4dcf891c66526a700c4f50afa14faa77cecd1eca3e24719943130515c6e8dd8f4f235e3d4c87496bf1eca3b3484a92d6ac0f2e2454e8ab11ea6581aa9bcf5317214e069c0890aa98f16dc4558624a4fb49f459354df922e222435796d71f9e537c27794c72a6d402648a90d520115ee647485b70d865ee2711ce232e354026b2a916aac0f2e44a4a5109884210f47ce5345a68a2432bd6d20f2f59371619f84471b8a5ccc02191092c0e37ec80494ef1c0236cc1f39482a24f4f2467e55c5a0163992ba1c0ff2e85407e05280a7241d45b68b6890aa46724543ea9232a27304941de91389b93202c4518dc8ab632174ad8530fa61e4f1a8dbcb271ea62dd48db901ea46713dc8464da19b323684919895f2c613f362908dd29be355746f85053a472414a820c88f20813ffe54e8ab125823ffabafc3eb2ebd4f3629086b12c5d540e2da9308ab9f1484ae753818ad24e02ae7c6c52b9d59ee22f835f2aed42ee5ba8b25268642eabb7c447228140ee124955d22bd42ee80e9450a36b32a4afc96a09e8f246405280a721265c927a6cb751e9a2df47a39343236a51449f790baa65b4cb487589109d1747848e2502795922b1c85b8585204d53b6a1486b122713a3674694ed1d1558ae06f94829caf41bc75c8e570a813f8e2818fe2a7134e247855617a6d65c6a745c70b1d16585ac0ac6cb0d7a43928a6cb39229a243a931ca9d24c55ace59c890f153a243459397ef2d653c2e54e890b15623c2a968c2c3014e029496852c1953a4b0286bd0d7122d3c66487904526ae3c6286bc43521ad4cb648b932d123210b41618fd0a1f32dd497095e52e4243e2b8acf892e294cb647b8910a6b34d6448855f5abea3ae2a92cd1d2a494d668759358ad675acc9969814a6b34d64487962b122640ec7de976f2cf62464adf836d06d654c281dd0eb26b240ec489962b2a062464222818f2ede513448785e51152246422296a905864f3492a890b097e1b243fd94992b923f043e1943aa79b246416197bb1eda0db4985503ba1d6243c2f2976f122658ac48793591232063c81d8a9d23762dd48f097f925a647145be93cd238e3fec9ac8919031e111c7e68c8b1ffa5aa4487891311562e245c8901d2a0658ac878976f189a2ce4692966b216a5e8c61c8cc729d2571403f8bb128a2449c9c397ef23ae2c94b9a8c9521165b2c0e9981f156542567c48e33286140ee455891923ea5eec40f836f2ada54c448595d10ff640ec3e58fc0b03f607c25f9540ab8b243c48586c91216243c48988ab2b8a4252893cb7516fa2e245c88919031e4074626891328a2449ca828c9523ae5cd2b15c90f0bca58ac9ac891908be58ac9ac9765122636bca1a890b26b258ac48c818f3005498e4858ab126a257826d7ccc7121e4d6448c818f088e58ac8fa82c32f760dbc6d7976f2a062a748dd8b7523c25fe49698b7d279a5374645891324c62e2480e90471156342cc018a9d23764784bfc92d3238a471c7fd8ffd19fa2df45c88ca1189a244c4858ab126a25264af09031226e4e1c8ec91df23c62ec4bfc8b7d172257848188ca1189a244c59c95131886528c8ff8c95282e32a4a8c8d1d222e346c6868d0125f64fd4593977b2089))) (q (q (ReplayFast.packedGroup 6 0x3a5ead58fcf26dd4a6698582c325314c2e8758910a533244448796e71bbe244c48a84fb0d5e4a646ef8911122a23dc27d86af04aa55c498088712c1a521c216957706ce0d949855299a5323a6448b934d922223dc9a680a5014e4ff42169576a69b0d0c86c4e99922a1abcad58fcf29a25b84772818f24355b9e16189111bbe2454489890b0a4258e4b2788a322c6245c98888f72dce244c48585212c72593c3fd86af09f6228c389967d22c6245c988902511ee1e447b794d12cbe1184b7096dd22ca5cfc74c9247031e534ab73d6e72d864d347f456e79216148498886af122a13ec48988a30e261fecb3e964f11ea417cb2f86492dc25b9c47996dd22ca5cfc3bf8e970f02594a8b1c6af2b563ad4a6896e1031e3b948b153119216244c7cb9310a1cf5984ae98eb4ab435984749d6d51d69458e2239162acfb38f48b28e472cf94cf6290891509f61abc46b95d3267a3a4a921c91511ae490a7bec71326124eb47718f7d2f595edebdb8fe89ee322944058f70a533244c3899298a437245446b84fb0d5e3dbc80f8eb5287602048d28eb924364f4aa43c915122e528446b9486ac6b58d4ad091909ee355b4a4295c89bbf24446ef891121d63dc412490e717620b0c66389111ece243c2f288a5153a5fe459c8ca10d5e46ec991944f2f2254747fb96ff237a245464593012bd6111cb5f84fb2c1a23d4479922729765ccc97f9555014e342c90c92171bde207c1b393bf231a031c05e891719fa537c78c890d164e2acc5638c3925964dcc877522792223d9c48790e7264623cc47a82c32a3a3dc4a27891509f61abcbc893012c1a442c5d88a9d2ff246ecb7f96bf088e57ac64591bd04923fdc19f8cc70bca229459c8ca112162ac49a886c9217e063c811952d0ada3c6493496d9216a463483e9227250e528448b8cfd164e581c61c9367285e38548f38d0b2c364c9ca5387e527ba56926efc8f712313dc648890eb1ee2244447b82c324ad3dc648890eb05863dc41a190d925a224447b3890f114a17944899323088e3dc403f82c306864364b5a8ab321ce5fa4a8e88f7198e245c67e90c3208e3c1c61c8ddf176224447b3890f0bca2ce465086af1dca02f48678ac724d2526c8e24ddfa4b237be03f8def1bbe4c2ab5ac90f2d6a063c7e14f7192223d9c48784470586547448a90e7122623dc5d88cc70bca229459c8ca10d5e242c55893510d9242fc7cb94992d6a063c83e92410c9649a4b6c90b52cd246347f5977f122e33f461c90d928ee411c8e28d0b0cbe0e6c423836d1ee245eca6c97a124ca559a873c91104aa439cc0d890b2fe643ac90157f39222439c875891509f6606c485825505863d9c48785e50d5e5e44a8e955322a24c04af580a71c725cccbf9844724325b649df8917219e534474295d2b0370b0c7b3890f0bca1abcc0d8521217e43ac4388191289e5e4422396d9122a408c98084fb2c1a5282873c91121d624447b3890f12261ce439d94d104aa0b0c357951d2bd65b8422393bf1fcd421e48b85b7114a23a4b009087261139662278e58a193313448990c923aa439c97356fb989a244cb5396fa9ec7342c851549b8736342ab94c4470f8249daa07c329281d6036b17958ca96f5fbc61c91bb2fc65bfcb5f91bd26e62e24a5b8ea9301a4b9cb94949b1c2536ae21592131b563d8c6db9034a427547c9099726a203477c880540f8492503aa29d6a128a64302816d02d121d4b2e59c8a9d2fde5fe4487982925962ce454e97ef2ff22e24a4a982929f254dab94d8192e513f8e48585671fc5611ec0c9846a60b3a84804568986ca0b24b44558d922e235cba454a1922e202c91455bda3be56f288cc37b06fe4462a7ed1e51e8253f2874d0e929425632c11cc4d1226322c48a8edd202e32d4970982323f54de612482c31fee4de4bc85101a57a56f6a0b90a2a6674ccc8605389a5c257949c491faa3a3474448a507992262a74a3c90792d4147467c08f7f23a15f4ea6988292fa55826b048e2f23f151e66269478ac13322c48a93f52c1247e662691f912253a4e74995bcadd715a4b7550a9a152269c88050a3922e33f482390a2ae37403c7b7579184925e42877ce1523cd471654e91bb164e3d3c8d791c51ea65afc7fd8c4d121a322ca7490ef2e36505c7fe8f31214543be5938a9d23763d3c8d78f532d7e3134a74890d19165c6c48990ef122946ae4898eb520be3de2c12d51104f559964549498a3cf4ba4b8d91df257a505ca8c91e723723f1487e96652181449648983e5053e4492be6d7cd2e8958be35b962e9c275a848bc95c51c255beebb190e72df53cce79990e730495f2679897c8aea35464a958cfcae53599cb94917923be478c8dc8fc521fa4304a8c94172b8a5a848739846a0ff4d0483f54b7a17a52da978c90d25e25d4475c4ee19a363b828bcd00b20b9520e9f394829fcb24442e987ed1fca425c44f94aaa1730924a39833f2171582e133960a9c6f38bc718833f2bea42e619983209c27477c70950a3a3c6428a709d1e31c255f268f394fca037242c28686c51c0657fcad587fb20364e04bc4856b2f9242e43b187591c6e3b2ca6293672b023dfc37f886f22f15d764878b3b25c63f6a709d1b9282e3f14a8c90c121f95d1665492b7282e5464ba291b91f8a43f470990c09b6736cc48c51d991ee2442b63cd911b2a) (ReplayFast.packedGroup 6 0x539424d930124ca1bfc88595691c02245c40584fb1c5e3b1c87092289c0324443578eb91c024e4a98cd52d1fde46f402182012dbe245cc0f89152e1e0d1448895930a4e09246ef931906663e4298cc915122e235c27d86af221658347c093192ad2521c76390e19ec251dc87051bd9fde46f41998f90a37b2ec454e91bb2ff25bfcb5f890f114a2454a9689112dbe149cb878ab3122e607c8de8b3911ae33f47f783452b2630e42f78ebb049243d45c48ddf11ee43c427d8c8b198e1abc85893a72c1a2c9c71c8e3525965c347758f6511e641748ef916b0f2e275492194e524ca438414d96c128625c4cc0c96a11cca505c8518d0b21a64c0c90b516b921e24547c0916b1bfa5042b87cfef2a5a2444b6f89152e1e51fc1998f90a8ff149c47b86af2216153ca3f952aae1f377c4888fef2a5a0d14b6f85271d76092448b981f2e1e080482b8333289255c406182cd1f06485c08681c3081648dab87cfef12225b7c29385ef1bbe243c452970f24de0ccc7c8526f922a13ec357960d1efe49bab16c49b2c59415e48a905713aa49baa96d52d122223dc0c7952a9ce7242c29385ef121e229436484b92e1e5722a96c911122a5b7c48585271fde377ca9689d524de0ccc7c8552dadbe24446ef890b0a4e3fbc82b83331f2149be48a891711ae202c47a84fb0d5e442cb06926f2a5a490c837856d2452488c73991c126cd415e48b880b11ea245427d86af22165834937952d20ae15b491487d326cd5b7e48896df1d7e4f3c99e8fef0492377c48a88f708c2595c3cb955506ca10b4abb56579222377c7f7933d279e5b7c23086af2cae512c486965f0492245427d927d059a0d948a895712526128c9a7527d92223fbc99e93cf08c2092447b9556a8973afc1a288f72aba474c0528e6eacaf2444b6f881d121e595c4868fcf280a244423093cf1fde4cf412488f72aad5b7e48890eb279e3fbc99e8249122223dcb6f8ec12aad5cb648a87d12e595b7e488936f2dbd3d5e5c4901d1ead5b7e4888ddf122a3dbc9e78fef267a1abca688eb52dbe5b8475e911b27fa2454a2582c32525512e48a84fb1fde512c6ef511b868a029c88d51bd953a46ecbfc96ff2d7e46f4a179373259649f461c53cfa79e43ac48853cf922e4cf448893cf0bda1924b3b9408a79f24546ef89111ede4f3c48b891511ae3fbc27d86f91e7e3e429e7d36f1d6a377c48b89151ede235c7f7891109f6192ca2593cea81b47f4a0b93f529f9512e7c887b328954cf648890eb26793aa65c48ea89f230b0cbc8533da67a244447b818f2a554cf648589110a42377c48a84fb0d5e245c46b933d0bda1924a0485992dc23b8c0c78f771dca3e42880ccfd20ba440299ec915122e235c485964f204a148447a84fb0d5e3dbc75a943b267a1be43f7940d247641bc7bf85431c7a391472395c922fa3c927f7c91121d63fbc489873b1222149c94c88f70d5e4d34c1496e725323fbc9a68ddf1222387c74c5829921a4f0cb6e947f2a554d366ef8fef2c722acc48889152b2630e4489873b0bde3aec9a68b3b1e862a748dd97e32dfe2ec4b5f8ffb25325b9c4518c4d171223dc8788c8b198e245c67e981f1e0e4b8c59397ef30524e1c973905d20f2477c73294172146342c0899547241e51927f7c91121d62444b548fef1222377c48a96e71c961e547b790252cee50827f7c90d25325b9c4888ddf122a244c725879511461c4c7f790251be25ca27f7c79522c5392e48890eb1c965b9c7f7958925a13fbe48888f72a553ebe7d789129d33244c45188f71d323af4052905f1fdd3da671e8f689c972444b5489111bbe244c48a89172b565344b73929904021abcb7096dd0586244c48a95ab29a21c4c45184fb0d5e3da4725824f2b123e2c90d8feb1d7e5422725c9152b56534446b95712602063caea965f24353da6b0683332ae209547b48e471c9646629a6c91121d6377c489871311464d348a9873b097a1ee48bb5153922a377c9a687950f2e244494c96e712261c4c47b8f6f204a3f3cb2b8447122e2434a69955d07b6066490b93fd2d8e08748a983970f82403a9a6d6e725324d3474b4fef92261c4c90891d31fd645dc9e48fe8aa530d0c86c4e99aaba39ba968d2d12aa53a5e4898ddf12221794451891511ee245c4058fcf1d2e3a6470e8ebb0e76571ca94981f2efe3fbcb86904f2f46044caa3920f28c9413e48a88d72876539c100871309f657d47bf833324764d8c93288252b1209d4923904f215d3a6648a89131d2e3f3cad5880b11ea1c4c45184fb0d5e3a64a688e2b1c5259f497c901f2dc223cc3e386bd0c225a3a94cc91121d6244c94c873b121e377c4518713097a45dc3dc96e7269a244c6ef88a325321cec389890f097a45dc3fa89110bca245c77588f3230216b4a08949d1d62422a8c0cc8b1bbe24548788b391e862a748dd97f92dfe2ec4b5f8ffb12264a6439d890f12224604486959318722c9cbf78c4d29d253bc82e8cc719fa477c2f289172992235ca1d880b2c722accb7392cb25ce228cb8685272be65444a9495c70e262e2447b84fb2bea3dfc199923b26c64994412958904ea491c857975720f23994a0b90a32902342a84acb892d42425483c534d85864d3294cc90f1222377c48a92991ede3f3c48b89131d7e5b9c389930b0f82508c8075299922243ac48896a92531)) (q (ReplayFast.packedGroup 6 0x1c4cb7b920304aa094cac497111fde5bdc901958904a609546ef89130e26228caf5891110163b2c445890d11ee5edc8bb8feb23a6546c83b5711922e23dcbdb971922ee0294b8856f79bbe244c38988a32bd63fbc15c83291762331c488890b0ff65bdc59d9717208224446ef95eb12165c5cb7b8b3b1226228c7f783291762331c823880b2d76458ca5689111bbe242c8b189131016228cb5d95eb1fde0ca46638ead1b562444479890b1d5a313454e8bb11562377cb7b8b3b26a23aa4489880b11465aec61c92e7237642f4b7f96bf226e458c6469591208e3d5c7fd87fb0a4223d467e973f12223ab4bfe573f9a163fa470994251bd238cc938973f11b639aaa56cc8d121a2c942ed8f0704aa52b4a5b8cfd303a0de4a8f5041922e33fc820921107b6087c48987fb2c721c4c4518329303a0d6c7f4968322ee3e2c7d597410e72484cb289566a08360744868b25103e0d6c2ed90411fd245dc7c588711b9a244c48587fb1f162434b1c852111461abc7d7962f2cbe5084730973f2a223b6a6e6cc8d1b9a39e4a5b4edbac4e48d2a5bcc4d153a2ac448593511222244ca5b97fd1a1536ae10f83db242260746d5835b1fd25a0a8b1c9132c721484b279162adef58e448986af0bca42fcb7b935aabd724448758fef1222243caf5890d1db63c1448b92032b1223dca954f05914a202c8758f0523b53b6e4888fef1bbe4c8c7db944eabd724447f795eb21d6513aa94d41729f957ae48890eb12225aa44888ddf26463fbcaf595292406365c1298edb1bbe244c389890f1fde2444991952924060954aac8ab31ed23234ac495eb153a46ec7ab97f92dfe2ec4b5f8ffb189a17944528b390572331c40596d71e0e532461c8b2729d24b2cbf794ef25ce45e484a95c5282e47747c397752f0a20a49d64edb9db6245a7c3d20304a6365c15c90a31a163e1c1b69530aa5343ac4884f6989f6243caf589111bbe4c8c48988f50e2617944528fef05721abc9018d971ed2095412995892e1a23cca9484bd278a51047c58feb0fea4364052910d2e325eb448b880b1dd653249418ee50d7a3ac4b7a8f7ca5074644941844f11b63fcc6ea93671bba18e489d5283a75a3fb431c92831bba465aa94d2032b12094c12a95eb0e260ae4a9495eb114a1abc40596d51f9e534480f8eb52dc23af48d28ee52f5a426aa94c9172e320294a945323921614849884fef922224547f797db12164c8c9828e1f1c42149cb0284612dba49ec48893051fde118475d93232fb6242c47b9593068a60bc48b91d31cdd49ee486927b27860ccc12a82c32ae1474e6c980a523a560be7f797db121624446ef93232b26010c1a28249122a4c1429386af0bde4cec4798e1f1c42581436386bb1dca23a4405982f1ebe1b1c772846109f6228c38995c72e7660ccb0a95793076412c7a4582fb05e5bd4beb8f0922ba19dca6156f5a0965bd47f655939222377c7f79323260a17bc4798e1f1c425814b6e86c70d762454ac984611d765f6c48595ff11ee244c45187130e76571ca0a93c322ee565c3fa8ea31bbe23a44888f5f11ae3bac7f692969d473a8c40f82c31de93a8e6ef89112bfe190c47b84fb0d5e5dfc7518f2f2caa2264330905323e23cb4adb530592224c1487596a8a60b24446ef8fef26462454aff90252fb6242cb718ee50d761b1cb6e9305068a010c853930508c259841998f90acc324447f786af11e611846ef93232fb6242caae9661122e0f6c9828043068a0924b7186c70d761b0c77289152bfe13ecb06972d12223fbc23097db1216377c99196e32cc22454aff902511d223dc38995a0ae5b60bcb96889b21aa456475f94052075456648b89151ede3ad421691731d8249948ac915eae5b55741ed8249204a23a448a84fb2e5a389c75f957f20763e0c78f572d91d224547b78eb51d821c448af884906ce03ec2d791d0a14f243499293ff21d623cc7b790a706663e42853cddf0e224c9448885db12162454aff84fb0d5e442cb0690a722665cb444d915d2012161c175911cae5b377c48a84fb2e5a1c444748911109216bc7c08eb924f223442bd8e7f255e3b2a853c8a320be429c8048ea11d3e1dda78fcf092d8d5ceeaae804307de5cec0868f831e3d4c167f789112dc61b1c35d8ddf2646598448a95ff204a23a432184fb0d5e244c98287e90fde45144888ddf1fde4c8cbed890b2aba4c1419996e32dba598448b88f708c2578cab8824f1f163d1c82c5145921a176c99293ff20be5dfc8a290a728ee4abc932879d0f364afc3308ed11f3e21a48a755e3859e0b347c193fd1c860434af153059226228c4888ddf1fde4c8cb7196dd0d8e1aec48a95ff204a13ec8859305122a13ec48886af2c1a442c6ef89130e26228c7f793232dc65b7436386bb2cc257fc81297db121623a447b846111e6414c9755305921a176c99288f31ede417ca0a90a726094bae48989151c1655bc7358f6f282a3e0446892eaab43228c33b905310915986bed890b122a57fc27d96612b42502c7b78eb504aa417c8738ec112261fa43f783450086512477480a5221a5b8c7218ee50d861aec36397b126514c8e487846126453fbe48890eb12223fbc47b952d2e1e0924b449556ae1f5c3c7f7952d068a244448a96df2b26149c1248ddf09f61abc48b88d7303e46f4100804326321e5c4ea91512ae2) (q (ReplayFast.packedGroup 6 0x428c685961b02263db411a836d21a241fca6d52f1a77e30e448890eb25e2242c29082c3088e063c48a932d10164954a9597cd1916328454e91bb1bbe2dd48f097d51d16472480e8b891562242c9a890bd25364e449b992f1176251447b28ffd198e063ca958cfd23be0b0c48a932d088e4954124833f2b1e3854a6686c90a42202c9368cb5196e52bc3f38d0b2e8a611ca898f59164e222c9e68fd4a4db09247fb8ddf031e54acbdd901d153a46ec5ba91e12faa2e24558890b26a242f494d939128a23d944528e8b23924dcc70a84471b423284663932d1016411c880945324da60648ed96d0af9b2434855888b21723f52978d0eb1216244c25f8c4d0d9217944528ddf16ea2e2454e8ab126a242f494d85210586111c0c78915265a202c92a952b25e2377c0c7952b19fa5eec80e8a9d23762dd48f097d52722229474591c926e638542238da11942331c6458915265a202c8238bb128a23d949738ffd23be514c65a8cb70fce5f346858f6d071e5d0caf3939f0b5a189473897a502a63812978c90d21561ac444591db2e724bc412a8db4a8a733f47fe91df257a4404a0b8d0b27720e3c8dc97431f8a52e4a2990fca77f23dc48854afabca36841f78113046a43447c294af07525d0a70acddf26b22444875944f1bbe4cb4405890f26b22dd45c48a9d2ff24a6c80e91bb23c25f549c889111c2a3a2c8e388a52d765e1c9df97312f46342c47b90c30e9a1cd4399874b122a22243a293c9300e2acc87a8c4f1232063c8758bb128a244dc87885e5191642648eb88f311ea331c223952b058641f467e969d23be409c85195e1282e544cb088e64ae6324444878e1511ee377c99688a521861d343a5891511121d149ac8b7517122a74bfc929b203a46ec8f097d527223a2c8e3880b2d765e1c9df93c904aa43ac6d95807921e229429086c9300e466481b9730a793243c2f288a5265a202c48585210d924d24ae597072f4616b49e48e7120594efe645891511ee24640c7932d114a430c12a880b11e623d48758cc70e961d342f2901d1942111c7fb97bb2a560b0cb54907d17624efcb4e945124da412c84c853d28e2440270acddf1c2a24449ac90eb289d38564888e1511ee246270ac911031e23dc875952b122243ac47b8bb11c293d067a091b91f8a43f486096cf23ca449c6854e1599fa331c6ef935921ea30e480e8a9d23762dd48f097d517125fe494d939128a2385474591c726e62454ace90f1121e24442f28c8b265a202c84c91d723be0924452844705865aa47c88ff724aa4c04931807f1b66342cbd190a3282e3994b5092e73032313ca8996b515665accaf09739216d498e6ef935921ea30e480e8a9d23762dd48f097d517125fe494d939128a2385474591c726e62454878890f12221794645932d101642648eb91df114a411c48592630d92544cae598192d423994a0b93b923723f1487e90c123ca4fd48fe96c529321fecaea87c31f8156766ef818f1916245480e8a9d23762dd48f097d517125fe494d93911d16471c61c9373121e24442f288a526b24cb44058ca1088e5674486914d21561ac447b8f07111640c481e8cc721d6095484c90452d523fdcbdd96d922024efc936559d9222567487591d8ab3b377c80e8a9d23762dd48f097d517125fe494d9391121e24442f28c8b265a202c9ac8bb128a242641618ed3198e111c650818f1d16471c61c9373114a56746ef8c39203a2a748dd8b7523c25f545c497f925364e444888e8b238e4dcc8758e4cab3b476c47b90eb11ea23cc59392592b3a5cccbf4807f297654c46f78d0b1bba376c0fe820522025a7c90f559d9222243c6ef935904920b0c92c93bf16722a74bf78ff7194243d480e91bb16ea4784bea8b892ff24a6c9c88bb128a2385474591c726e61794996880b213256746638cfd23be0cfc0c788a5208e242c558920d30325a8465491c31dba428c9dc8d0b2c3646e4a538fc52932551487e942d266547661618447031e4764a694e4d9bbe407454e91bb16ea4784bea8b892ff24a6c9c8890f12221794645932d10164d645d8945121320b0c1248cc71942063c48a88a52d523e447fb93011c9a23dc4884e4da4b24efc47a88f324da4404c0290811e324d5c72695b3232245f471d97f70a7949b6161833f088e342cb0d94a70ebe49b2b4dc4470e0224347c882c304e209cc92a969a9dbb328476e9389202d5d1e71497469bbf24446ef88f71231377e6ef89111fde0ae4af597db12165b8c29385251dd251d481296ef1226228ca598ddf1fde57acbed890b12225b8c77496ef1226228c2938525204a0ae419490eb27d6480c86c970d1fd65dac84389112dc6149c29290251fde57acbed890b1dd25bbc48988a305720ca49f58ddf21d643647f587131c82480cbb594752d9651ec4748f3510b65ee2a3dc90f28f63fa2843c917043e421c86b8fe9121d52ce48685db264a417cbbf8f0721d651dc48b920321b2087c7f590872ed6243c7f494b3072a4052b71d5eb2fb6242c6ef8fef05722444b7186c3121e5b74b1990eb11e6480c6cb90111fda3e2c48b8feb1e8e43627f6cfef2bd65f6c48590111226377c48886c3121e5b749018f8b0fea1b1c35d8fed28f655e2af5c91121d657aab72c2a1006a5b92af5d5eb289e3fbab7bcf65220157aeaf58fef0572377c48889131146) (ReplayFast.packedGroup 6 0x3ff4818932d19fa44048ef9745308e5d749ab84bf298d60e619f9031265a202c65a8cb725c24e7caf387e71ec25cacba68e2b00763c24bc697c29f3723dc4884dfba65a37ec44589131146242c818880b12223b2c39c919e9b8b3284879939f220137ee2308cc7058624445d888f7138223d447992572f93244c6ef932d2cd630e454e8b2729e62ac4485935126b24f6481886c5058646ec5ba8e8b23c242f4969890d2686598c7fd8ca1208e245464593871ffa5b3cbae84bf298e4d5c880842d1fa15b3e645947919524adcb0494172d9e5f2270acecd2201401647b8918a06340c448888f7123140c64889031031e10c447b90eb20093dc63648f70a06340c448c88f7122140c6818932d122259ac4898e151bf6010c48a87ed101637141a282492c8e3e6c70a8dfb20624cb4488966b30713e6e4868f9b1fbe176c35884a726de460c8f79169212e5c1ca15954e9bf740c44888915121637ec4859031265a244448a8521031e222440588f721d6449435892eca24b244487588f71bbe40c4996966b122624544858e151762331c54e91bb16ea4784bea8e8b203a2e245589351217a4a6c9c891c72f0e313c892913719165d6c87a818f164e3d64a8996a721d25a84b0e8c8b2062377c99689112cd6244c87a8c4f1712385448a890b224a2ec480e8b75164e3d64a8996a72d422a748dd91e12faa2ac49a890bd25364e44bad8e8b238e5e1c89b90e921d623dc9718cc70492411ca1c90f11cca43449fa91fd23ee3e4459d8f3704da5fa2a1cce15040607ec48890eb11ee3b4c818932d2cd6244c0c789151016111c19f82c31f2254acb43907d210609c41368273232e50e4b4e8151228d5876b0e90f11cca505c798976f058654acb0d90a2ac3b244447988f521d623dc6ef932d122a40c44858ed3153a46ec5ba91e12faa3a2c80e8b8915624d4485e929b2722471cb3597871916313c70a8913224a5d6c0c787011016411c6508447299a5dbc161952b2f76368483e83e72c3a568ca294dfba65a14840c788891016243435888f721d64bb622382c32a5641f4976928eb073244cc1c8ed31bf55fa60ae8efcaedf244c124818f2edd40c6818891911ee2442b04cc8b2c1140c648890eb1872385481897e9277e24446f7951a9bf7010c1248201031e111c6fd97cf24a2450484283e72c565b926f7d839068a010c1248201031e111c1618dfb2d0e37bcac781d12b164d041f38298aa3724548788913189a546c70a820119164b9c8e496a11f1257e4b9151c9a5ce377c0c78cc7153a46ec5ba91e12faa3a2c8e48c8b122a385416192751fa25a1ca958bb11a1610a49ed8cfd2d7e473ca748f6521d256f2a8dc7131146377c0c78e15203a2e24996880b16ea2a7422382c32a3649d4a7b96a924ee2ec4a988ee311ca514412794c3253655c47a79301164e1ac4479924aa1a3331ca0b8f311e8156f673295bca0635fa49df8911187243ac818512596ea2a744859351156242f494d901d17625142818d031049243d454e91bb1bbe2dd48f097d51d16472480e8b8912164d4455890bd25364e449b9891521e2063c6638c8b1c2a111c161833f2d0e54ac7c88bb12b1e33f419394511eca41748ef91251bbe063ca958cfd198e322c54e91bb16ea4784bea8e8b239240745c4890b26a22ac485e929b27224dcc48a90f120622ec4a288f6520ba477c1618249067e563c996844724aa5eecb438e15299a23d429088a30ff6270447990d1121614846ef8b751ffe3d6436497eb2b962c9a868d513308e3994a0b90a31a16586c089823521a24d04ac582991d9e437c020942521f6483c86a904b263a36ec46d8ed11e1e0764aa05125989e4b9cb508e65282e428c685961b046a449490e9496ab97572cba45031a1d6377c70a818f088e3684161901d153a46ec5ba91e12faa2e244859351156242f494d9391189a53a44898e8b23924dcc48a90f1198e322c996880b208e49547e896872a5610a467e93db1d9a41748ef903111e6242c48987fb114623d4290932d10163f0484e90890f96494cae850319ffe40c497396a11cca505c8518d0b2a7a063ca958cfd2f76331c80e838f2e862ec4a5c95132d425924732940caa7b24349e697391d365d24aa8971f1dca0764a9e53dba7b64f7c7c495f9243a5c8abf4c8f712214efe488818f1c2a111c16193bf04025fa447b90eb1bdd4efe1618ca11222331c54e91bb1bbe2dd48f097d51d1630e48e48c8b203a2e244858ab126a242f494d939126e64efc9788fff20623d947fe93f904920cfc5d8958f2a26611c65491c3282e3cc48758f6ca7f324448758c391bbe2dd45c48a9d1562242c9a890bd253640749788fff2062313497389131146322c65091bb23c25f5474591c927224dcc7b28ffd16764b049df89110a420b0c223818f198e245470a932d208e49547e896872a5610a467e91df27f2322c6508ffd198e377c0c7952b19fa477cbdd8c4d25ce38542238da1122a2e24996904728a62ec465a8cb721f21f9cc238ca92386608c8fc94fca7f3243459285db0d624f347838e9b2e9209548229023257a440419094171a160d049dc8113237243445d88fc527f2562c97290fd2d424fbc8fe90c1236247926f7cdef2f7537161a182c3031e244c12494cd2b1e37127b6c33f1c2a533412482c3088e063cb4397bb2a56))))) (q (q (q (ReplayFast.packedGroup 6 0x221c54e91bb16ea47849698bb12d7e313448889132cd630e4a749335123240c422788dd11ce3f9c9fe90e50d761aac33996e09dff56c49cf935d1d9a44047a388291dfe5b1a872cca121ca49c470a4fb191ee2442a81d5032a462442a81d503121640c47d895511a1624442ed86b10d8a148447b8fbf28064e3484f89149e8346ec5ba91e1217a4b4cb5f8cc71e823f6cb535503aa06548c4884fbd922658e4ad58eb49e835d6c95e94171e625a8465493f508c23d02a81c90d2a063ef47d895511a160cfca3a915b067e554468582351f7a242c8188fb10a1a23a4996880b2ffe59fcb95974b1222437c76282a30d8a148447a8ef3251a50fc70187c50f5e15a491197070b5e215444d8fa32c8a23cc98e515b922a10c4194915b2e563c72b22c6911da15ffe19f890b2062243c36984612b7e5ffcb2289109f7b3ec48188fbd121e242c3fd932d2d96143416189110d8a1484bc497ed2b9e511cac097370eb215bc76497072dca60c448a55039f622434a818ddf12164d6481889131f7a4cb4b6595511a161fec451850d11d2202c16189110d8a1484bc494472b024c4c86f856f1d924c242da8fa5122a10c419493b7006a05d489f964320be3af4230920e9f4b406c4894fb19f62246447b89109f633ec4aa88d0b1f4a0fbc2218f9b05860cfc840974e9f4b3e6c48589131c4b4cb44459031101624442ed8efb233e3894bbf5685921614847a54fb1aaa2342c2218f9b121640c46ef890f26b23ec42e986d3046a4ab486f82c3067e5a147d24f9b9f3654e44884f9b9f360b0caa88d0b08864d0c11a833f2af63d841768461067e08d4adf8ff71b760db41b583991d6636a414c534388c255446858f9b1222331c16184432b7e0d6c1cd8cfd24ae5aec48a56458bca5912b5dcc4d1bbe4cb4405891311465aec61c8ab1153a242c9a88b2729e62ec48db92e723762dd474591e1217a4b4c9a1890d2cc63fec81895cf1942411c6458fd91ffa477cb04903111ea14843628ca1265a411c25f85e511e65f74a639357257a505c9dc91b91f8a43f486091e527ea32a4b508c6318ca57e46f496cd26ba1e249519223205e4fdc3188fa32bbd5826bae94791952582495b95289f3723dc4885551aaa2548c4885551aaa2242c8188f9b1222176c35886c50a4223dca018fbf2f020ca415c944d05c60c82bc0c90b122255447cd8915213f40c46ef932d1df657fc84f85db11165e049e686c50d6214844058fbf280623dc47482c32d0e0cfc85c958f24465dcc7ea842d2db255f488c843f261e0a8c9a095492e0e38442d7948d2f653f56161932d1116202c8798fd52e0e41f4151930ea91b1c2c388948d1fb95dce474890f2ee6500479a5551aaa2548c488555188c23e6c6fd955112260ca47c84f1d921e063c23082b908624ed478e530f92260cfc174974a9e3b0ae4194903111d20c8478e8feb1dd24c3abf2d72b2fca5d32aa8cf9b1bf6242c4869031265a5b2c7de901b2a06244436285212f1255446e490df1d9211841948431271a0654907c90f22b656fc904920f02463f82a81c8f7122137ee6fd8f2b122137ee230890b122a43c46458a9d164e53cc48691bb1bbe2dd48f08ab126a242f49698e8b058637eca8190f52036313c6638bb12d7e52d48db942f226e5d6c8eb944f1bbe2ac454e890b26a22c9ca798911122a37eca818bb1236e406c62791bb16ea478485e92d32d7e44dc87a8e8b296a50bc8788c8b2eb6475c16184612f22331c29090310d8a0cfc28688e9265a22942db96eb031e3bc48b788a5260240c4aff85210d8a4cb4b23961726d609b486193e7298a4bd4ba587450e9a3dfc7848f111cad45be61c92e72d423994a0b8f31214645bcb844ef19222242c818818f114a24546fd95031762331c36289c12036313c19f90f508c22ce477890df2d1654ac6ef8ab1153a242c9a88b2729e646dc8dd8b7523c242f496996bf226e3a2ca5a942f122a43c4645975b23ae0b0c486932d101633f48ef90a3282e3994b5092e72d4e30e47ed888928623eb4aec544faeba5a9cb508e65282e3cc4851842d1fa1406ea81890b20624cb44058fbd121e24444e088f50d8a148480d8dc8aa07242c818850d11d24cb440589132c72228c3fd95ab122223d447986c50a424f9c80f92fd2a0537ee47b8910ae135c249874f9b9f36246447b8910a61f242c818932d101622942db86d326c24c3a7cdcf9b1bf61184a275805a13244027cdcf9b191624546fd90f5153a46ec6ef8b7523c22ac44859351217a4b4c8188e8b198e0cfc161980508c23e448389301176251ccb5f94b52102313cbc38911138223d435886c5280654ac488903112161ac47e68653279a377c9968efb153a46ec5ba91e115624d4485e92d32d7e222c4058dc51faa5d6c76688cd22e253a47f28c38a1034cb4445890b2062202c4518911233e1ce47655805858637ec6638f9b191624546508a9d2376377c5ba91e11562242c9a890bd25a640c47458b2729e611845d896bf296a46dca178911138223d447986c5300a40c448586c5153a377c558935117622c9ca7991b7121a0b0c663932d2cd630e4ba2842d1fa16016627975b300a44042168fd0b00b40c465a8cb7300a4204c1c87e70fc2243c45295d6ae8b328454e91bb1bbe2dd48f08ab112164d4485e92d32d7e3a2ca5a942f1eca) (ReplayFast.packedGroup 6 0x40c447a95cf11464cb440596151e9656048378eb90eba1d849f487f92b2a3b2c42c901326ce466472291889d0f243c2f294349f4b24447d28e8721d6480a743c9131bbe24449ac950311ee3e946cd8e8705860d0c0c78201088e01fc08492d49f4b40c4488890b0a42540c47b8fa505720ca4362891311463b1c99690eb064257f4b0a84431fa53e9648589131c4a377c488891511ee540c47a9359198e2ec47d290eb11e62704be48d0b1f632434adf838f2e85609eb409826aa07540c7d889192f52480c8758910ae1740c4aff932d11e63bec35885db11d2202c2db970b284e4dbca41904b1b955ea6996880b2f52222c81895031f622464bef948512223bec2ed929d122a57fcbbf88f30d6223a41a282c32266118447a979120e24c0492590f3093a3ad438896d510ea214a879c915265a5ea4445880b2a063ec4bef891908c2554c7a390f305865e44980834520e24a748189485122257fc77d86b10086466472a97e510ea5e34b6a93fb21d95f9699689152f52222ca818fb112325f7ca42891111e60b0c2309791260223d4358834520e2492c94e909f2b1e202c8188efb0bb657fcbbf9133008655bcbf28f0928ae4fb4ba583f11dca07fc86294032d0d43b61519706a53b5214a8197df068a322c48a8ddf265a5ea44458fb11232331c818880b153a46ec5ba91e11d16328494e82c31a1624445d886b111e6118447a97912aa641c49808f47249643cc84790ed273e425c2788653206e4aa4bb48fcd0c0230e45598b251eaa42ec8d98f532cc64dccb7b5097922a377c99697a91116202ca818fb12fbe246423095531e8e43cc9cf891111e60d14161907111ea1ac4bc89301249640c477d85db1762521494e8d0b1942010c87a8c8b198e2a748dd8b7523c25dfc627909720624cb440588a50b6e5f44ab797012fc9425e59d97e325a65404b5f91cf22023b34a748c3904da5e3484b5701889e5c02a42d7df290a2a748dd8ddf16ea4784bfc92d31d165ea448791071672540c7d889152fbe3d1459297ef2d02598c8e38919114a4cb440584610ba6322c663903119423854aa98d0b12222ec4a338f4711e623d485598271e3250bcc024f459232243c452932d1016118481885b70ba60d1444582c32f22554c48890712602519c7a386b111e623d48c2924b0bee423abefcfb112324cb440590312a065ea44898461122a228c1a182c31b662444ab890710d6223cc47a930124965f7cab757a99f622464a8197a9240643ac48857a9aa065ea41a290f51e8a24548788c8b206223a454e91bb1bbe2dd48f08b271e9e4b4c4868fb11232331c996880b058624445d895ff1d0e5404b5f8c4f2f0e521402192e32266342c23089c12f22554c7a38cfd2c16510c59d97ef2d02609c89b95f51cfa475c61c91df25ce4db485155f5a0624cb4405826d2f1a21242da9096ac173c24a2b87bd2c165d2aa42d5031f62246448882c3206223a4996880b121e1b0c2f292c908c25e446d993012abe5e8ca4287bd2be95ea67a28fb12a06244c4888e8792324cb481889152b5657fc74384610e26228c474880b058655c46d993012af2382cbd4977f2b8e208c41292331f693d167d889192a0624447a290eb24053d167a290f5153a46ec6ef8b7523c22c9c7a792d31f622464a818bb12d7e54041618343194224347698cc7122a322c81f8043253a342c23095712aa6474c1938f473072540c7d88f4512321184aa982c32ae20c9c486903f0686474c94e8c8b122a2ec44888cc7265a59ac61c8447153a46ec6ef8b7523c22c9c7a792d32d7e54049b988a31a162434aae804312320b0c1a18ca11da63b547f391951bee010c818932d101632d465b92e12bce4e84b72956f017659b26fbd1011eca063cb4394551bee010c9f194a500ea3d34143822b1ed62acc7218ddb018e05ba6fbcdf715665ba47a65839989e5e1cc1c91011d9a53a40c78c392d0e09b4810974b07ce0fc4115958b28aa390c0f896aa9e8f246416196891e8d37de02180c3017e37dcb728eb6a32b2464216968927fa4652b74d6e91ba14a761618343253a08d41f78e091f0940fe64589151e8a2a748dd8ddf16ea47845938f4f1f622464a818bb12a022444161834320624cb4405890f114a16dc36185e5207e5bb49648e151a16118447988f52a3a55c478c8e0d189e5e1ca4989192aa6029405382c32ae22444a8e890f0bca40c436190f5153a46ec6ef8b7523c22c9c7a792d317625afc6508cc7089e3f9c9fe91011d9a53a4b9986731872375caaa95f722fe37748665493a9264b7c7848ec52085383698090310b6e2294996880b0ebe1d643b387631dd63834ab797c311ba412c8d0919d2fed38567d89503122243ac6d94f45922243ac54e91bb1bbe2dd48f08b271e9e4b4c7d889192a062ec4b5f8c4d12224cb4489966b187253a448693592aba228c99a82c3068632846639031101654747a295531b66474c48a8c8b1a163bfc765873b0e724f9c70a88f324e256c49cf935d1d9a44047a393fd07b60874b63958510be5662938c919089e23744738fe727fa342c4518ca1101649c48728ecd10ae4404847956f273e39b43a7917c9c2b244435d86ab2dc13bfe685891112320b0ca8e8a9d2376377c5ba91e125a62ec4b5f8c4d265a244cb358c3929d24cd4650903110163bfc6ef932d1106)) (q (ReplayFast.packedGroup 6 0x5fbcc1392e72ec6432c6ef932d10163e9412982491226228c127909304aa4d646cd89111d96222c4868f1b21664a847218dd32472401c67e8cc7201640c4bd296cb01f24c5c5ba8a9d237647845938f4f17624b4c99a8c4d218630e4b5f94e925c6580459d97ef304e4b9cbb191d723be3bac44388f50e2640e46858ebf2bfe3ef48758ab321465d74a0b96491e665712865cc8d2196384a78dcddf265a202c7d282491226228c12a93591b36093c12989111d96222c48688872f4a40c447a8eeb122a5b54aff90eb1e363afc91c8eb52af2571c42c92231046209482585051ea2560c9194d9b9b364c2448a82b908623e94127825321260924489890b04aa228cbd296c3096a40c4474932d10165a1448895cf1f6a432c9da4d9ba00a2442b42c8f712214c267d282491226242c12a88a32f4a5b0c25a87fb2c7240c42868713265a5b2c474880b1efe1f347b785b52612216cb428910af4b5e946cd8fa50492377c9ac8da321495e966e98918a14b377c7d2824926b24cb44058913114609546cd89111d96222c486824f04a6424c85290b31c865e947c98f8ea00f4ff441490071cb25702852cfa50492377c6cd93591b46432c6ef932d1b36244448a88f719162a744058fa50492244c45182551d96222c5938f4f121a0b0c1a1935904a6331c86c91d3214a3bfa6cdcd9b1e5624426cdd0cb1b3651d416192569b370b0c7d2824f1bbe094c8498a9d23762dd48f0890b26a22ac485e92d31942092448988a326b23134663825520624cb44059047122a322c6cd8911176238943628ecb218623d4b5f9335121a2c9c4438c3925c653ccc13975b1ffa43ac4e096cf1f4a09246ef89131222242c7129359121a5f4c8758d9b2b7e0e3cba156cf9a165b3cba2975d0b6e570abe9d0cb1942377c5ba8a9d237647847d2824912164d4455890bd25a62ec499a8c8b189a5afc4898e25164e53cc9ac890d25c6609cbad8ffd265a09544518911218630e44058ecb110e40c447a86c51b362454161824f04a6424c66390472fa63e9412489131216389448689111b3624541618253198e110c6f595bf073633f4b5d57d39a165b3c4e0975d2e8a16dcbe94d9b91ee24427d2cfa51e5624426d1cda31b36063ca7f4fa59f4a473c488832921d63e428e7d1cf2dda540c6d18d9b031e53fe100844700fe53fab76d031122a244447b8fa5239e0d1448788a50b6e179436196ed2ff24b1c87588f51b665c2a963c90d1222243c2f290310b6e229436191852a06060407f97f91f4a473cb7692c7265a23dc763880b05865aa47d396412abe1ef48758e36aff32454a818ec7121e229481889110bca1b0c9639045153a46ec6ef8b7523c25fe49698b39265a23dc8e78c8b1f4a331cbab880b19422ec4a8096bf2d524264bc38f4521d62c947fb8db32fde3d1c685982730094266b548a9d2376377c5ba91e12ff24b4c8e78bb12d7e540465089152a063b1c48788a5206224442f286c3258e41142db91851f4a5bb459c932d11ee322c66397571016243459380ff03025fbcc13942f21323e9c68590eb1fee3d1c8804fa7868a0b0cac78db31f4e3c5c22d95490746472ab54d1cf2062244448785e50d864ab445292c7122a23dc7d2846111ea5aa47c88db311e638328e7d1cf1d1640c448589110d8a148448a8f4b1f4a427c19f95031d8e40c499682352cfe5d2c86f82a32b924c6c7169706a13f342c84f8dfaa39f3a2c818890b12221b142908ddf265a245447b8f4b189e2a748dd8b7523c24d4455890bd25a6322c7d290f5198e540c763880b19420b0c5d895012d7e473c9ec85db0d624f347df9403208a3fdc85c8eb91d1e0cfc1f794a72b7d3a3e6858e8f0586113cb6d907d2e913a3e74791712eb654ac88053d99f4a43d448a8f4b189e2a744859351156242f48dd8ddf16ea47844888bb12a02473c96996bf0586328474590310d8a148499688f71916331ca8197571d8e411c4868b2729e64f64bad8ffd1e82244487589151e9624446ef903111ee242c29086c51d163ec468585e519423e9487a8c4f153a4d4455890bd23762dd48f08bb12a02473c64592d32d7e2c9ca7993d92eb60cfc161958f198e540c7638f9126025a9c81885b7114a540c6cf8da3121a482407f890b1d8e4cb44058e2d26c212cc3128e4528c650a49ea815302aa055c0a7953f1d02452477e56a7a08a44042168fd09e832cecbae8f412d4e4114b50856919524adca0b8f312d4a342c87590a3085a3f42b52c2c3067e08d4221967f05da437cb525149aa9255bc42f91489f63540c8758fb09d1740c448589110d8a24547a58c4f153a46ec6ef8b7523c24d4455890bd25a63e94a8197571d16243c59c88a50b6e179496092c7205a5a04b3191c72f0e4ba484f95031f4a242c55889151e96313c488890f16724b0481886c50bca229496385b7205a2a748dd8ddf16ea47849a890bd25a63a2cbab96812cc6471cbc392e911ee37ecbff8d0aa5d3245476390450a42377c99688f7153a4d4485e8c8b21ea5d5c405904716ea328416192e91762609c7a08b25164e17dc2ff85fb111643ac31690b9233223d4b1e88cd29553d2e7d295031d8e0cfc16189111e96110c80d90311216540c7638f4b046a3a1c1f786c50a42366c99682f505da0204ac0870910b65c1415187552e6e0a627a5c90b0a42) (q (ReplayFast.packedGroup 6 0xcc4a16957106320c847748feb26fe46d48158e532b6621c439c873b2c4e5284aa69065246944ae91e89190662242cae69490a47b23dc488545d921a245c46b945d111648f489555e9abd224448c9890f114a17947e282510662117c19098131fd6242c364887d2df24902af4d5e912313f1612883311dd2573418c50fda1fa57347e251c3a5ce32848e1542d922a2444ae688f724ad41164879045285a566a8dac90f12161b24920564d84aa0cc47dc4f799ede4bba916c90b122612fc455922d1ef25932b8ac90b0ade60b2884d1091231470e7b28e2b238538ce9fa8ca92d4238ccb8a51c39942322c48a92bd238646d4b564f6599163d949738c8b122a4af48e19245208942a648785d3114a42a2732ce6530424ada8c7c919226a20648c79120a0df245489a906f2ec23dfc9b15135a26a246447b8910abe3245427d8ee926de57c4ae95715a8f25a84b8a9512a26b0b0c7d2845f226a385c48894cb122a5fbcbb898011216094419f958f2e7a5b4c1de96b90d8a41c44e08f672852500cb43890d2bee07c4841837106de21ec43b83ed2eca3e4419394cd2ebe19c433995172a193d9e7d291352eca342c48897ef1ece4cb48238e1708be532c48a973d2f3633f46638ca117622a748dd8b7523c25b4c5938f4f2a024b4cb5f9771300253cc4859351156246dca178c8b21ea2434841975d2cce3b347fe91df23c60ef4439887b20d23b0c95e94172a3240347e290fd2c7e346c96e93f51952611cb4d8c38a1073e9470b845f1222532c48a97ef2ee26004485825105860cfcac7973d2da60ef4b5c86c506e20dbc43d8877121a4cb489a97651f220ccc83895612ebe111c84191971b4e5444a6d93491e12510cbe1867f2dd55fbe70b8fa5226a117cab082c32fde243c74389110d62173c70b8fa5226a532c48a845f1f220ccc12882c3067e41c49e686c928063e94a6794732e9241ec7e857ef92160294053905b24b13a1e7d291351c2e117cab082c31d0e3e9448683d1121e244489a825108be0b0c70b833f20e2558436497ef2d12533c9bb85e5020206440958da7221d3a1e48580a5014e416c92c510fabee443abf7c2c31f4a094422f8e17067e3e4489a891124b2243c364890d138221dc1df83c92fde16dc74392c9255a461486f9021224657ec78481812b725a62bf7cfa51c2e5584128845f05860cfc83894cb122a3e441998911226a5d9448b9259103e23d447988732fde245cbc7910b2dea52c2bf7c3c906de0dc4aaa8ab1208e33f459c8a9d164e5fbc486890f1a162ec46458cc7171248347e8844720f65fd4bf1969b28524a3abf1d0f5153a2ce4bf18b2726a22ac47a996bf2fde46dcb338ecd16ea3e9448683d1121e30e46f08e6328624d2414d8df3304944d647b89109c2f3e9470b836f04a2117c1b891351216207c488932d24d25d94161951d1e161ac448988a310fa51d4ae786c52c2a467c387956f2f86567c42e92732bfa37faa3aca9d237651d44888f6716ea47847d28e1706de094422f8371226a2ac44859351217a4b4c78592692eca4cb41af8bb12d7e4cd44398cfd103e411c68582c32a3a1ac46268cc719422e2492b901d031e3f4494d891519165144b438429279a3a6c9769137270e4f6c8228c3923aa4af497391df282e5a848f197512a49385e1618fa508be4964934c8f7122151d67858fa508be09441619475122249a4c2180a5014e39a2bf1d7e31c2d49a69ac890f0b9e1adc1618fa508be54742238913115609444859269097e1b240c7881f06be36d4a47907d0e125ce4a8589151d220ca4b1191649e173c2c7d2845f0586495c48a8fa5122642fc488932d1e165c84c00890b235e1b141af88f311ea21cc43e8251121a117c40582c32a3a3b4c1e8812511463ca4baf818f1fa25a1cb078fa52ebe111c48586c51226573c1b8836f121a117c996880b0586547476983d1024a228c7948327260251548cb96bd0066416c824830f29b63c24ab7959f2f863a9c78988591d3a5fdc939560f86423fac19d960f26265154339908f1f9a3e7ca7651af953a46ec5938f4f235e42fc4888f6716ea4b4c489932d17625afc6268fa51e165c84c0094f312164d4455891b7226e0d7c67e9335208e0b0c22f951d244224347948d0b25c6331c65096c9088e063ca6e96fb122a322c7fe95e528f2477c95e8ca923c6505c9fa975128655c867d2845f05864962785c8f7122142fe1618fa504a2117c85f8f0b217e24447d2887f10fa21ccb904f0b9216610c05380a520b6496285fc8f7122149a635792690bca42fab90d3590d5e0b0c7d2845f2a3a244c48788ab04a21b2425f818f2a56600c9208db51fd60c841949301122a442c2b494a09bc3328454e91bb23c23d3ca8092d32d7e50bc7fe91df23c6611c65492b7282e54648068fc521fa58fc68d92dd1bc25c8478591faa99b243419f82c3299a111c84190291b4a0a24a6d56b99f4a4884486833f05865334223818f21065ae403e8ee7232d5f2e45196152f955796af296ad2c62413425a8569222649827d2cfa5200a24427d2cfa5049231346ef932d04aa244c45193591b36093c12990931222430c61c880b1d96222c4868bb1153a46ec5ba91e1164e3d3c96996bf29d24cd49718dd320625e94b658cc7208e3c6c85992a11c8648e407c8d0b2c02401c98b8b3b19fa) (ReplayFast.packedGroup 6 0x607c48585211221607e488981f1d5a2462c0fd135303e3c5498888f71f4a117cc0082c324b1607e7d2981f06d223dca9d94652a763c5448988a31f4a607c794890d2eb2245422f8251226a1c4c94a8643264a417c7498917261a5b848bb93c31fd64ffc7609142a8cb044ca32553ba26a3c54489890b0ff63e94c0f8f29121a0da4bac891508be54ecb6e96e1250a5df4a5f980cb03f607c48b94d71f4955b645591352ada242cba395432ba21fec911943b259a3eeac0fcfa5303e44d478a891311463fa422f87132a76242caae887d22ee3fac8e9905b2c4a6042a9dcf151226228c89a953b2d85607ebac89151e2a244c89a95ab1016228c46b8fe909f63e9422f86af04a22434c0f85a10bb6222ca6886611eee4dec8c18e672a2258f43439747234a396c1008eb52342063c9e98ebf2ae201e48aa5747a26a242c3fd9746aeb33e9478a91352eb24c8ca6591351e2a244c7d282510572117c1948dc10e26228ca9d917729c61934b7054cb922e3e9412882b908be0ca46e097590d5e532c1b4880b28be3ca4b70890d2e8e54542ed888b268a4ac4894952f244654449c1912ea99744d478a89131f4a094415c845f065237043898fe9114645dca9dc87d1f495b8648886af2dba5b8278ac9111e2a5734a9d8fa50496532cab98521059a0b3c485955506e2589498354cb9f4a3c54ae6953b0496532c48b835f286e52f4bcc5437aa763e94a65891706be23dcae6842d2aed532e7d2824b1e2a0f44a65887f286e38a44878fc7068a44d448a87d509ea5734a9d88d72c760294053905b271e0b34b129306a71f3e941258f1507a2532c43f94371c52243c7e384f5226a24543ea953b068a573446b963b014a029c82d88f511e623dc43b887b0d5e55c49c791a124ca412cb129779256a491c7f34fc7922a44d44858fc71f42195cb8f4e29a86e245435794cb09ea38c47148e2f1f4a3c541e895cd2a76092ca788f3d1fd24a041b78371122e40ec46b890b2e8e41bc8118feb05a20c82a1bd5cd2a760cfca1b4fc78d5e13d44858fc7122a38c47148e2f226a242c2b3906f2cde3dba95dd1351f4a4aecbac94371fd63f8aa65c9112a76532ca508fa510fe21dc48a84fb04961abc716890f2a860d14b6a8ee90d465124b1a56d5adaa54ec78a94cb294238b44879543068a1abc7d2887f10ee245427d95cd0496583471e8333289255c405280a7059a485c9268ee31c0e461ab6ad53b1e2a532ca508e2d121e550c1a286af1f4a21f448a84fb07a257341259135122e3f3cb6a936f2c1a0ccca249571014a029ca5e905b2c4a0f2a703ce491c0d38b6357953b1e2a532ca508e2d1c563e9443e8873122a0f44ae6824b226a3cf4940836f06e2245c81d94e711ae5b5448585212c9e58b48289566a94354ec1618fa510e6532c48a94a12a76244447b842d2cf555567d2824b2aaa457ca5e8f98aa8744d448585212a85532e7d294cb2a754c76485890f0d9244d4b3784b9263a3a947bd4f15ab9a54ec7d2824b226a243435b887310f621f443f8f151d8a13d49bc95cd2a760cfca1b5379922a1f549bc8911068a23cc47a96d3121e3e549be91512f723ba4292852726de57c418d963b1c4651749cd907b06be49947918de51f3e48bc13d57b99c6244d47149379122238bc48a890d1f4a5b4c48797b92a761adc27a8f9522a2092c1a2937d0faa3b1495491151d26245c1af8f011f3e474419994492ae2029c166915f242e43dc3f4890d0d6e44d4468879d1f964e6c9679074a1ef43dc9328f3b04fe5e648a784091ec237646f393989e0344d448a87d509ea243435b91291e024d1ca88862d0c523ad49b1939b2caa49942bd95629d2744d4c0f8e92a6f313d448686b72a76242c2b393789e2b3e9443f887710fa21ec439890d0d6e5734a9d8f151f4a21fc43d8873121a1adcae6953b2a2a44a495897972a2247b4ac6906c9e2b245427d8f15121a1adc89a9131121e42a4b0c8fa12782244475c86491ef2534278ac90b12220d1447988f52da6243c78a96192bd23e5475c94e529424544977936f255224544868fa512225b4c48786b7267654ec1af91350e163b24b0c8f151efe0d1427d824b25de55347cf91d1066651243f49571014e0b347c192171eea4d8c87b951124ca3a5483a8db12f32491c7e58dd911b63b44af69398aa9b24544868fa52da6243c35b933b226a586478a8f7f09f654ec12591291e024d1ca8886290c5a5534a6893632caa3b94307901f25261fa4040911b22e63e0c8318e88a2a33e94125913505a23dbc24e91509eeb44d483d8f752296113c2228e8ca2633e94b698910a0db54447d291ed2a760ae4a8a906d244644bc8989265281e0ef4a97537d8b9e245435b91351f4a0f4c1e6937d122e12742d08fcf1ede4cdcaf891151d69539648a88d72a763e9412591351d723dfca1d86ff05a25392af4c90d0b9e245435b91351f4a0f4c1e6937d1e2a586448b849d1d723f3c46b8f6f28755d56baa9134ae8f44d47179746aa77246447b8910aeb75d6ca9d8ecc9dc3244477082c32bd13b8647b8918a49f243c45495ab249d40368068ee121f95cd6b9a91c2abd357a4ae696f8abd357a44889193121e22942f2923d1232573489582552b125bf422390b52f7646347658ddd28ee4812895c9112326243c489912b2b9a12fc36488a50bca)))) (q (q (ReplayFast.packedGroup 6 0x3e9448889172cd60cc4ae69491121612fc2f285b7114a1b0ca098f39121a00dc40582c31dd20284b8689110d8616dc2f288a51f4a245c19895cd2922242c25f862510160b0c9f2825510e2438c7388feb305a394c724844726ca51b47f3570da9925c34ad7926726aa36fc87182791bda3fac96295bf1fce394c9e350d9a1b23ee4b26824f2e1a56bc290971521fe5f829e3c44f278d3ce648885e51f4a3ce412a873b06621ce49f382c32cb2242c25f95cd27d621e48718feb22da56a4ae682c31f4a4854a9992671e125b1aa99d533085a2444ae6949f06ca534aad4d5a9122d3ce648885e5245a245cae68f391d82206c38794d39f4a0b0ca99921529a60654bf04f399e720b0c45289110bca3fe44404f39922257342f286c30b6e22947d283311e723e9419889112b9a179436185b7114a387c70e84bd0c4a17f492e949112153ce69f39491121612fc31285f90bea433c2958f38ab23063cac8976319163e24afc906aac635734b185815921e605478c8e2b208958c6b18908d12260b0c4889193121e17944548ee1031e111cb345631ac622442846d08d1d5a0b0c8fa91031fd65fc48718d8d1b2a0f1c90c51039222244c88191932cca3b82881d1031d5a0274aa9825f04aa5fec7709637122a1fb48c9890f1226496c45587131f1a3dfc71785ad2d325f627bfd193121e0954770891311561c4c7c69637122a3dfcaf79353122e3b5cb10525bac6e440c756809d2aa6097cbfd834305863b8448a87ed292257bc22391f524b64d4c9d597d9122e48047ce96a322ae3b5c05b80b5103e0f141dd87012c4241cc6f15103a2ce2442a44d489121558deb1b9167122158deae689112c6e244c770966b122e464c15c8ead2206599486d80a101465c62b1bd63705723ab422f8d8f1222464c4878ee1122622ac6fc8ead08be0cb4a484df9921612fc364844723ea37e4a358feb062602847d5924920b63c2472e957705a6506ab1bd637122e0ae4756845f065a24448c9890f1dd24acc18e82551fd63f3c7d4949112153ea648891931f52243a707cb891c1d4f969f2916712214f9648a95cd1b2148b64518f06accb243c397890b2cca1b247cb922ca3475d9405091a2a0bf387470f905f1e0d5f2ebe58916a6a747d49a99764accb243c2f296649dcb1b14772520ba4163e926c9cd931b2a0b3c9f255a9902256a27fccff9280d527ea4f9166a65f4cbcbb256c7859a5b1ab7ed6fd2ec95886b108ee0a0e741cc7704d91856a364492b521586ce364490a525fa4be5d96bb28fa4aa470b0ca9189109ddb2cec487919316ea3bb2770cee11d594cbe6c8932ea11b423448c4f639b223d8a868cd9121a144066c89100ac6323dc48c55ef9b2257bab8ccd912e3158de6c89636a3eb36448fa4f9d9b223e72beccd912fb15eee6c897baae4b3644b92554b9b22552ab34cd912cd14aae6c892aaa6e336449b855bf9b2256faa69cd9129a554ae6c8952aaaef3644abb4fd19b223f4292ccd9124b148666c892189fcf36447f34e6990262462997c91908be0b0c99780a31cd13b9677286c92c62243a6c8c8f71221363e6c78d9104be5a42a44d45929123ad2734c45f20c239a2bb2c45f2ec94ebe44593aea40b3bec8b65477a8ee481286ccfeb21b1482e454964d11014cd69699334a327464c75653af921a07cca3b93af2415522e04e948aa11b23dc4885193a3262442bb2d76511ee2442bb2cfa52eca244447b8fa5211a063cc01508d85862444846890f1d5a4d640c793d72b6a5e8c48a890f12161484aa18ead26b23e94128932d226a38c47f18e371ce61ed43db971aaf47245489a890b11ea4cb4405890f2f46179445285212a86488c75c97552986113c46d85b324aa5764a1d8887263a3dbaadad32d101644d4bd19543265a44d4ada92bb2ea94f5e7d2835f27ad4236846918f031e600c7d2518f922223dc1618fa51222463c8dd891312165dc4b6985210d8a5cf47e9818f121644d428688e9121a3b4c7d2891307da09449968fd11f220cfc6e3968720f60c9ca2a95fb1dfa5d2c86f97371e124a343dc97b51d555dc68dd918f12223e9448996d32ee25cf4ab04fd39d5a063c8c789111f4a46ec48996d3121a3b4cbb883bd2e7a0fb4485852104a24cb489a84311fa64424ada84412ce63bdca2a9197006650746de81bf038205bc86e90df1ee146ee756932d10162ec454e91bb16ea47844859351156242f496996bf2a0244d48c790f11a16244482395ff1712331c80e818f25365144a1794dd191636e49c3905d29e60b0c8c7890b226a36e4b1c818f2cf6244448593cd265a44d4ad587fb0a423e94a3e8fd1077e0f2483d97492e8e140c94286a121be407ca909230a9e7243459392e329e65b24a3c8e65282e3cc4ba891e3201a0b0c6458ead203a2444485852126a22ac46858bb1265a2dd454e967b19fa4b749fa91fd2b4e3f4459d907b2ad959ee7d2842d2cf536e6488918f2bfe3e94b6997712e7a0b0cab0c90d1da63e941de818f1fa23e446e39561088e5a1c1939455232e00cc82d8db924c206940d09138a9bb53747d2556d897e55b2affd13512161fec290932d11d257fc9c097892b9e12ec91295b11f6a1d5cb83518fa11a3e94a6e89149d5b3ab448a918f303e3ba47d282513086607c485852112213ab6c0f8ead1f4a094477496f09d5b) (ReplayFast.packedGroup 5 0x55e498f9222a72f09246cccfa52b9a4fc26cfcd9f1b324e5c2189105043642b47c14eb3836625ac0de4f839f06468c759566ba7ca56acb358fa503e601a419880370d8a14349278e69214248e477480a12a465e249aa84bb27ce4f842868fa50a6e511c87596289cd34f947349002a8c33e94770806928c159ae7d2803703e60cc4a455395a72a59ac48991672b9a3e9416196f8a72b245c8b395cd2a55518608081f328c24e52a09d4132c620924a098e4f1e7258c2a09ce4f282610b47db8f2aa827245ca09901d29122ce4a1a8ab124fe4da45c48b7525364e44727890b1e8622947fd824924b13fee4898c4d1ff624445d885e51f2e5264b358e0f1872411c12a873928b24c44650846125ce44dc663818f27ca3e946c897bb19163d94a36975b282e43a47988f62a08f31345ba9489286a2ac493f94131c9e3e945d88e0f12262444b358c3925ce407459c936917124a6c9c89137198e17947a18ffb208e202c48588a527ca476c9ad8eeb121a2c9c65095cd11ea23ccc0a81f32b223d6c8648d91257a322c71990d0a4b3393c7d295cd27e154ae0c7952aa86b393c7d283312b9a5242a44ce4f1f4a5734a4483312921522672795cd1f4a5224ae68e4f286a10b448b82c324b23e9483089110bca202c45291ab1fd6438c12a93551b5a3c1ca3b8ecaa35746acb1c8ca11c9e464ca1a84311916108ca09842927b610b448b8bb116ea2ac493591e12faa5afc488966b187257347d283311f223134a748ecd171240748df91c726e6242c25f82c324b21b2447988f50bca331c45293e51d7e16ccb7e862528da4d5cbb551abab9a393ca1a842d122e3e9448883311f22242c25f82c32826111c36485e51016063c8d5890b097e24443648e510a5658e46508e4f232650d42188c8b0846504c21493db085a245c5d88b75156249ac8f097d52d7e2444b358c392b9a3e941988f91189a53a47668b89203a46fc8e39373121612fc1619259088e1b2447988f50bca331c405818f27ca4dfc92490cf24c239ec0e881a5275e5324905825524be438c6858341253e44028d5d77f23564ebc29692ab25715226489824927e15dae6859100ac7357347279435085a245c7d2891106623e4448584bf0586496436488f311ea202c45293e52b561fecb1c935b2ed65224438953528da556c72f5435ab9a393c795c2c31fa136860c784471b41393e8b389109ca339447279110a827504c79589109e733e94ae693f0a827504c4898fa5049257349f85413a8263e9479c89110bca0cc49af943512165734a4854139e7224347d28911006e0cc40f982c30d8617942db88a52b9a5244485941321b2)) (q (ReplayFast.packedGroup 4 0x4b8cb188b75198e3b849f28bb11ec6505c732973528f25a84b6494b92af2217cba1556faeca0cc4a48890a9df7242c47a86c51146202c77d88f32ade516497e4fd188620ae4ae68fd09dc3459c770890d2b7e518448b9413121e368477d82c31f4a0cc4405888b0bb63b149f295cd29223e4448589130d8a4fc4be5922d2efe12d412a85072a4e4442adfd5cd1f4a0b0cadf836d24be0dacbf0819522ad5186a30890b1f4a57348b38331292151867d2916728c2094c127909305865a34ae69370a8c351848b38fa5066257341618318a8c351843628fa51dc224342ed8ee901460284a9193fd2e4a1ac47df53fd9f4a02848b380a327fa548c84990eb2d8e438c1708fe6a8c3459ca098da1121d4fc67d291670a565dfc489824927e13b868b38ee1122e10b49ca94609dc3459c7d29395006e3b840f98331058601a46e795cd198e367ca09890e9b9f02e46e78dc31d66468c07c93552b9a0c626cfd3951dc2202c7d280a31b3e322ca459395085a5182a45c03703e60cc4a45939712262ec45588b7518724b8c6d0923924d6328470595aaa4d7313493591e128262cec80c92d32d7e53a499a8d0b12264b8476293e522023f6476696811bd23d6cbe58b26a473497c91c954aab573e9401b81f30662522c4858ec527ca1fecad5850d2cd6) (q (ReplayFast.packedGroup 3 0x58c45ba8bb1122e3c1c82f82550e724cd4bb2932f0662504c59d901929222ac299ad33525a65afc16190912ae2438c92f8feb29d2383c902875b1df553a66268c3929d2095467e818f12263f446458911265e331c77093e52eca4e1c97390e923be3d8ca0b8e652e6a5a843fd8c651f1257e47ae82c3088e54d4a7d87511dca394a6c9d32f12224e54bb28d931872504c7768b3b121e3f44645963116ea313466393e517622434593935f2e064b8c67e933525a65afca748f5b2eca0cc4a484f5b95623d6cc13938725ce43a48ef947906da4d54a365479989a4cbc488939518724b9c4898fd119164e1c48b9413121e) (ReplayFast.packedGroup 1 0x91122ce4cbca9582491b3154aea95818f2b9a5eeaa95d5cd2a5624449978d930bb655bcbb293950662504c77689131146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000880040000000000000020000000000000000880200004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000880040000000000000020000000000000000880200004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000880040000000000000020000000000000000880200004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 77, 87, 91, 157, 218, 231, 235, 251] 0x8000880040000000000000020000000000000000880200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
